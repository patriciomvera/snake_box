import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2546963 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 2064508) (lf 141838208024582) (lf 141838208024582)) (lf 132503030849709) (lf 63228026200147) (lf 133605831098546)) (node (node (lf 13892968591) (lf 126458199326806) (lf 13892968591) (lf 13892968591)) (lf 101167352135830) (lf 66526963769431) (lf 8658034801)) (node (lf 51129505521691) (lf 96718788228421268288176160) (lf 9298167940976811344076) (lf 3440961)) (node (lf 1400875) (lf 5436448843) (lf 1080992019110232232) (lf 3309933))) (node (node (node (lf 10134610055) (lf 105564793733166) (lf 10134610055) (lf 10134610055)) (lf 32439150206995) (lf 133605361344659) (lf 139104664576181)) (node (node (lf 5570256915) (lf 131956831289446) (lf 5570256915) (lf 5570256915)) (lf 136902151184567) (lf 51133398278219) (lf 3482023)) (node (lf 10335993998) (lf 47834057990151) (lf 53332287299617) (lf 3359055)) (node (lf 4094009387) (lf 1695823) (lf 68727060930605) (lf 3309941))) (node (node (node (lf 5033517067) (lf 126456051843126) (lf 5033517067) (lf 5033517067)) (lf 133603213598867) (lf 14832804051) (lf 13872528070709319761976)) (node (lf 47832446984199) (lf 102816351084699) (lf 120410617757850) (lf 3162407)) (node (lf 30239724199943) (lf 1035941177416278150) (lf 57731273482311) (lf 3359067)) (node (lf 34637770743847) (lf 62127843434573) (lf 62129722695761) (lf 3441023))) (node (node (node (lf 25839664226311) (lf 123158187999296) (lf 25839664226311) (lf 25839664226311)) (lf 16443187381) (lf 12617996333166656897094) (lf 14020102025498287898684)) (node (lf 10404368996933625331722) (lf 68723839311917) (lf 123709890978005) (lf 3391797)) (node (lf 3288670247) (lf 14564270217) (lf 1908841) (lf 3342691)) (node (lf 1450033) (lf 132506252353743) (lf 1990771) (lf 133050571571216)))) (node (node (node (node (lf 9799024774) (lf 105563585773596) (lf 9799024774) (lf 9799024774)) (lf 132504104607919) (lf 63227757748243) (lf 66528306159669)) (node (node (lf 44533509529617) (lf 138552827412566) (lf 44533509529617) (lf 44533509529617)) (lf 35737953558581) (lf 12691900403601495457864) (lf 8657969217)) (node (lf 86321998758028) (lf 1581232) (lf 9298154428528259072156) (lf 3547567)) (node (lf 32438747488267) (lf 7315529805) (lf 7315480619) (lf 3441009))) (node (node (node (lf 13355901063) (lf 123156980039726) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 1089990970819895442) (lf 1135043461982863540)) (node (node (lf 12013723795) (lf 133057014022256) (lf 12013723795) (lf 12013723795)) (lf 864792845495992488) (lf 12765570287955625000986) (lf 3244303)) (node (lf 53330676293649) (lf 12027736546106405347334) (lf 106390194929471083827036192) (lf 3490127)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 132507057627309) (lf 3424633))) (node (node (node (lf 10403045515) (lf 105565599039546) (lf 10403045515) (lf 10403045515)) (lf 1482805) (lf 14564368533) (lf 136904835801273)) (node (lf 118209782145171) (lf 12550750362) (lf 68725987057755) (lf 3162411)) (node (lf 10846928735012546469894) (lf 5973286983) (lf 1612345848116297766) (lf 3490139)) (node (lf 11142049619144025096206) (lf 53331750412305) (lf 13577380161132188991568) (lf 1179664))) (node (node (node (lf 43433863536647) (lf 136352327729216) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796951) (lf 119311441748119) (lf 16980541660)) (node (lf 14698127515) (lf 4362592311) (lf 139103053766869) (lf 3473719)) (node (lf 7046832169) (lf 5302231115) (lf 66527500755017) (lf 3506535)) (node (lf 62125695688745) (lf 132505178579089) (lf 1666395641519816786) (lf 1425454)))) (node (node (node (node (lf 4764852231) (lf 123155772080156) (lf 4764852231) (lf 4764852231)) (lf 106114751733905) (lf 12470512453668838203410) (lf 66528305913909)) (node (node (lf 936845489248256140) (lf 133055537627226) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524279136297) (lf 136904298930391) (lf 3195139)) (node (lf 990878240020267148) (lf 1679561) (lf 6510338127) (lf 3260741)) (node (lf 10994520702001000833034) (lf 14832738507) (lf 199018852991018) (lf 3539313))) (node (node (node (lf 109960827576454) (lf 136351119769646) (lf 109960827576454) (lf 109960827576454)) (lf 11289920815357093109778) (lf 6241820755) (lf 2039929)) (node (node (lf 14161436819) (lf 138555109113976) (lf 14161436819) (lf 14161436819)) (lf 33539064487979) (lf 121510733439131) (lf 3178785)) (node (lf 1417385) (lf 127008023060679) (lf 15101296848) (lf 3342675)) (node (lf 15906218155) (lf 14027448519) (lf 1974503) (lf 3375485))) (node (node (node (lf 13624369291) (lf 123157785346106) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 1761367) (lf 1121530463204868280)) (node (lf 118209782145159) (lf 35738222026797) (lf 68725718605853) (lf 3457327)) (node (lf 96218610196615) (lf 7047159881) (lf 128108608643271) (lf 3375457)) (node (lf 97318524510375) (lf 62128917192777) (lf 16175177961) (lf 102264245534736))) (node (node (node (lf 9731956871) (lf 123159127523406) (lf 9731956871) (lf 9731956871)) (lf 11437260579666835849238) (lf 118761685926038) (lf 1056863)) (node (lf 14698111123) (lf 4228309039) (lf 139103053766813) (lf 3359035)) (node (lf 11342766217) (lf 6107521035) (lf 13282160193960348811304) (lf 3359083)) (node (lf 62126769446957) (lf 132506252353681) (lf 134706483716307) (lf 1687630)))) (node (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (lf 8855234388183685070992) (lf 133605361361107) (lf 139104933028083)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 11511308765289750364200) (lf 1008925627905638600) (lf 3326211)) (node (lf 10335993998) (lf 1630279) (lf 1843297) (lf 3211591)) (node (lf 95669055742090) (lf 14027432077) (lf 7584194637) (lf 3473779))) (node (node (node (lf 1812062219) (lf 113261912113206) (lf 1812062219) (lf 1812062219)) (lf 133603213615283) (lf 5973385237) (lf 66527500640313)) (node (lf 116558702747794) (lf 11584834534455804051498) (lf 990912328639266970) (lf 3227941)) (node (lf 1368103) (lf 118211393151111) (lf 194621209362531) (lf 3473751)) (node (lf 1062946280693907596) (lf 13893165199) (lf 1892527) (lf 3539325))) (node (node (node (lf 918820095555379338) (lf 138550948364346) (lf 918820095555379338) (lf 918820095555379338)) (lf 93091568025198314593337364) (lf 52232775720983) (lf 68727329235005)) (node (lf 32437539397643) (lf 68723570860077) (lf 53332555702301) (lf 3162419)) (node (lf 127005875364007) (lf 14564335817) (lf 15504007335) (lf 3490145)) (node (lf 11879702671) (lf 123709085573325) (lf 132507057856689) (lf 119856431841296))) (node (node (node (lf 11745222795) (lf 136353267253326) (lf 11745222795) (lf 11745222795)) (lf 101717107859607) (lf 1777753) (lf 8658067577)) (node (lf 120409073868947) (lf 35738221944865) (lf 123709890863261) (lf 3277117)) (node (lf 15637815465) (lf 120410416439435) (lf 136904835915977) (lf 3506539)) (node (lf 62126769446929) (lf 1728595) (lf 134156727894226) (lf 1884262))))) (node (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (lf 106114751783081) (lf 63227623530515) (lf 2007157)) (node (node (lf 7600842263877932630150) (lf 131955757547606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101167352037526) (lf 66526426882121) (lf 8658034785)) (node (lf 51131384602653) (lf 96718788228421268019740704) (lf 8265136760400524181660) (lf 3473729)) (node (lf 32438747504683) (lf 6241755211) (lf 1117020816129196200) (lf 3342701))) (node (node (node (lf 11208351879) (lf 113261375242286) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 1089990970954121427) (lf 139104933028053)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 136901614297257) (lf 51133398212635) (lf 3514795)) (node (lf 35736342732817) (lf 56630151012359) (lf 106390194929471084095537232) (lf 3408207)) (node (lf 7315234859) (lf 44535523139599) (lf 13429788193594314162220) (lf 3342709))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (lf 837769598330101906) (lf 16443416787) (lf 136905641238745)) (node (lf 1252030384766599174) (lf 102816283967642) (lf 1810525) (lf 3211559)) (node (lf 56628540203047) (lf 1035945575462789254) (lf 57731273482279) (lf 3391835)) (node (lf 25841409253391) (lf 53331750412361) (lf 62129722695729) (lf 3473791))) (node (node (node (lf 43431850270727) (lf 126456722931776) (lf 43431850270727) (lf 43431850270727)) (lf 1098979476296319124) (lf 12617996333166656897046) (lf 139104664527069)) (node (lf 10537361555) (lf 68723839311901) (lf 123709890977997) (lf 3359031)) (node (lf 3825541159) (lf 15638012041) (lf 66528037642343) (lf 3359079)) (node (lf 35737416622125) (lf 123709085573265) (lf 64329148555315) (lf 136349106503696)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 106114751766673) (lf 63228026183699) (lf 68727329415221)) (node (node (lf 792713258540826760) (lf 123159932829786) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136309) (lf 123709622509781) (lf 8657838145)) (node (lf 990878240020267148) (lf 12953518256) (lf 9298167940976408625308) (lf 3178821)) (node (lf 3959808043) (lf 5436448781) (lf 6644391979) (lf 3457393))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 1089990970954113170) (lf 1117027414004367540)) (node (node (lf 14161207443) (lf 136355548954736) (lf 14161207443) (lf 14161207443)) (lf 1116994424628740264) (lf 12765570287955624935450) (lf 3162391)) (node (lf 1297089471455658000) (lf 12027736550504451858438) (lf 123709890961617) (lf 3539279)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 139104127393965) (lf 3449251))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (lf 3825639475) (lf 16443482325) (lf 136905574121688)) (node (lf 12282159239) (lf 102816283967642) (lf 53332555816989) (lf 3359023)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 1612345848116068390) (lf 3539291)) (node (lf 11142112670088899674126) (lf 62127843434513) (lf 13577380161132188991536) (lf 85771570872336))) (node (node (node (lf 9961593089371192508422) (lf 138551351017536) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 30239992635415) (lf 119311441649815) (lf 16980476124)) (node (lf 102814874558611) (lf 4362592303) (lf 121510733455517) (lf 3522871)) (node (lf 7046897705) (lf 6107553867) (lf 66527500754985) (lf 3211625)) (node (lf 35737416622097) (lf 132506252353737) (lf 1666395641519816754) (lf 1490998)))) (node (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 132504104607913) (lf 120410953392339) (lf 13724918087124272185396)) (node (node (lf 936845489248256136) (lf 136354072559706) (lf 936845489248256136) (lf 936845489248256136)) (lf 66524816023605) (lf 136903762043081) (lf 3227907)) (node (lf 120956816359564) (lf 1745097) (lf 6376087639) (lf 3293509)) (node (lf 102816082665643) (lf 15906480331) (lf 199018181902378) (lf 3359091))) (node (node (node (lf 109962438189190) (lf 138550143057966) (lf 109962438189190) (lf 109962438189190)) (lf 102816619602099) (lf 7852433491) (lf 66528306077785)) (node (lf 46731190509587) (lf 33539064487963) (lf 121510733373595) (lf 3244321)) (node (lf 1482921) (lf 118210990497927) (lf 15101264080) (lf 3424597)) (node (lf 11879686285) (lf 14027448463) (lf 1974479) (lf 3391869))) (node (node (node (lf 13624500363) (lf 126456320278586) (lf 13624500363) (lf 13624500363)) (lf 3825639445) (lf 52232775721043) (lf 136904768684216)) (node (lf 963870385950048390) (lf 35738222026781) (lf 68725987057749) (lf 3506479)) (node (lf 100616656707719) (lf 14027399367) (lf 15638257863) (lf 3408225)) (node (lf 11879702699) (lf 62127843385361) (lf 16175177937) (lf 105562780467216))) (node (node (node (lf 96216999387271) (lf 126457662455886) (lf 96216999387271) (lf 96216999387271)) (lf 11437260579116744491030) (lf 972895731106496662) (lf 1056831)) (node (lf 12550627467) (lf 1581121) (lf 139103322218709) (lf 3391803)) (node (lf 15637749927) (lf 12175256455500821782538) (lf 13282196222757367775272) (lf 3391851)) (node (lf 35737416572945) (lf 8855446076609906966728) (lf 134706483716275) (lf 1753174)))) (node (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 133605361377491) (lf 136905641320661)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 106115288719541) (lf 1117012018962530504) (lf 3350935)) (node (lf 1261718) (lf 47834058006599) (lf 53332555800657) (lf 3342663)) (node (lf 102266125508746) (lf 15906611405) (lf 7584194605) (lf 3506547))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 102816619585683) (lf 7852499029) (lf 13872528070710125199448)) (node (lf 116560313360530) (lf 11584834534455804051482) (lf 120960977617050) (lf 3260709)) (node (lf 30239724216359) (lf 127008023044231) (lf 1884387) (lf 3490135)) (node (lf 1433647) (lf 936862535504150670) (lf 1695919) (lf 3359103))) (node (node (node (lf 918828891648401546) (lf 113262583201856) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622771) (lf 48934106488855) (lf 14020102025498824900700)) (node (lf 50031738724379) (lf 68723570860061) (lf 68725987057693) (lf 3277107)) (node (lf 127005875298439) (lf 15638077641) (lf 127008828350631) (lf 3514795)) (node (lf 11745452199) (lf 114912858316945) (lf 132507057660081) (lf 123154966773776))) (node (node (node (lf 13892706443) (lf 138552290541646) (lf 13892706443) (lf 13892706443)) (lf 100617327796375) (lf 53332287348821) (lf 8658067569)) (node (lf 120409073868939) (lf 35737953509409) (lf 139103322218653) (lf 3350935)) (node (lf 15637881001) (lf 113263389532298) (lf 136904835915945) (lf 3539307)) (node (lf 91882494582086001678942224) (lf 50033618231379) (lf 134156727894194) (lf 1966192))))) (node (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 63228026216531) (lf 68727597867123)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 100617260679318) (lf 66526963769429) (lf 8658034753)) (node (lf 85837127663781805736280084) (lf 12953518256) (lf 9298167940976811344028) (lf 3506497)) (node (lf 3154485291) (lf 7315497035) (lf 1117024664621220008) (lf 3375473))) (node (node (node (lf 13355835527) (lf 117659421818926) (lf 13355835527) (lf 13355835527)) (lf 63225475784723) (lf 981902380739747986) (lf 139104933028021)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 136902151184565) (lf 50033349713947) (lf 3547567)) (node (lf 53328528777233) (lf 56630687883271) (lf 106390194929471084095537184) (lf 3440975)) (node (lf 4094042157) (lf 43435743043599) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (lf 1089971177462849682) (lf 14832836821) (lf 136905641238713)) (node (lf 12282159251) (lf 12550815914) (lf 53332555817045) (lf 3309863)) (node (lf 56628003266567) (lf 1646665) (lf 57731273252903) (lf 3440987)) (node (lf 34637770711055) (lf 62127843434569) (lf 62129722499121) (lf 3506559))) (node (node (node (lf 43433863553039) (lf 131954281152576) (lf 43433863553039) (lf 43433863553039)) (lf 1499191) (lf 12617996333166656798742) (lf 139104597410012)) (node (lf 10537361547) (lf 95509714816837451367415836) (lf 139103322218715) (lf 3408183)) (node (lf 7046766631) (lf 1663051) (lf 62129454243913) (lf 3424615)) (node (lf 62125695688749) (lf 132506252353741) (lf 64329148424243) (lf 138548129792016)))) (node (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (lf 132504104607917) (lf 12470404365078758055954) (lf 68727597867093)) (node (node (lf 936828446616682632) (lf 126458467762266) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558569) (lf 136903762043093) (lf 3162371)) (node (lf 120956816408724) (lf 630857) (lf 6510338139) (lf 3195205)) (node (lf 3154468875) (lf 7315628109) (lf 199018853187658) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878437907) (lf 1744981) (lf 1135041812513849524)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 1116998273120764072) (lf 12765570287405265141786) (lf 3162395)) (node (lf 434217) (lf 118211393167559) (lf 123709823844560) (lf 3211601)) (node (lf 11879686315) (lf 12322848423038629232654) (lf 131957301805228) (lf 3187075))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (lf 4094074931) (lf 14832803989) (lf 136905574121656)) (node (lf 14429642887) (lf 102816283967642) (lf 68725718605909) (lf 3408175)) (node (lf 10847144912192706764806) (lf 5973352521) (lf 1612345298024710182) (lf 3244381)) (node (lf 11142112670088899641358) (lf 62128917192781) (lf 13577380161132188794928) (lf 95667175669776))) (node (node (node (lf 9731956875) (lf 117661569302606) (lf 9731956875) (lf 9731956875)) (lf 11437260579666835947558) (lf 118211661586583) (lf 139104597410012)) (node (lf 102814874558603) (lf 4228341815) (lf 139103053766861) (lf 3211577)) (node (lf 11879653543) (lf 50033081278475) (lf 66528037642313) (lf 3309929)) (node (lf 62126769446959) (lf 123709085524113) (lf 1666395641519685682) (lf 1523770)))) (node (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 132503030800529) (lf 133605092925651) (lf 13724936101522781667380)) (node (node (lf 936845489248239752) (lf 138553095848026) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023593) (lf 136904298930389) (lf 3285391)) (node (lf 10403111055) (lf 1745101) (lf 6376087631) (lf 3342661)) (node (lf 102815948431499) (lf 14832771277) (lf 1941613) (lf 3391859))) (node (node (node (lf 109962438246537) (lf 102266795671606) (lf 109962438246537) (lf 109962438246537)) (lf 100617462112403) (lf 6241853525) (lf 66528306077753)) (node (lf 46732801122323) (lf 33539064422427) (lf 120410684874907) (lf 3178789)) (node (lf 1482925) (lf 127007083520135) (lf 1859683) (lf 3359063)) (node (lf 15906250925) (lf 113813078204559) (lf 1974447) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 7852204085) (lf 48934106587207) (lf 2072701)) (node (lf 1269787) (lf 68723839311931) (lf 53332555767837) (lf 3522863)) (node (lf 127005875314855) (lf 14564270279) (lf 15638257831) (lf 3440993)) (node (lf 97318524477583) (lf 62128917192721) (lf 16175177905) (lf 113259361976336))) (node (node (node (lf 11745239183) (lf 131955220676686) (lf 11745239183) (lf 11745239183)) (lf 101717107957927) (lf 118761685827734) (lf 778303)) (node (lf 14698111115) (lf 35738222010417) (lf 123709890928797) (lf 3506491)) (node (lf 12416589993) (lf 120410416455883) (lf 13282196226605859799080) (lf 3441003)) (node (lf 62126769446953) (lf 8265082710607389065360) (lf 134706483585203) (lf 1785946)))) (node (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 120410953375891) (lf 136905641320629)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 136901614297269) (lf 1117015867454554312) (lf 3416479)) (node (lf 1261710) (lf 56630151028807) (lf 53332555800609) (lf 3244363)) (node (lf 102266259726474) (lf 14832738445) (lf 8389500973) (lf 3539315))) (node (node (node (lf 2885902347) (lf 119858981978166) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 102762974726248130400632852) (lf 13872528070710125199416)) (node (lf 1237015) (lf 11584834534455803985946) (lf 120960977551514) (lf 3309861)) (node (lf 56628003282983) (lf 1035945575865450695) (lf 1982691) (lf 3539287)) (node (lf 26941189349415) (lf 1712209) (lf 131956832059566) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 117660629778496) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443154611) (lf 52232641470487) (lf 14020102025498824900668)) (node (lf 50031738707987) (lf 35738221977629) (lf 68725718556701) (lf 3309875)) (node (lf 819750800968704134) (lf 14027399305) (lf 15503777959) (lf 3539297)) (node (lf 11745419407) (lf 123709085573321) (lf 132506789224625) (lf 126453501706256))) (node (node (node (lf 11745222791) (lf 119861129461846) (lf 11745222791) (lf 11745222791)) (lf 828762948696850582) (lf 66526426882133) (lf 8658067553)) (node (lf 8043618171440365453450) (lf 96718788228421268288241712) (lf 139103053717661) (lf 3375425)) (node (lf 15637749897) (lf 119860459298954) (lf 136905372803273) (lf 3178861)) (node (lf 106114751783085) (lf 63227757764691) (lf 134156727763122) (lf 1982578))))) (node (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 106114751783057) (lf 50033618214931) (lf 66528306159701)) (node (node (lf 44532435656719) (lf 136353804124246) (lf 44532435656719) (lf 44532435656719)) (lf 1515577) (lf 66526963769417) (lf 8657969249)) (node (lf 85837127663781805736280076) (lf 1581240) (lf 9298167940976811278492) (lf 3522881)) (node (lf 3959791659) (lf 6241787981) (lf 7315677259) (lf 3408241))) (node (node (node (lf 11208417415) (lf 119858445107246) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 1089988771796639890) (lf 139104664330421)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 12765570287955625001034) (lf 3383707)) (node (lf 53330676293661) (lf 12027664488512367419398) (lf 106390194929471084095471648) (lf 3457359)) (node (lf 3288702989) (lf 12322848423588720623686) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 11476770955) (lf 138550679928886) (lf 11476770955) (lf 11476770955)) (lf 1089973376486105234) (lf 16443449557) (lf 136905641107641)) (node (lf 14429642899) (lf 12550815898) (lf 53332555817037) (lf 3326247)) (node (lf 56628540137479) (lf 5436416071) (lf 1612345848116297798) (lf 3473755)) (node (lf 11142112670088899674150) (lf 62128917192783) (lf 62129454063665) (lf 3539327))) (node (node (node (lf 43433863536651) (lf 133053792796736) (lf 43433863536651) (lf 43433863536651)) (lf 31339772796967) (lf 12617996332616565440534) (lf 16980541676)) (node (lf 12550643867) (lf 4362592315) (lf 123709890977949) (lf 3424567)) (node (lf 3825606697) (lf 50033081294923) (lf 62129454243881) (lf 3457383)) (node (lf 35737416622121) (lf 123709085556881) (lf 63228563054643) (lf 1277980)))) (node (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (lf 132503030833297) (lf 12470512451469814947858) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 131956025983066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023607) (lf 123709622509769) (lf 3187075)) (node (lf 120956816408716) (lf 178126521466952) (lf 6510338135) (lf 3227973)) (node (lf 3959775243) (lf 14027432139) (lf 199018853187626) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 133052584837166) (lf 92918464454791) (lf 92918464454791)) (lf 11289920813158069854226) (lf 5973385299) (lf 1135043461982617780)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 121510733439179) (lf 3490077)) (node (lf 160532187676712) (lf 113812943986823) (lf 15101296856) (lf 3162451)) (node (lf 11611234445) (lf 14027448523) (lf 138554371571884) (lf 3219847))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 16443416725) (lf 136905573990584)) (node (lf 14429905047) (lf 35738222026805) (lf 68725718605901) (lf 3440943)) (node (lf 100617059377319) (lf 7047094345) (lf 15638257891) (lf 3318163)) (node (lf 11142112669538808283150) (lf 62127843418129) (lf 13577380161131920359472) (lf 100065222246416))) (node (node (node (lf 113809185431691) (lf 119860592590926) (lf 113809185431691) (lf 113809185431691)) (lf 11437260579666835947542) (lf 118761685926086) (lf 139104597410012)) (node (lf 12550627475) (lf 4228341807) (lf 121510733389981) (lf 3326265)) (node (lf 12416524455) (lf 5302214667) (lf 66528037642281) (lf 3342697)) (node (lf 62125695688721) (lf 132505178546321) (lf 1666395090623021106) (lf 1572928)))) (node (node (node (node (lf 4765048839) (lf 133051376877596) (lf 4765048839) (lf 4765048839)) (lf 132504104607889) (lf 118211795902611) (lf 13724936103172250435636)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 11511056563710617616424) (lf 136904298930377) (lf 3293443)) (node (lf 10335993998) (lf 14228750536) (lf 6376054863) (lf 3162439)) (node (lf 102816082649227) (lf 15906513101) (lf 8389533805) (lf 3424627))) (node (node (node (lf 1138699) (lf 105565330604086) (lf 1138699) (lf 1138699)) (lf 133602945179827) (lf 7852466261) (lf 66528305946681)) (node (lf 99516339626131) (lf 32439015923739) (lf 120960977617098) (lf 3195173)) (node (lf 12081004712) (lf 127008023109831) (lf 7718363235) (lf 3424599)) (node (lf 15906218125) (lf 13893197967) (lf 1892559) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 136351925076026) (lf 112711552966797) (lf 112711552966797)) (lf 7852236853) (lf 48934106587159) (lf 68727329366109)) (node (lf 32437539397651) (lf 68723570860085) (lf 68725987057741) (lf 3211569)) (node (lf 100617059360903) (lf 15638012103) (lf 15504007367) (lf 3473761)) (node (lf 11879702695) (lf 101553901283135817486237712) (lf 16175145169) (lf 117657408552976))) (node (node (node (lf 13892722831) (lf 133054732320846) (lf 13892722831) (lf 13892722831)) (lf 101717107957911) (lf 118211594469526) (lf 210015311609918)) (node (lf 14698373275) (lf 35738222010401) (lf 139103322218701) (lf 3522875)) (node (lf 11879653513) (lf 120410282221707) (lf 136905372803303) (lf 3457387)) (node (lf 62125695639569) (lf 8855378520966094717072) (lf 133605898215603) (lf 1835104)))) (node (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 63225610018867) (lf 133605092909203) (lf 139104664576213)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 106115288719529) (lf 1794139) (lf 3449251)) (node (lf 1228942) (lf 56630687948871) (lf 53332555735073) (lf 3342667)) (node (lf 1417261) (lf 15906480269) (lf 68727060930637) (lf 3277173))) (node (node (node (lf 5033385995) (lf 123157516910646) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 14564368595) (lf 13872528070710125068344)) (node (lf 47832446984211) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3326245)) (node (lf 56628540153895) (lf 963883583378350214) (lf 1892455) (lf 3211609)) (node (lf 26941189349391) (lf 53331750412365) (lf 1974385) (lf 3408255))) (node (node (node (lf 1171471) (lf 119859653066816) (lf 1171471) (lf 1171471)) (lf 12416622741) (lf 47834326425623) (lf 14020102025498824769596)) (node (lf 50031738707979) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3326259)) (node (lf 1035923583082487942) (lf 15638143177) (lf 1044962122311188646) (lf 3162467)) (node (lf 792729753094504590) (lf 114912858284177) (lf 1085497268139327664) (lf 131951059927056))) (node (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 101167352135846) (lf 53332287348809) (lf 8658067521)) (node (lf 1286173) (lf 96718788228421268288241696) (lf 139103053652125) (lf 3408193)) (node (lf 8560118009301034123400) (lf 1679437) (lf 136905372803241) (lf 3244397)) (node (lf 97318524526737) (lf 47834460741651) (lf 1099011914909499570) (lf 2031736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce3ed81ef1051 0x22d60f781f91041 0x22d43e681ed0fa5 0xf1c28883a6916b) (w 0x22e61ac8316916f 0x1d8a45dc8b50b9d 0x158c44e47638f7a 0x1ef437e48bd912e)) (q (w 0x1c1e3528706917f 0x1b2a3d4c7ab0f51 0xba440e48c18f7a 0x1eac3aa481d85d6) (w 0x23162b1863a9187 0x2a4463c0210011 0x1a9c3dd86769193 0x23363de87a69197))) (q (q (w 0x1eea467c7bd0ea1 0x19dc3a888d18f7a 0x1bc246ac52911a7 0xf543ee48d78f7a) (w 0x1a843b348d99142 0x1e9a46ec54d11b7 0x237e33b88d191a2 0x233437148e1918a)) (q (w 0x238e1438280919b 0x22e2472c04d0011 0x1ef43c248e7871e 0xc5a475c7bb11d3) (w 0x71a1edc3db07be 0x23043c248ed8286 0x23c60f6830291df 0x23ce44784cb1029)))) (q (q (q (w 0x205247ac7c50ced 0xbbc41048f785a6 0x22ee2b188ba91f3 0x207a47dc18b0395) (w 0x173a47ec2eb05ce 0xc0c29488ff8c72 0x240637e87510f0a 0x1b62481c2410011)) (q (w 0x4bc11786b50f5a 0x241606781208db3 0xbf2483c28f04d9 0x984317490985aa) (w 0x183c16b865c9217 0x15bc2e5490d8cf2 0x74019490f83d2 0xd4c1ac8474803b))) (q (q (w 0x244e2ae84749223 0x199a48ac25b0485 0x235c37e49178362 0x1a5435d812e9233) (w 0x14c421f88e69237 0x247625e84bb0a5e 0xc3a48fc6190bf9 0x22388c6950e22)) (q (w 0xb2411d8921832e 0x1ed43a94923858e 0xf8429949258f66 0x24a6040811c924f) (w 0xc02495c0790011 0x1d6c3ac492d85ce 0x149c498c705125f 0x1c9e3c687269267))))) (q (q (q (q (w 0x14ca49ac2130615 0x1a2c3fb493787d6 0x1ca63ad87289273 0x1a7c373493b8da6) (w 0x1ecc3da86fe8d3f 0x1bfe3de87408dcf 0x1a8c37a493d8ea2 0x25063da86f2927f)) (q (w 0x214249fc93f0e91 0x227a4a1c8490d16 0x1a2c42f49458cfe 0x1bfc3d849479116) (w 0x252e07280089293 0x1a6c38a494d81c6 0x254635f830f129f 0x13cc4a9c3dd062d))) (q (q (w 0x14bc4aac53309ee 0x2566271895292af 0xc5a3e0c7c10ced 0xc224adc4f709e6) (w 0x11ba4aec66b036a 0x145c43e495f8836 0x1a8436849618a2a 0x259603d800892c7)) (q (w 0x7324b3c8c10f61 0x9c24b4c6a70d96 0x16ec410496b850e 0xf6418b496d90b6) (w 0x25c607a800892df 0x145c43e897381e2 0x1ef437149758a2a 0x25de10d82ba8dc7)))) (q (q (q (w 0x139429888e7096d 0x25ee3d5873692f3 0x1f0a39ac7bd0e69 0x1b4633b86d10f1a) (w 0x1a9436a497d839a 0x25fe4bd87248dab 0xc5a4c0c1fd0611 0x1204422498389da)) (q (w 0x1d424c2c83f1076 0x1ed43d949878e6a 0x2184147889c9313 0x1ebc35b498b907e) (w 0x149a4c6c12f0dda 0x472351c6a30eb2 0x2646079898f80f6 0x1b6a4c9c1fd026d))) (q (q (w 0x8c635d82310d2a 0x1afa34ac70b061d 0x1c5434dc12f0d36 0x12f2129c30f04a6) (w 0x1e408e46bb86f2 0x1b6e30c864e8d7f 0xb124c9c2031325 0x4ba4cac305035a)) (q (w 0x12c16646b78d6e 0x26664988300932f 0x11c24cdc0f70241 0x1e4411499d883a) (w 0x3bc004499f80f6 0x4824d1c0f31343 0x269e07989a580f2 0x20824d4c96510b5)))))) (q (q (q (q (q (w 0x204090482185e2 0x12405680089357 0x33c08f811b0502 0x26be11e87fc935b) (w 0x9cc15d89410dc9 0x26ce1bc80089363 0x17ea4dac5370ff1 0x13c00449b78c32)) (q (w 0x474063892a9373 0x8ec004492b8236 0x26f6078811a9377 0x1c824dfc0f10011) (w 0x270e3a889c18f7a 0xfac4ad49c58756 0x1d0e3da8742938f 0x272633f867910d1))) (q (q (w 0x256c18b83e50a59 0x193c32986230afa 0x21ec1f088ac9397 0x273e30c864a939b) (w 0x2746340868910d1 0x274e33e86791139 0x275634086871139 0x275e430868310d1)) (q (w 0x275c34586851139 0x27664c9830893af 0xc224edc3910a61 0x277e09b89dd841a) (w 0xc1c14f89e18536 0x200433d87fa93c7 0x279e1bc84b693cb 0x27a645184051119)))) (q (q (q (w 0x27ae16a82d31035 0x19dc18088bf0f75 0x204a4f6c2e3117f 0x219a4f7c85305a6) (w 0x152a4f8c85f080a 0x263414c49f38ac6 0x105e20b8470931b 0x22aa3e2c75b0f89)) (q (w 0x27564ea88990d06 0x1e2a4fac2330589 0x120441849f78d42 0x134444549f9904a) (w 0x1dc24fdc811113e 0x62c15e47718f7a 0x4c409a82aa93fb 0x28060f5830293ff))) (q (q (w 0xb1416480ad0489 0x28163d587969407 0x1bf43dec7bd0f25 0x13041c8837a940f) (w 0x8ec1634a098976 0x283603f80089417 0x1b9c17f4a0f81e2 0x50c44646e78cbe)) (q (w 0x1fc4b24a11907a 0x28563d386409427 0x33450bc0c70011 0x286e06689709433) (w 0x96c1634a1d814e 0x288606689a2943f 0x4da511c11f023a 0x5d409b4a25835a))))) (q (q (q (q (w 0x28a63d6868c944f 0x28ae09780010d6a 0x1f42516c185031a 0x1f62517c84b00ee) (w 0x28c607b89a300e2 0x1e52519c50f0fe5 0x11641374a358f6a 0x1a743d386e50c7e)) (q (w 0x19c43c987950d4e 0x233431f44598cea 0x17b422e845304de 0x114e33a867108b2) (w 0x1fda22cc18b039d 0x86c13e445d9466 0x1a3400047938272 0x314004468d8d1e))) (q (q (w 0x1e1a466c0cb0d1f 0x18142f64a339312 0x28e63da86cc946f 0xa3c3ff4a3b8de6) (w 0x28fe48c82bc947b 0x290642b818b1061 0x12ea521c18b0fd9 0x14343fa4a4581ee)) (q (w 0x29c0044a478fee 0x19d411482be9493 0x1a9635286f69497 0x197a37bc7b91496) (w 0x50c2a647b98c0a 0x293646b87b09497 0x1fc08f4a4f8576 0x294e35086e894a3)))) (q (q (q (w 0x173a229c60508a5 0x1c8252ac3d503de 0x1a84381472191d2 0x23a630186648d43) (w 0x19a2350c6a10f15 0x1f4004478b8c06 0x2966025811c94af 0x12dc4c1c4e91305)) (q (w 0x2976014800894b7 0x18aa52fc0ab0235 0x28e43ca4a61888e 0x17a42ca88e88f2b) (w 0x1dde3c6877691d3 0xaea3b3ca530ecd 0x62c2c8478d8452 0x1dce3da87729473))) (q (q (w 0x110c2134a538dca 0x299614f830494c7 0x19aa2edc5db0b59 0x1eac3ba4a678b2a) (w 0x17a42c687978f2e 0x29ae35282b894d3 0x9b2477c8ef0395 0x112c3354a6d8286)) (q (w 0x1cbe3d6872e94df 0x283c3f84a718e16 0x21ea507c0490fea 0x13844ac4a738c0a) (w 0x29d6297853312b3 0x1f7a53bc3e10a59 0x7b453cc82d03d6 0x22d453c4a7b8376))))))) (q (q (q (q (q (q (w 0x29f62cb866094f3 0xc5a53fc62f0bf5 0x11c41968a818916 0xd541a04a8388ee) (w 0x2a1e23b8471150b 0x11d2544c0af0011 0x1302196c48f065a 0x165c2e64a8b8836)) (q (w 0x1d963d58764951b 0xc5a547c2470501 0xb6c4044a9189c6 0x9c01584769527) (w 0x2a5e2228316952b 0x26a254cc5370a99 0xc5a4d4c85b00fe 0xd8418b4a9b888e))) (q (q (w 0x123c18b4a9d888e 0xce423b4a9f8916 0x2a8e1a983169543 0x172a552c497062d) (w 0xa12519c6611466 0x4c41564aa78436 0x2aae0c588489553 0x28b2556c441062d)) (q (w 0x9843164aaf864a 0x2a42558c64b0ca6 0x14dc4314ab389c2 0x2ade0ba82a8956b) (w 0x9c2474c8e90b19 0x180c32547678ece 0xa1c2b086529573 0x2af612d82a89577)))) (q (q (q (w 0x192c327817b0b01 0x2b060bc8652957f 0x172a561c7770b21 0xa41dd4ac58a86) (w 0x13044a98973022a 0x25ba4a9c4b709c6 0x23bc2e6496f87ba 0x254c27084b6958f)) (q (w 0x72c4b3866092a7 0x19d4338818b0b2e 0x1fc03d89be92cf 0x254e4a9811f0236) (w 0xa044dfc16f02bd 0x2ab2565c2851593 0xeec29783dd07b2 0x11ba566c46d08d2))) (q (q (w 0xeea1d8c5330762 0xec4235848b12de 0x1ec08e8051159a 0x2b3e28a87f4959b) (w 0x4cc09a82190611 0x2b3e56787f095a3 0x2b4e35387b10cc1 0x285e50b8acd159d)) (q (w 0xc3c0008a290e15 0x28a648a83068e17 0x28aa566c5b90a75 0x289a56ac21d044e) (w 0xc2418389ff04c2 0x21e428a889295af 0x2b6e56685fa95b3 0x2b344d18a290bf5))))) (q (q (q (q (w 0x1104297492b9256 0x2a7c18b847115bb 0x2b86544847695bf 0xf9c04185b90682) (w 0x1241d9891115be 0x2bc495842895c7 0xd0418584771216 0x24ae08d85b903b2)) (q (w 0xb6c32f8a4d0571 0x203c30282290316 0x2244413884f112a 0x2b9633a8671107a) (w 0x62c16d86f70cbd 0x21ec405884b0c0a 0x145441c88771046 0x2b456b85fd15ca))) (q (q (w 0x24ac00480af01de 0x2b6456f895b09f2 0x130c02480d50ce2 0x14cc2478531088a) (w 0x285c08f811b15c6 0x1bdc1dc8ae08def 0x285c08f811b0092 0x15740ee815e8def)) (q (w 0x2b414f8477050a 0x12400489ad015e 0x11c2495c11f0236 0x1bdc24889ad9512) (w 0x47c08d80491256 0x5d415546f7942e 0x285e18483071257 0x2b44544c3eb062d)))) (q (q (q (w 0x2403c806d142e 0xd6c18b4ad9823a 0x13942718ad91562 0x33c23485330a5e) (w 0x104c20e89730236 0x47256cc6f70836 0x2a8c2374adf80da 0x2a7c27184e10a66)) (q (w 0x2a8e37b8ad909c6 0x14bc1c783591501 0x2b6455184b70a62 0x91c14246f78dee) (w 0x2a7c1f28ad1142e 0x3dc20d84b10a62 0x17ea540c4910236 0x2a045674aa38a6a))) (q (q (w 0x1f4011807108ee 0x1fc0128475000a 0x1bde37b80cd023e 0x14ba540c23d0509) (w 0x126c56cc533072a 0x21b2570c311062a 0x25864b0886f0a26 0x276a571c5ad0cc9)) (q (w 0x1fca4edc37d075e 0x144c3fa4ae58dee 0x47a574cae515cf 0xc5a575c11d014e) (w 0x145c3f94aed87da 0x13041db8aef8fe2 0x3c408d811d0156 0x14ba578cae90dee)))))) (q (q (q (q (q (w 0xc4c579c53111ce 0x12cc463811a95eb 0x2bc4574804d15ea 0x2bd611e82cc918f) (w 0x9fa57bc29f060d 0x2be6099829b02be 0x4ba57dc5170fe1 0xa84183495192a2)) (q (w 0x259e0f7896695fb 0x220c57fc5b10a75 0xc1c13b85fb12ce 0x213416d83130c5e) (w 0x2be24b3c889101a 0x259c11b8ad10b62 0x1f5c0698af515fa 0x1e4036804b104a))) (q (q (w 0x13942138afb0012 0x130401084c309ce 0x2bc4574811b123a 0x231c18986f700be) (w 0x7bc1e58ac6918f 0x16c444185970316 0x20ea4b3c6750ce2 0xaec0a1821b050a)) (q (w 0x1a9c36586f1039a 0xf2c2b185cf0f0a 0x2b1e33a867103de 0x72c2ca81e10bbd) (w 0x1a743d886cd0cc2 0xaf437886f30d4e 0x14cc0c584c306be 0x19d433883eb0a62)))) (q (q (q (w 0x1ec40a189688d3b 0x180c150865f1076 0xd6c261864b0ca6 0x221c24b85330a5e) (w 0x1a7444181ef158e 0x20943eb89671102 0x1f4011807105b6 0x244068889109a)) (q (w 0x1bdc33a867110da 0x3d406a805f15e2 0x231c07480f7022a 0x127c507469d95d2) (w 0x1a74379c51715d2 0xd64297469d918e 0x1a7427288c78a62 0x111c332469d95d2))) (q (q (w 0xf942e9831712d3 0xdec21f84b6941f 0x2bd61f28ac7862e 0x2ba448e86f315c9) (w 0x284c574869d1566 0x12c44a9469d95e2 0x10fc4b746f38966 0x14c429783af12a6)) (q (w 0x2ba434e811d0de6 0x1f5c28b87d48de7 0x21344b385bc92a7 0x1fc428b80651112) (w 0x145c4124ae592a6 0x145c43a4af99046 0x6ec5724afb9106 0x191c4c9830a95cb))))) (q (q (q (q (w 0x28a457085fb0c3a 0x47c00480cb159a 0x1a7408e80f701ea 0x10fc18b8af1084e) (w 0x14c4297835915d2 0x18643324b018dee 0x2c0457c8ae51607 0xe3c57084b7084e)) (q (w 0x2bc418a83e7072e 0x14bc1ac8af501ee 0x2ba407a86f30a62 0x2b9637b869d023a) (w 0x20ec11481431361 0x220444280cb05b6 0x25d44068889109a 0x2f406a86750a2e))) (q (q (w 0xd645728ac69363 0x47407a85310a5e 0x2b1e3798ae90d3a 0x14ca572c6f30fe1) (w 0x14f42af835f06b6 0x26c40138029062e 0x3dc08f8ae512ea 0x1bdc34e811d01d2)) (q (w 0x2b1c27184e509c2 0x50c44049b195d2 0x7bc0328967039a 0xfac365895315f6) (w 0x1ec429986a707da 0x180c56b865f092e 0xb6c41d8a290bfa 0x222442680cb062e)))) (q (q (q (w 0x19c428b8975101a 0x3dc08f8af10cea 0x130c37b86f301d2 0x12c427184e509c2) (w 0x1a7408e8ae9158e 0x1bc44fe46cb9362 0x180c32f87b10d4e 0x32c16d8a290bfa)) (q (w 0x24425880b10f6 0x19d433889b10d96 0x3dc07a80d515e2 0x130c379811f01d2) (w 0x2ba456384b109ca 0x1802353c69d023a 0x240658acd1452 0x19841148a4e8d97))) (q (q (w 0xb6c2cb883b0de3 0x222442688850196 0x19c428b8975101a 0x20e241dc0d50cea) (w 0x32c16d85970de2 0x212c405887b10ee 0x2bec365883b0012 0x12c43538af90b6a)) (q (w 0x1bcc56384c309ca 0x35407a80f701d2 0x2bc434e811d023e 0x19d433886f715d2) (w 0x1f540f588228d3b 0x1fca353ca790b66 0x50c3fc46cb95ce 0x1bce05580d28de3)))))))) (q (q (q (q (q (q (q (w 0x1bde33e868b10d5 0x149219fc355067d 0xc54283483b9332 0xf5429445058a0a) (w 0x254e03d811e8a0f 0x11c23c7c75b0f1d 0x112c2fc49678836 0x2666272866892eb)) (q (w 0x26c6325817b0c9d 0x27f623b835508e1 0x23a118c231025d 0x22527c395073a) (w 0x12ea563c0c901a2 0x180256bc4c10722 0xa6c4c94ae5847a 0x2bc61f3853095d3))) (q (q (w 0x18fe33b88d10c7d 0x234c29248d18c0a 0x2bd63a187be91a7 0x132457cc677094e) (w 0x1c2a57dc50d0cfa 0x11c21b3c36706da 0x1441bd4b018922 0x18aa582c4bb096e)) (q (w 0x16ba583c25d0bea 0x3dc16345af8736 0x164c15b85ee9613 0x129c56987409617) (w 0x2b4e2cb858c8e83 0x2c3620383fb0e15 0x2a22552c4951549 0x9741624a8987ca)))) (q (q (q (w 0x24400c8032961f 0xcdc23b4019812a 0x2c4e07180089623 0x149258ac4c90955) (w 0x1e6a49ec4a9127a 0x2c5e3a485e90eb6 0x17ea3acc78f0eb1 0x1cfc244478f847a)) (q (w 0x1226187870d0f5e 0x1cfe2b283d10b91 0xe9a58cc0e90239 0x4da58dc5291386) (w 0x230c2924b1d854e 0xf0c29447378e6e 0x19dc3e2873a9187 0x2c7e3df86768f8b))) (q (q (w 0x234a590c34108e5 0x13244694b2389b6 0x1ecc3da87be964b 0x196c3dfc6770f67) (w 0x1c5638a830e964f 0x1972594c153026d 0x233c2914b2b8f62 0x1d6c39d47bb8f76)) (q (w 0x19dc3d986608e77 0x233e35287c68f67 0x1baa596c677057e 0x9bc3e386eb8e12) (w 0xb6c3d947098cee 0x11bc01484708f67 0x2cc616d82ba965f 0xc2a599c2870615))))) (q (q (q (q (w 0xd042374b3582f6 0x2ce623c8b37965e 0x2afa59dc3c70b99 0x12442964b3d8922) (w 0x2d06013815e967f 0x2d025a1c27f0502 0x18bc13f82810266 0x95430a4b419216)) (q (w 0xe6c1cb852c968b 0x2d262218abe968f 0x4da475c8eb0ced 0x158c2a34b4b8546) (w 0x1d544bd8462969b 0x2d4614f827e969f 0x192a387c70f061d 0x110c3254b538aee))) (q (q (w 0x2d5e06a84aa96ab 0x197a5acc1730b01 0x261c2914b5b8c06 0x1c4e389830e96bb) (w 0x18ba5afc5350bf1 0x2d862fc860104ba 0x253e187894f0d8d 0x15d25b1c7a10c25)) (q (w 0x2d962a3854d02ca 0x19da5b3c491166d 0xfec1b347bb8f76 0x29c41874b69880e) (w 0x1d263ad874894e3 0x19da5b5c0fb0981 0xbb440f48cf919e 0x2db62458b36903f)))) (q (q (q (w 0x4da467c8cf0575 0x83c09b4b6f841a 0x2bd42544b71842a 0x11142994af58cee) (w 0x39c1634b738a62 0x2dde4ad866496eb 0x22da5bcc31f074d 0x2a40044b7b863e)) (q (w 0x2dfe19b846e96fb 0x46c5c0c049023d 0x2e164df82849707 0x193a5c3c3190755) (w 0x5c400e4b898542 0x5c61798a78803b 0x1a9a462c6811189 0x143458a46a785e6))) (q (q (w 0x243e340890e94f3 0x241a484c2e71211 0x1a1c283490785d2 0x2c5627a852e8a0f) (w 0x20ea507c52b141d 0x144458d483b8d16 0x2c962868b249637 0x27b249ec50d1279)) (q (w 0x1a1448049ed8cfe 0x1a5e34b80009203 0x234cc6990001 0x1a4c00046918d22) (w 0x1a4e35a812e8003 0x4ba35ac6b9025d 0x1b8412c412f8d7a 0xc3e386830e84b3)))))) (q (q (q (q (q (w 0x19da21ec7330879 0x1f0c33b46b98f8e 0x9663da82588cef 0x1aba21ec7ab0879) (w 0x1eb43af46af8eb6 0x1b863d687168d7b 0x1ab2355c7ad0d55 0x1eb436046ad8f5a)) (q (w 0x1b263d686c88d83 0x1ada348c7af0d21 0x1ebc18746b78f5e 0x63d28000861f) (w 0x1c3a35ac7a50d69 0x1d3c34b470d8f4a 0x1c3e3a787128d2f 0x1b7a363c6fb0d8d))) (q (q (w 0x1bec37746df8df6 0x1a6637d86988ddf 0x176a37dc443160d 0x19fc48445db872e) (w 0x1c5e34088ba8e27 0x2c92399c3eb141d 0x11f4387474f8cfa 0xe44296447d8906)) (q (w 0x1d6e30e81368907 0x192a3afc36b16f1 0x1d0c39147a58bae 0x1eae06d8b308e47) (w 0x18f23d6c2771229 0x1e9c2e5865d05ea 0x2c7c46589f71312 0x8c14247af8cee)))) (q (q (q (w 0x1f0e16982fe8f6b 0x1f1e2b4856b12a1 0x66245dc02101a5 0x2ac5654909809e) (w 0x2bc1634a0f800a 0x2c9646586fc960f 0x1642598c8eb0b99 0x84c09b4b79856a)) (q (w 0x2e361bb84bc9717 0x18024bac44112e9 0x1a6a5c7c5fb0886 0x3cc0044b9185c2) (w 0x19844a484aa9727 0x252616d84d101b6 0x1c2a5cac61b16a5 0x225cbc3210636))) (q (q (w 0x10c0854b9982b6 0x2c7a085c0e5023a 0xfe45af4b9b8e86 0x2e76055842496bf) (w 0x18025cfc0b10849 0x13e45784ba18a6a 0x2e9602581989747 0x17f25d3cb250605)) (q (w 0x1407e4ba987f2 0x86c1fc8ba09757 0x2eb60c389509743 0xa02551c21b1545) (w 0x238a5d7c23f018a 0x165c5984bb18436 0x2ece19d80089663 0x12ea5dac16d04fd))))) (q (q (q (q (w 0x2ee606a8bb787f2 0x12da5ddc23d058d 0x2cfc20d8bbd871e 0xcec23b4bbf89c6) (w 0x2f0e0f083089783 0xc8e03183230755 0x197a205c40b06cd 0x2f42334bc58f62)) (q (w 0x2f261438306978f 0x1d062cb836b0e81 0x151c25387490ed1 0x2c723b4c36b063e) (w 0x17942544b1d854a 0x4da2f2c65f0f56 0x3145094bcb8416 0x1c40368008979b))) (q (q (w 0x2f4630185e8979f 0x1dba3b6c70f0ed9 0x1c3c3c04bd38d32 0x1adc3b585708f03) (w 0x16343bb87388ed7 0xdac18f853708c2 0x1c408f4739880a 0x16842cf895097ab)) (q (w 0xc2c0f085ce8b43 0x1e9c32082870c6a 0x2f5e3d3863b0f0a 0x17225ecc8eb0b91) (w 0x175c5aa4bdb8b2e 0x2d5631186688baf 0x11c25eec6230cc9 0x36c2f24bdf87f2)))) (q (q (q (w 0x1a842e745e589a2 0xa7c10c4be18606 0x283e0588a0e97c7 0x2f9606a821b058d) (w 0x129a5f3ca050e89 0x9423b4b17962e 0x103e538840e97d3 0xcaa57cc36b15f1)) (q (w 0x24bc291432b8022 0x2fb61e387ba97d7 0x2fbe27e84ff062d 0x1e0a5f8c3150939) (w 0x11144b44bf38d36 0x2fd62cb865a92d3 0x2fde18c83f908dd 0x11d423780ab0851))) (q (q (w 0x2fee10b830897f3 0xcae1d4832b074d 0xc84232800d0759 0x2d165a2864097fb) (w 0x2ffe30f84150bf1 0x17ea5a2cb450c75 0xe0c1d34c018c42 0x3434c4c03870e)) (q (w 0x1a661d583a70076 0x1184232809d0821 0x104434c8730980b 0x10462308465013a) (w 0x137a603c0ab0011 0x17e226fc70d0e9a 0x28c206474d87f2 0x2f02604c5eb0bd2))))))) (q (q (q (q (q (q (w 0xd5424e4bc181a2 0x17f423b84471817 0xe0c2c64c0d8192 0x1a6c3b74383871a) (w 0x3046198846e981f 0xa125fac60517e9 0x97409b4c1382b6 0x2d3e5a78524982b)) (q (w 0x2fc260bc33b08e9 0x86c1374bf18622 0x306e37e83029833 0x307625e80af084d) (w 0x14c260fc0ad0501 0x3544bb4c219512 0x24b24bbc4bb0bfa 0x1182611c2d5164a))) (q (q (w 0x2c45834c25863e 0xbf2613c427160f 0x18342d0829503ea 0x30a6330865f0c1e) (w 0x14ba2cfc59f0b91 0x2fe2615cc210916 0x2fe2616c31306a6 0x12f2617c3130662)) (q (w 0x1c0578c3186f6 0x9fa619cb05084e 0x1e2c31f4c35847a 0x46c1fc8bc6986f) (w 0x13ac18b4bc78976 0x85c18544eb89de 0x30e6301864c89df 0x11d261dc0cd182d)))) (q (q (q (w 0xccc23a4c3d819a 0x1a8e35188f4987f 0x1982620c76d0ae5 0x136c16d8527124a) (w 0x310e02f811c924b 0x23a2622c5a50cc9 0x12ec25e83f906ca 0xa0c12d824691d3)) (q (w 0x32c0ad8c47850a 0x312e23c864e9893 0x48423a805f170d 0x124c2468316970f) (w 0x313e0688c16989b 0x22e2628c44b1561 0x2ac245cc445072a 0x12da629c3130afa))) (q (q (w 0xb5417f4c1d983a 0x315e16a892c98ab 0x9c0b7827902b9 0x193213cc4750abe) (w 0x194a62cc625053a 0x19a262dc33104f2 0xd6c5584c5d8c4a 0x1b240c84c5f8626)) (q (w 0x28142f441918d26 0x282c00446c98f82 0x318602480089417 0x15ec631c2a30ca5) (w 0x319e312813698cb 0x31a62c081330c59 0x4da205c4010815 0x10146124c6b8466))))) (q (q (q (q (w 0x18023e2c7c5184b 0x83c2ef4c6d8842 0x12da2d4c5a918df 0x2c0a638c39b0726) (w 0x6cc0894c7389da 0x106c6388c4c98eb 0x31de1ca831698e3 0x17f25edc3c717b5)) (q (w 0x31ca63cc61d0472 0x199a638cc4d18e2 0x2e7c2fd4c738b4e 0x8f45a14b9f8bf2) (w 0x31f635e869298f7 0x4722f2c2db0bc9 0x5e42c04c7f80ee 0x7ec35b86d682f3))) (q (q (w 0xc4c3118abe83f7 0x15fc2bb815e8daf 0x17bc12786169903 0x2d5418b4c838bd2) (w 0x260c5ee831696ab 0x1946143865097bb 0x1d642e64c858c06 0x13ae27584bc990f)) (q (w 0x118c23080150651 0x5c38c83269913 0x140a00bc549061e 0x7d434d4c8b8626) (w 0x4fc2a44c8d83e2 0x92c36c4c8f8ad6 0x2d8e3878b629923 0x12aa649c391152d)))) (q (q (q (w 0x2d8a64ac8f50e92 0x11c264bc257086e 0x17e264cc41f0192 0x196a64dc4150c36) (w 0x11c264bc661192e 0x10bc2074c9d883e 0x327e028811c881f 0x14a2650c70f0f41)) (q (w 0x63c2c94ca38902 0x329e21f8428994b 0xcdc23a80ab16fd 0x2bc0538b109953) (w 0x1e6e39d879a9623 0x28aa655c5a50cd5 0x5b40ae4cad831e 0x32be18a85ac82bb))) (q (q (w 0x14a432085c70605 0x232c49787a90dfa 0x173a658c8f50f82 0xf542838cb38eb2) (w 0x32de2028462996b 0x46a65cc40508c1 0x24fc15e4cbb818a 0x32fe10d827e997b)) (q (w 0x192a660c6250c9d 0x256a661c6651172 0x33162998531092e 0x199a663c6210cd1) (w 0x8345c54cc98c42 0x332e35282bc9717 0x2a92666c43f1609 0xa9c3294ccf87b2)))))) (q (q (q (q (q (w 0x334e0da866699a3 0x141a316c4470c59 0x2f2a643c3d5190e 0x1dc08f4cd58422) (w 0x183c30685a099af 0x26243398bf499b3 0x36c25447538ea6 0x33764c5863c99b7)) (q (w 0x11d266fc027180d 0x10e41294ce18672 0x4140b381a70716 0xed42604105820e) (w 0x148a083c41d08ee 0x24cc62b41a7938a 0xb6c33042538992 0x15b42b785a08717))) (q (q (w 0x10e63508a8c876b 0x2542499c0150d2d 0x159438a49c5890a 0xa4c16f82fe99c7) (w 0x78c0f3869299cb 0x13e427a831699cf 0x33ae1c485a299d3 0x33b60f181e7025d)) (q (w 0x19aa677c0f70981 0x7540ae4cf189e6 0x132c49e415d8046 0x111c21f85f883ab) (w 0x33ce21f8424927b 0x2a4267ac0a30db1 0x10fc5ce4a91888a 0x2c6e1e48b1a973b)))) (q (q (q (w 0x2d1267bc2390589 0xf8c2984b459942 0x33ee105830899f3 0x6267ec241058d) (w 0x33fe04a817d06c6 0x17ea680c1b50cd5 0x196a681c2390c3a 0x9423a465b8c66)) (q (w 0x2d7c5694d05823e 0xb2405682c496bf 0x3146628864a9a0f 0x31a65588c69157d) (w 0x11d238ec6b50e39 0x72a66fc46f19be 0x62c4774d098daa 0x2b4c44f48ef951a))) (q (q (w 0x28fe51f892c9a17 0x11d2686c27b0599 0x110463b4d0f994e 0x90a63bc4c1097a) (w 0x344630085f904ba 0x472689c59d0cb9 0x26f250dc11f1436 0x107454349bd818e)) (q (w 0x345620d8600883b 0x106c2fc825d0c01 0x345c12186009a2f 0x10e462b4d198836) (w 0x48c496443983f2 0x10fc23a4d1b85a6 0x214268ec3391542 0x31c08d4d1f8316))))) (q (q (q (q (w 0x348e07a811c9a43 0xc5a692c4f1021d 0x26f45094d278662 0x14443f88a4708ba) (w 0x11744de8a1b0fee 0x5bc547445d948e 0x286e623815f0266 0x291e0a2813d1455)) (q (w 0x19a4333839b0a05 0x34a60f787d0951f 0x1aa2695c2290bd9 0x192a000c06b0002) (w 0x28d42f6406b88f2 0x34b636a81c68d53 0xc12697c22904d9 0xd5c23a4d31841a))) (q (q (w 0x945424d3386be 0x311a542c47708e2 0xc0269aca1b0046 0x130269bc1eb05aa) (w 0x2ac0904d39884e 0x13c425e4d3b81e2 0x1c0694d3d81d2 0x110425e4d3f8006)) (q (w 0x114a5b5cb6b084e 0x4e465f44538452 0x1b5435281c70572 0x9fc0658b7c997f) (w 0x11042134d418506 0x35160a188969a87 0xbb410e82d70571 0x14cc27a896e9a8f)))) (q (q (q (w 0x352e64985309a93 0x14c26a6c5ab0cd5 0x11742978d4f999e 0x354e1aa83429aa3) (w 0x1e3a6aac5370bd5 0xc7c1d54d578c32 0x356e1e585ce9ab3 0x20da368c6d1039d)) (q (w 0x25f240ec81d1042 0x351441f48218286 0x351617887ea92fb 0x1fa26aec2e31021) (w 0x39c08d4a6d94da 0x358626488009abf 0x19ec2e44d638fea 0x359e1e383a89acb))) (q (q (w 0x1ae26b4c0f70591 0x35ae16a8a6b94d6 0xeac2a581c51195 0x71618f89c10ec6) (w 0x47a6b6c0f70599 0xbc440f4d6f80fa 0x1c8e39183a8903f 0x10a26b8c0f30591)) (q (w 0x242a6b9c4b10882 0x295a6bac5fb171e 0x23e44244a5780f2 0x218c18f885c91f3) (w 0x35e622084249aef 0x16b2537ca6f0c55 0x199c0cc839b0b6a 0xa126bdc9170cd2))))))))) (q (q (q (q (q (q (q (q (w 0x96c1624d7d815a 0x5d40b781de9aff 0x18a653786289b03 0x29be1e483d510e9) (w 0x360e26484cb1035 0x2a126c2c9a310a1 0x106c07e4d879782 0x1fa417787ec9b13)) (q (w 0x363614d81369b17 0xa140ac85bb0681 0x11dc2388355015a 0x363e0678009015e) (w 0xa146c7855d1595 0x240578477015a 0x19cc0ea4d8f819e 0x23e647e88f883ab))) (q (q (w 0x23f60678b811b1d 0xa125c0cd330b05 0x16e454280b103ba 0x244828081019e) (w 0x362c47e890500f2 0x47c03e8d8a91fb 0x17e247ec0cf11fa 0x201a6c5c4710c8e)) (q (w 0x1faa6c7c8510996 0x1fb447e82ed85da 0x36464e083a891fb 0x364e34d87610a71) (w 0xea26cac36b074d 0x38c6904d9786d6 0x14c41cc81129b33 0x107c5434d9b89f2)))) (q (q (q (w 0x367e51188fc9b3b 0x367a690c0ef1a41 0x23f46cfcd2114ae 0x33403e81209b43) (w 0x36960ab82849b47 0x288e6908a571445 0x1fa46d3c2eb0fdd 0x2a7a6d5cda11b53)) (q (w 0x343c6c34dad8726 0x3dc004807f004a 0x940904daf81e6 0x36ce12282c69b63) (w 0x36c26dacb7d0241 0x157c2de4db1819a 0x192421482c50bee 0x9423b8475087e))) (q (q (w 0x334528811f02ba 0xb244d18d691a42 0xa844ee8309035a 0x36ac47e8da1163a) (w 0x36ce50f8db282bb 0x1fa26dbc29f1b19 0x56c29d4db99a8a 0x36ee11e8a811aea)) (q (w 0x360c40784db1129 0x36f653988769b07 0x1f826dfc7c7114d 0x199a6e0c7e50c0a) (w 0xaac10c82610baa 0x10fc2148a8113fe 0x8c07b847708ea 0x47c08d8071004a))))) (q (q (q (q (w 0x370e0ba8d21019a 0x3cc08e804b0591 0x37146e180089b8b 0x5746d58da10612) (w 0x329a6e1c8fd1a42 0x285c23b84751b76 0x34840ae8dab1afe 0x3dc08f80251b86)) (q (w 0x57647e80cd0236 0xc246ddc1ad0331 0xc6d58da102ba 0x14bc56c850882bb) (w 0x46c0678db89b57 0x370e690800901e6 0x370a6e3c93d16c1 0x57647e8da102ba))) (q (q (w 0x232608e88c9058d 0x289247ec6190ccd 0x1cdc65b4da182ea 0x370e29b88408e6f) (w 0x22c049839900b9 0x23266e288c89b93 0x264c18381d31afd 0xba46dc87ef0612)) (q (w 0x199c1cd85ac83a7 0x372e1308db98cd2 0x16a0e9c1d30fd5 0x16e084810d073a) (w 0xc1a086c4790a65 0x180c5d44dcd9afe 0x1c52f8a089753 0xc4418985089b9f)))) (q (q (q (w 0x27ee6c189fa9ba3 0xc2a6e9cdd1118d 0x11e42974dd5854e 0x372c1834dd78986) (w 0x1ce03981de9b97 0x2bb20a8c20502a2 0x260c28143e787ce 0x112c5f7839512b6)) (q (w 0x193c1af8b589bb3 0xf1c2934b598c9a 0x37762b185ca9bb7 0x85409b4ddf83da) (w 0x11844bf83a69bc3 0x37962be85de9bc7 0x37663338dd90cd5 0x160e2ef85b10b05))) (q (q (w 0x14b26f3c6250ccd 0xdac2554de99512 0x37b61f783169bd7 0x10a45fc80050681) (w 0x19ec2cb8bd89bdf 0x5ec1af858497b3 0x4b411745858c92 0x1a5c36286dd029a)) (q (w 0xae415e800f013e 0x230446b81c70396 0x4b60c582fd0dfa 0x235c0e580390579) (w 0xbf409686fd1182 0x62c2c7412d8316 0x1b1649d81cc8c93 0x22c236ec579062d)))))) (q (q (q (q (q (w 0x274e4e9889f0d06 0x1bde37b894510c1 0x237629b88dd0ced 0x251617780db1929) (w 0xc1a414c9f91051 0xa8432949f98536 0x32c0ab802c992b 0x260409b402d80fa)) (q (w 0xbb4183829b1be3 0x37d624087f69be7 0x80c5324df78ffe 0x32ea176c2ed1be6) (w 0x1fba6bec0c51afa 0x91a176c2e705da 0x37ce12e85f50162 0x37e6189831507ed))) (q (q (w 0x2ac66288ab10a5a 0x11c2628cdf70fe5 0xd5c59b4df7815e 0x14ec3004dfb88de) (w 0x9fc05482469bfb 0x13cc5714dff8506 0xbb43f44ae3862a 0x1e6c2f742ed85de)) (q (w 0x24123cdc405196e 0xd5c3294e019346 0x65c5be4e0388de 0x27ea0cbc2c70592) (w 0x3102702c4c30976 0xf1c41c4c418636 0x139c48e4e079086 0x14c4245896e9c13)))) (q (q (q (w 0x383654f85329c17 0x383e54483e70431 0x176a708c0e91a49 0x1a7422e45db836a) (w 0x2e762348b9c8d3b 0x1faa6b9c0af1ae5 0x37d43f94e1385d2 0x315e33f8c569beb)) (q (w 0x2a322d4c3e90b51 0x19e43dc4a8d8cf6 0x29f633d8a7c8f73 0x369265bc513196d) (w 0x14543af4da581a2 0x30b61ac8c2c8ebf 0x3392612c5151849 0x1a1c6ed4ce58cf2))) (q (q (w 0x377e3408dde9bb7 0x3122701c4931c05 0x1a1c5ed4c49800a 0x1f1628a87c497b7) (w 0x10e269bc2eb1a6d 0x4d46e544398d12 0x361e0108d869b97 0x31026e7c0f11b9d)) (q (w 0x1a044704c41863e 0x234633c88d091c3 0x2fb25fec51717f9 0x19fc3734bed8d0e) (w 0x94e28682528dcf 0x308a643c687190d 0xb9c6b54c2385ce 0x35ae28b8de285cf))))) (q (q (q (q (w 0x2f5a3b4c5170ed1 0x19e43d74bd78d02 0xbbe1778cbe8f5f 0x32e239fc6870e7d) (w 0x14446b34cb98a26 0x359e2888dda997f 0x34da5fac68117e9 0x14445f64d378cfe)) (q (w 0x2be628a8af897db 0x94a492c67d1249 0x19fc61142538d16 0xb9e33f82e69847) (w 0x23ba39cc5170e71 0x145c0e248ef8cf6 0x376e16988be838b 0xeaa6f1c1b10b59))) (q (q (w 0x143c18f83c900ca 0x385e4ff83049c2b 0x386602884b306f9 0x2fa253fcb8f14fd) (w 0x55c6234be98042 0x75620281d49c37 0x1c05b80e300b5 0x18c19083aa80b7)) (q (w 0x130c25d40638cea 0x38760d58950816f 0x2eaa70fc5370a91 0xf243f24bab8006) (w 0xf244054e2190f6 0xa6c1824e238f96 0x389e1b589489c4b 0x23e2714c31f0a95)))) (q (q (q (w 0x2b41234e2b8b6a 0x91c002815e9c5b 0x21ec18f88a69c5f 0x38ce1a084749c63) (w 0x2d2a71ac0210505 0x38c65d4e37853a 0x38ee0ac8b589c73 0x38f6062823f0509)) (q (w 0x484140825d1c59 0x38ee71d82829c5b 0xa5e35b86ed052d 0x22c22c3c5871699) (w 0x32ea376c8a70ac6 0x47271fc0c5183e 0x318408f4e4181ca 0x2a5c2994c618236))) (q (q (w 0x14b2721cae10a62 0xc4c18a844107ee 0x15ce60785729c8b 0x391e56f80450119) (w 0x55c0044e4980da 0xf2c4384e4b9a82 0x1d408f4e4d8fb6 0x394616d87b89c9f)) (q (w 0x48260fc0c5183d 0x1e46914e53818a 0x395e2cb8c869cab 0x21fa72cc5bb10f1) (w 0x12b272dc88b196e 0xdac2c94e5d86d6 0x39860ae82809cbf 0xb121b1c3630065))))))) (q (q (q (q (q (q (w 0xbb43f64e6384ea 0x399e05382c69ccb 0x27d4484c909058d 0x84c5324e69826a) (w 0x39b611e8d749cd7 0x14ea737c5a70cd5 0x30d4738ca7f02aa 0x18a46394e73847a)) (q (w 0x13e454f4e758b4e 0x398e73181de9cef 0x39e645686051151 0x39ee40c84d11125) (w 0x7464fa81d10609 0x1be20c8c1a10321 0x80c18246f99236 0x106c2fc4203854e))) (q (q (w 0x39f620d8b2e93eb 0xb0a5adcb5b0c9d 0x8f41624e7f8466 0x3ae07582c29d03) (w 0x8f461a80270501 0x54c63582809d07 0x323438a4e85804e 0x18a631486669d0f)) (q (w 0x11c423b8355152d 0x3a261e58a8c952f 0x36e43148caf0c55 0x38d60118e34995f) (w 0x3a2e1ad83590ca5 0x4da076c0ed1cfd 0x38d40044e7f82aa 0x32bc0da86289d1b)))) (q (q (q (w 0x3a4606482809d1f 0x1ee205bc3f9016d 0x197a749c6790f7e 0x1d243d884a91752) (w 0x10425d4c8f51196 0x232c5e24411863e 0x19343168652978b 0x3a56114826e8c5b)) (q (w 0x3a5e47a87290759 0x3a6617681d30fd9 0x165c17181ed1465 0x1fec519c7ef0ac6) (w 0x1fe43f485b30d3a 0x13e42db85bb0fce 0x130c56786cb153e 0x28cc3f44e9b8cf2))) (q (q (w 0x16cc2dd869d0ff6 0x1fc426187f90cf2 0x1172519c7f30a2e 0x28cc3ff4e9d8a66) (w 0x1f9c2db8e9d154a 0x139440084e309ce 0x138c7064a3388ba 0x14ca519ca3308ba)) (q (w 0x28cc3658e9f8922 0xaa43274ea188ba 0x1ffc74d85329d47 0x3a6e519845d1d42) (w 0x1174365848f12ad 0x28cc74d880112b6 0xec43654a3388ba 0x25bc4ac88b90882))))) (q (q (q (q (w 0x11ba519c45d1466 0x1b9a74dc7f3153e 0x181409182e3147a 0x1fac34e87ff0fde) (w 0x12c408d80cf1562 0x1f9c33a84c31d36 0xd6c272880109ce 0x1ff41f387c907d6)) (q (w 0x138418b835312be 0x2b3c22e84e3153e 0x28cc3f885170fe6 0x2b3c2718a9f1d3a) (w 0x1fc428b87f308ba 0x2b343f446e79466 0x2ac658385fc9467 0x3a6e43981431071))) (q (q (w 0x193274ec2c90fd9 0x176618286670bb2 0x14dc32487970bd5 0x71a750c2290f2f) (w 0x17623cac5eb0f2a 0xc14106893518ce 0x24d636a88fa8bb3 0x15d2633c6190c99)) (q (w 0xdac4454ea58eda 0x84c6ea4ea790e2 0x1924529826c9d53 0x8a417885370286) (w 0xe14219876c94a7 0x17ac1a581690aea 0x15242a685930bde 0x14dc0c58a53038e)))) (q (q (q (w 0x1ba43bb88db12c6 0x8a413686e5146a 0x1762372c2f10286 0x2ab459745d9963a) (w 0x1db63228c728dd3 0x1762529c5b50fd1 0x62c41a45d993ba 0x49609287c8955b)) (q (w 0x34ba639c68311a9 0x365c41c4d2f85da 0x72c49d83a89b2f 0x34b669686b89277) (w 0x3aae42281431149 0x12ea49ac9350d71 0x3ab620d8ad7152e 0xd5e1ab835f12bd))) (q (q (w 0x3abe1a9835912bd 0x2a400483791bf5 0x39f44af85fd0aa2 0xc5c649844b12ea) (w 0x2b5c7568a8b06ae 0x19da758c41b0976 0x233a759c2ed0cf6 0x180c55148cf85da)) (q (w 0x1d9431e89070a92 0x3002551c7a90d3e 0x111c4854eb58472 0x3ae6010811a9d6f) (w 0x9ca75dc1ed0601 0xa8413f4ebd844e 0x34ae2028d2a9d7f 0x8bc30986df0f45)))))) (q (q (q (q (q (w 0x180c625422f849e 0x29ec45a88648dbf 0x1a2434288aa9897 0x3b0e2cb86489d83) (w 0xc225d3c28f174d 0x6547404ec5840e 0x3b2611e85fc9d8f 0xeea554c1351551)) (q (w 0x25bc03f832f13b6 0x19ec1e58b30865f 0x32f665e84aa93b7 0x1c3a46fc8df0c79) (w 0xb7c5c84ecb89a6 0x2326464811a9723 0x1e8a2cfc3cd0b3d 0x81409b4ecd991a))) (q (q (w 0x134c38a420583fe 0x3b343094ecf89ae 0x121c4614ed184aa 0x3b2e26b8eca9187) (w 0x364a769c5e11bfd 0x1c5276ac6050c1e 0x5ac2b94ed78ada 0x72c007814c9db3)) (q (w 0x4c0a54edb838e 0x52e32d85228027 0x196e148828b0d35 0x3b6a76ec0e71191) (w 0x152276fc6930d82 0x472770c5630286 0x1ddc2c74ee380ea 0x3b9e26485269dcb)))) (q (q (q (w 0x234a774c0e515bd 0x3b947594eeb98a2 0x332c35c4eed8b2e 0x3bbe1f185329997) (w 0x1092778c1f91ab5 0x1a8a779c601171e 0x3bd640684db0792 0x3bde05e813904e5)) (q (w 0x3be633085890955 0x4ba77dc0a701a5 0xf547734efd9d96 0xf9c2994ee78cf6) (w 0x3c0603e80d29dff 0x2a92781c2ed1195 0x132c66d4f058b4a 0x185e21986169e0f))) (q (q (w 0x14ba360c6c10d25 0x44a784cc21092a 0xbb43c64f0b8892 0x3c3630c86688f1b) (w 0x3c3e0538d3f01f9 0x3c4617684cb0d45 0x15242a6834b0ae9 0x33fe67f85de9e27)) (q (w 0x2a9278ac13b1455 0x121c2914f1789c6 0x3c6e15283069e33 0x132432f4f1d826e) (w 0xbb40c58a6a9e3f 0x3c86552893694d7 0x2a92791caa50a65 0x3c96298853309f2))))) (q (q (q (q (w 0x185e2f586170bdd 0x71a793c59b0c91 0x2c41214f298306 0x3cb630f86689e57) (w 0x3cbe049836112b5 0x2b52798c3f10a61 0x14ba799c06900ce 0x14f42af4f3592b6)) (q (w 0x3ce67658cec9e6f 0x37b2035c56100d5 0x62c15c4ded87d2 0x47403688cc9e77) (w 0x27c6484f3d8236 0x27e17682bd0572 0x199a648c5371dd9 0x14dc2f74f3f84c2))) (q (q (w 0x319c1af81789e83 0xd7c5f741798db6 0x3d0e36d8c671e1a 0x18942c0835f0c9d) (w 0x8dc6004f4598b2 0x190421b86149e8f 0x2fcc2d144378c7a 0x3d261c285a297e7)) (q (w 0x185a7a5c3650775 0x2a9c15f4f4d8f46 0x17c09c811701aa 0x62c17688fb038e) (w 0x164a08bc6d50d4a 0x2a9e29b8b1f0ee6 0x3d3e21d83870f8d 0x3d4634d876f1e25)))) (q (q (q (w 0x28e27a9c1ed1845 0x53c6ff4a3986d6 0x3d561f6895a829f 0x3d5e45884c91125) (w 0x149c24083c910f1 0xc641dd4f598a4a 0x7ce0f983029eb7 0x1be41724f5d851a)) (q (w 0x1be61ea88ac85cb 0x292a7afc2e31015 0x12043f14f61863e 0x328a7accf590a4a) (w 0x328a7b1c8191c46 0x3d8c26d88b11c42 0xf1c3ef4ca39eb2 0x1f72537ca6f0faa))) (q (q (w 0x19ec44c4f598792 0x3d961e4886e9ec7 0x1934222835f0931 0x13245e244998c9e) (w 0x3d9e51e87ea978b 0x1f6251eca3d0fdd 0x7b445f4f698792 0x3db630c8b9e9ed7)) (q (w 0x23727b7c8eb0b9d 0xb127b8c143063e 0xa3c3e749099212 0xbfc0f58f738fc6) (w 0x7b459d4f758602 0x216c03287d29677 0x20bc612882a9eef 0x359a7bcc8271046)))))))) (q (q (q (q (q (q (q (w 0x359a3accb3b0eb2 0x29e2659c3c71966 0x13243ec4f7b86d6 0x24c44784f7d8fca) (w 0x135438a4f7f9ace 0xb7434d4f8189b2 0x21fc345885c9f07 0x3e1e14a8b909f0b)) (q (w 0x12ac25380a10d19 0xe8e03480670746 0x35627c4c2870ca5 0x233a362c1430d8a) (w 0x36c4054f8b8436 0x5546ff4f8d90de 0x4e414382829f1f 0x28e27c8c1cd0606))) (q (q (w 0xe042554f938b2a 0x131c58f86a30e86 0x3e5e63582c69f2b 0x193a7cccb911d9d) (w 0xc1a04f9b8c46 0x2d8e1a78b629f3b 0x3e7e34281ed174d 0x3daa7d0c3b50b9d)) (q (w 0x8a44674f6b8d12 0x86c05e87089f47 0x2e665cc853a9f4b 0x12a278cc3c31e31) (w 0x38a2205c4ab0816 0x299c2c84fa78286 0xa3c24086409f53 0xc7c2a64fab8d16)))) (q (q (q (w 0x3ebe2cb88749f5b 0x3ec641c828f10f1 0x23527d9c4f10cd5 0x202a7dac47f0786) (w 0x49c6ed4fb7824e 0x4ec3b54fb98d16 0x17ec05889149f77 0x37c34b4fbd8bf2)) (q (w 0xfe425f40df81ba 0x3efe1fe870a897f 0x20222f9c5f30c99 0x50c70f4fc18996) (w 0x1f5c77a88889f87 0x3f16240863e9deb 0x3f1e4298e150fa1 0x36e27e4c18b10ad))) (q (q (w 0x17c42394fcb826a 0x1a1c33e88ac88e7 0x3f3e47d884a9f9b 0x21b27e8c18b10a9) (w 0x1944774ef59dea 0x3f4e43887db1c9a 0x3f5609981350431 0x1f52694cd2910a9)) (q (w 0x19227ebc87503de 0x12643344fd98a6e 0x23527eec6251fb7 0x257409b4fdf87aa) (w 0x3f8e1e487c89fc3 0x3f9e2938fe58fe2 0x1f9a7f4c0650f91 0x33ec09b4125824a))))) (q (q (q (q (w 0x200426d87e69fd7 0x3fbe26d88189fdb 0x3fc640584db10f5 0x14a429284c91c41) (w 0x22b426d88149fe7 0x3fde6b08fe69feb 0x37527f7cfef1161 0xf1c3fd4ff98422)) (q (w 0x3ff62938ffb8fe2 0x3ffe43780650fb1 0x31445378d630f75 0x2fb43fd50018a32) (w 0xb22802c7f12007 0x75443b500781ce 0x756436880b10de 0x225444787531121))) (q (q (w 0x3ebc33050099126 0x113405d500b90f6 0x18ea226c109021e 0x1f043d48b270b82) (w 0x223c0f78e56a01b 0x395e32a84c91efa 0x2eea807c93d173d 0x12647865011814e)) (q (w 0x10ec5a250138c32 0x39d609a8e74968b 0xa0c23b802b150d 0x3afc2ac8600a02b) (w 0x17ce2a785f29d7f 0x325664a855312bd 0x157a80bc55d08ed 0x3254321827b08d6)))) (q (q (q (w 0x106c75f85f313ea 0xc4c2238b368be7 0xf1c46a490b9216 0x3afe7fb87f4992b) (w 0x1be27fbc4470bfd 0x14a42928f7d1cae 0x4cc7388b508df3 0x39c62ac853a9caf)) (q (w 0xa0454082a11cda 0x16cc5435019847a 0x22b446888a8a037 0x21dc468887aa03b) (w 0x40860c58858a03f 0x22945208c911155 0x22be42b88b1115e 0x283c623802b1435))) (q (q (w 0x3e3e0998f8e9923 0x408e5a18d3118d5 0x21e2734c2331cd1 0x4074455501fa03e) (w 0x1f7c6e088c4a04b 0x409246cc7e311b2 0x36426e0d01f078e 0x37626c8c7510792)) (q (w 0x169c10685df1222 0x2e0457f8f47026e 0x28525c0c5b10bb2 0x17cc5ce4a159196) (w 0x153c80982830bf2 0x186463386db0aaa 0x155c5ff849c8be7 0xd56238847706aa)))))) (q (q (q (q (q (w 0x404e43784cb1015 0x11da669ccd31b71 0x2852605c4711816 0x110c58250258ac6) (w 0x19a4335862b0b56 0x363e6c7884e8b57 0x23d4497900d0a45 0xf341e88b44a01b)) (q (w 0x31cc46988e10f4e 0x1d425a2c5631196 0x7161e38529038a 0x4032813c1b50431) (w 0x1ff43fa86050992 0x403640087ff0ff6 0x356a7d0cfa10b99 0x2952475c1ef11d6))) (q (q (w 0xac0af4a558ac6 0x3dbe2b18f6ea053 0x38be5a18e2f1bfd 0x39e64548e791aa9) (w 0x32d2815c3d51519 0x14dc4744cb583de 0x3b1e763813691d3 0x1fea816c597164d)) (q (w 0x3b1c004502f8b62 0x1d446518ef49d8f 0x136c7114ef59196 0x3fb47f350319c42) (w 0x3fb64658751024a 0x40ce3e583d51029 0x263a81aca7d111d 0x3f1c425498f81ca)))) (q (q (q (w 0x2c8c8194fc7909a 0x3f7c456503391aa 0x31447efd0330fca 0x22b2819c1250a32) (w 0x22b437687e5196a 0x14644fd8beca06f 0x40ee0368d22a073 0x40f6004815b1a81)) (q (w 0x1fc281fc0cb17a9 0x146462887fb2072 0x3ba400450399cca 0x40fc821ce392083) (w 0x411e067811ea08b 0x38e40045049979e 0x474021844ca097 0xa6c827c0e5209b))) (q (q (w 0x62c15f50519c72 0x1ae439386a51f8e 0x29442d88e650cee 0xa1410d811b01aa) (w 0x412c065811f0046 0x4002829c30720a2 0x294415090531cca 0x412c065811b01d2)) (q (w 0xc22829c30720a2 0xc44280813718ea 0x2fa420a849d0176 0xa6c28c905308ea) (w 0x3a471c829f0542 0x32c08f80250236 0x31d618390512096 0x4943f682ed1fbd))))) (q (q (q (q (w 0x14646288c752097 0x3fda828c3070542 0x3fde23b8c0b0ab6 0x27d420d85b31215) (w 0x3d4756490b8a76 0x41562fb855ea0a7 0x21347e389c31945 0x41424e1cef505da)) (q (w 0x2c440044ef58b62 0x2f02828c0490106 0x12482880051b12 0x3bd4067811b023e) (w 0x270a77acc750376 0x35f24e1c1250b66 0x3f282bc00502be 0x416608d811f0092))) (q (q (w 0xa844e180cf1216 0xa7c77a905718ea 0x2fa2485c1bb060e 0x12407e80090836) (w 0x40cc067811b023e 0x415c48587ed05da 0xa840dd8c751dea 0x32ea485c307053e)) (q (w 0x40ec00489c381e2 0x40e277ad03f18eb 0x24062811f00ee 0x242c8228ef5207e) (w 0x40e618382a10b62 0x22c048835d0065 0x1146db820b06bb 0xa7c81c806d023a)))) (q (q (q (w 0x40e6485903f060e 0x107c64c8ff71af9 0x40e40679049047e 0x242c18382a10a32) (w 0x1145e5835c9fef 0x2f2e004806d023a 0x242c81f8ff720ae 0xc1c14f829b0376)) (q (w 0x46c828811e9217 0x413c0044ff7819e 0x16c482590399c72 0x6ec6248ff718a2) (w 0xc1c150829b0a32 0x34d408f504b9216 0x416e0679057209f 0x294408d80e92001))) (q (q (w 0xbb481990390196 0x412c82d89e30fda 0xa7c150829b0376 0x2fec819c90b060e) (w 0x417681f9038a097 0x47c4fd80772009 0x39940628cbb01e2 0xa6c819904b20ba)) (q (w 0xc1c150851918a2 0xa7c819903f1796 0x69a5e5c3070536 0xc6423c901f1b82) (w 0x2bc588847708e2 0x26f402f89fb20b6 0x33c824811b023e 0x412c82e8e651796))))))) (q (q (q (q (q (q (w 0xa8414f890b2066 0x6ec18382870536 0x19443c41a78a32 0x1ec090490b8fc6) (w 0xe461c88e189623 0x39821b1c17d06c5 0x6ec6254bcb819e 0xaee17682ba9897)) (q (w 0xafa15ec2ed0579 0xbb415c42bf85da 0x1eae17687aa8573 0x356247dc2ed11f5) (w 0x14546ca4d598a2e 0x37063448ef09b2b 0x39d270cc50d1e0d 0x2a47334e618bb2))) (q (q (w 0x16e09a805a9ccf 0x23c2778c233058d 0x19ec2cf48f18d12 0x230e28888c28b3f) (w 0x3b9a6eec6811bb9 0xbac5004ee78a1a 0x3c1e1748f5c9403 0x295278cc6831e31)) (q (w 0x13cc3344a558d02 0x391621f8e449ebb 0x32f2477c2ed11dd 0x9045584cbd85da) (w 0x208617888209563 0x2cb27cfc2f11f3d 0xba45d34b2d85da 0x2f1633e8bc4974f)))) (q (q (q (w 0x332a7bfc68b1efd 0x143439b4ccb85da 0x3dc628b8f708e6f 0x376a2f2c2ed0bc9) (w 0x4cc7394ddb85da 0xcbe189832e9ce7 0x234a74bc5151d2d 0x143c651501f8cfa)) (q (w 0x328e1768fd28a1f 0x52a4bbc2ed12ed 0x14541d1414b8d06 0x3e8633c8fa08747) (w 0x30a2096c2eb0259 0xbb474a4c298d12 0x23c617588f09d2b 0x3c62461c6831185))) (q (q (w 0x19f478f45118a22 0x37ae28a8dea9e33 0x3d7278fc2ed1e75 0xd6462f4f3b8c3e) (w 0x32ce3438cb298bf 0x74259dc6891675 0x144c3cd41d18536 0x1e6e3428ba68a27)) (q (w 0x2f12598c67b1661 0x1a243ac450d8a1a 0x2e9e1758f7e8eb3 0xcba5e2c2f11ee1) (w 0xbc4362432f8006 0x102e28a840a8d8b 0xea2208c5170821 0xf246ac45158792))))) (q (q (q (q (w 0x3d760268b6a8a2f 0x348408d8daf023d 0x22ac73c88a09b5f 0x2a341ea88d89cf3) (w 0x110418a8c3091b3 0x1f8a618ca09084e 0x23640f787e10ea6 0x1d543d4875713ee)) (q (w 0x31447ef87fb206e 0x37ac0ea47538a32 0x402437f87530b6e 0x3dc4fd86f90ea2) (w 0x14646288fdf01aa 0x846e2868e83ab 0x2237cc11d0236 0x46c65d80211eba))) (q (q (w 0x3cf23a9c0f7023a 0x1be23f0d03f1346 0x8620eac12503aa 0x38e422683090366) (w 0x1be614d829f01ce 0xa844f181bb03aa 0x69c3f081a7060e 0x3a040d6830883ab)) (q (w 0xc1c0ea87e19b6e 0x9468741d5834e 0x36bc0d348d997d2 0x33c80c81d5019e) (w 0x3a3a0d3c1a703aa 0x321c3e841d59faa 0x29543e84c8790aa 0x27dc42a885310ae)))) (q (q (q (w 0x1494469875705da 0x3fac0ea83088eaf 0x6ec183829f0536 0x4e413e41d5834e) (w 0x7564f181d484fb 0x75252acfd51c49 0x19428a41d595fa 0x321a687c7d11096)) (q (w 0x321e3e8885503de 0x3a041848dc51b75 0x130c57b8fe09b5f 0x7546d78a550eae) (w 0x10f23abc1bb034e 0x3e0405983ff0c22 0x201c18786910d6e 0x53469e86c30d8e))) (q (q (w 0xdac1b781c9109e 0x166c2c4806506ca 0x7bc2b6856f0b32 0x212c6878063196a) (w 0x1f4442b8855190e 0x1b543aa82ed109a 0x14a43a889c10eba 0x16dc53788d514de)) (q (w 0x36bc13287570a7e 0x18e0dd81a703aa 0x2942059c21114c9 0x394779800904ee) (w 0x14ec2de9057089a 0x16dc53787ba829b 0x257470884c3029a 0x49418482190366)))))) (q (q (q (q (q (w 0x1fb41768307053e 0x27e428c8c5100c6 0x6ec0d381d51b5e 0x5362ea830880c7) (w 0x7264ee8e6b026d 0x4da031c9f900c6 0x18c1ffccfb0166 0x40ec004406393f2)) (q (w 0xc2c2f98178887b 0x75403182a10bb2 0x3862031c1a70a32 0x2f3c5f141799736) (w 0x34841838309036a 0x38fa0eac9f90c52 0x47c82d8d35053e 0xffc82845f3819e))) (q (q (w 0x27e40ea85f31892 0x756067811b023e 0x47c0248e3f1d19 0xc221ffc0cf0236) (w 0xa142fa8667204e 0x2f3c0048be90046 0x33c08d811f0092 0x415a363c3ff053e)) (q (w 0x754363841f06aa 0x7561ff829f019e 0xffa1aac9f9026d 0xa840ea89dd1b6e) (w 0x14640d3806307fe 0x1c7ae40638376 0x7562b085de834f 0x377430185950ccd)))) (q (q (q (w 0x21c42db889711c2 0x1e144b188fb00ca 0xbb444e88cb0cee 0xa863ed81bb1166) (w 0x15223abc0630fed 0x232c29b858f0382 0x37743c287630ee2 0x38fc81e41c18b2e)) (q (w 0x144e29b85128f77 0x1fec52ac5630381 0x86c1614a658ff2 0x1ef425485ef01aa) (w 0xef42e687850dfe 0x10142cb853716e6 0x224c73d88a5062e 0x8640d68a651156))) (q (q (w 0x374c570830903c2 0xa7c3ab87530df2 0x20043fe81bb060e 0x220c0f78a548587) (w 0x221c44287d71102 0xfda161c2c31112 0x374c72187bd8b6e 0x1d4c16183070df2)) (q (w 0xb0e3ab81bb15c2 0x1be657083f71c85 0x2f0c0dd8a65115d 0x2942442c8010586) (w 0x22be00488878196 0x34e2442c8850ff9 0x1be40418313009a 0x270c4b8811d0b6e))))) (q (q (q (q (w 0x374a52ac1bb1892 0x29542db86f92072 0x2214183829b1892 0xd52161c7570586) (w 0x2ce1618cfb0166 0x46a161c0db1035 0x2784183435581aa 0x2ce4f180b28eaf)) (q (w 0x47a442c0490105 0x12e24f0c0cb1c6a 0x13425c4a55887e 0x2a22532c0f5023a) (w 0x8ec0754be389c2 0x285446886ec990f 0x13d4785852e9a1f 0x14c44738c1c9a73))) (q (q (w 0x38960c582ee9c23 0x2232059cafd0165 0x38d62328cb7063e 0x221608f88850235) (w 0x39ee4fc8e8f0611 0x2bf44fc81c90166 0x3a040d68db68167 0x22f42db8ca29b6f)) (q (w 0x214410582ed142a 0x227c44c813718a2 0x253a746c1e1113a 0x2a342c88edb0702) (w 0x183417685970316 0x1bb42b785630ada 0x232c3c28a150c7e 0x19dc4b18b1f0ee6)))) (q (q (q (w 0x20041de8b308ddb 0x1bb637684790a66 0x22942cb8ac51d85 0x62c69686ed1162) (w 0x2c7c3b988cb0f0a 0x243c4868d928ddb 0x2004486c5971d86 0x1dcc46587b10f0a)) (q (w 0x242a4a7c53f163e 0x258c47d894f0b6e 0x1fec13286ed0cee 0xf2c6ac46ed8fda) (w 0x22944858879129f 0x39943764ac58fc6 0x17846c6819f0416 0xa6c6db8e8d03c2))) (q (q (w 0x2bdc1848307050e 0x23ba376c0630166 0x1d5c3764d8d8796 0x35462146ed95ee) (w 0x3a0451283088eaf 0x82c1504c4393f2 0x226442881371bea 0x9dc4a942a1913a)) (q (w 0x415c1978ef30012 0x1fb2197c53b0b7a 0x36de0598af71886 0x2574272832f062d) (w 0x334c30f81bb026e 0x310c18482a115c2 0x18c05989f915ee 0x1b62197c6ed060e)))))))))) (q (q (q (q (q (q (w 0x12a4436824d080e 0x3546f58b2d1996 0x3ffc31e811d02ca 0x23ec696805f1216) (w 0x1d0c46587a70316 0xbb433b8963163e 0x82c4ae84c309ca 0xcbc2db8137033e)) (q (w 0x18c13282a11b6e 0x2bdc62189f90bc2 0x180c0f08307050e 0x1bb4059830919a6) (w 0x204c06d888c8167 0xa86272853082cb 0x2ce4fc81c90165 0x40720e4c5b90fd1))) (q (q (w 0x2142197c7fd1a1e 0x1ff2203c84d0902 0x1fe447088010c0a 0x2ba418346d98ff6) (w 0x1bb618480b30fd2 0x74653f81d11869 0x213644f84811111 0x22261838ae90611)) (q (w 0x227444f88bd0381 0x70644d8899112e 0x14ba4aec3ff0dd9 0x374c0048ad90dd2) (w 0xcbc07b80f308f2 0x415c067815d0236 0x18c0e086ed050e 0x25743ff829f03c2)))) (q (q (q (w 0x1041288190865f 0x163c32e863d02c6 0x26243d485490b1a 0x1e1c3c487630ee2) (w 0x14dc30285cb0f0a 0x20ac41785630b2e 0x10641688311066 0x13d42738c2d062d)) (q (w 0x64656c85330a5e 0xc5c64380bb1b35 0x122c2478137035a 0xc1c14d829f0322) (w 0x104031832f0382 0x10615786ed03c2 0xc220c8c8b31131 0x22f446f40418082))) (q (q (w 0x226444e889f0c0a 0x2a7c29741c19136 0x3dc7228428865f 0x46c6908bcf150a) (w 0x33c0ae81c1023e 0x29fa0e0c2870dda 0x1ba611e853b1cd2 0x1d8e45081ef0fb9)) (q (w 0x3802020c6e90081 0xa0c725815700f2 0x33c5e5815d0476 0x39c7f681c08dd3) (w 0x47c08d90490102 0x33c37483ff1a42 0x7420e0c0410dda 0x14ec0e08e6d047a))))) (q (q (q (q (w 0x5b471740418082 0x33c14041c19bfe 0x10ec305895083a3 0xb6c1c5865d0706) (w 0x1060208e648f0f 0x37743c4c1e10615 0x232c3c288010b2e 0x1063fd87f90082)) (q (w 0xef42998597113d 0x40946ee85cf08f2 0x1fe446587850ac6 0x264c3f4815d00c6) (w 0x78414d82870dda 0x1ffc3fd83090082 0x18e10d87aa8083 0x36320a7c133029d))) (q (q (w 0xa7c7c7483183de 0x3440648ec69067 0x16e480c8e571cd2 0x106c25b48df847a) (w 0x361c6538c1692bb 0x47c82480f720a2 0x16dc0678d210236 0x405a4c9c6ed0082)) (q (w 0x3fdc8248d7d015e 0x10462480cf0236 0x2fa24c9c9930dda 0x2ba602480051b12) (w 0x11dc2ad8eb70bfd 0x107c6be8c99047e 0x47c0248ae90012 0x237c18380cf0236)))) (q (q (q (w 0x16e402086ed1326 0x1b5447d455b8082 0x161482a828495d3 0x2fa460b815b0676) (w 0x46c072811f0012 0x2bde06783ff1c72 0xc5a5e5cca310a1 0x2bdc3764c119822)) (q (w 0x16e42ad89930082 0x31247fb40418082 0x264e23c8bde8ab7 0x1bb2020c9e30081) (w 0x134472845f38be6 0x2bde4ba8b608ddb 0x36bc5efce7b0081 0x4dc14d9022982f))) (q (q (w 0x39ac6218e6b1cea 0x4da14dc041182e 0x30040ed819316a2 0x2f7c11e8e810a76) (w 0xa6e020829b0b6a 0x17ca5a8c18b1659 0x2ed45a1429b8536 0x2ed682b86c68be7)) (q (w 0x2f7e3f483ff0165 0xa6c5ef829f1769 0xa6e02087e90166 0x22ac44184811131) (w 0x101e2038856853f 0x27ca5dac4cb1125 0x37aa5efc3190272 0x222414d4c1781b6)))))) (q (q (q (q (q (w 0x1f84747429b93c6 0x1f864fc8309060e 0x2cc4fc8feb0ab5 0x1f8414d88330fd2) (w 0x405c6be455b8082 0x33c363841f0fc3 0x156c14d87e90166 0x16c414d85b90082)) (q (w 0x8fc60640b38536 0x267214dc41f1932 0xf1c6ac455b8192 0x31443a9900c8d8f) (w 0x1d4e0598da90a32 0x32ea419c0b31b51 0x3d4c3f7488981de 0x1b624cec7fb1002))) (q (q (w 0x3144059875311f2 0x268c08e46d98a32 0x23123a9c88914ae 0x20043fc87fd0c0a) (w 0x314446587a70ff6 0x1d4c36c48898a32 0x1fb417688888db3 0x76c58746d98db2)) (q (w 0x2b6c7368a7f186a 0x29fa0edc23d159a 0x222611e853b1de2 0x27e611e8ac91501) (w 0x404400480f31111 0x1b64444c1db13f2 0x2b6e1bc85bc9593 0x2b243f4899d0fd9)))) (q (q (q (w 0x16ec3f8499d8166 0x2b247328c95181b 0x1fec28c8c51133a 0x1b403d9000933b) (w 0x11941de8f5a9593 0x14405e90050a46 0x390408e811f1b06 0x23d43a8873b1592)) (q (w 0x2b2628c8c511196 0x130c5378b5d08c5 0x12f405e807b07f2 0x2b6c5c1811d0982) (w 0x314456480f52076 0x35f256dc7f30a32 0x244dfce3f137e 0x22243f682ed15b6))) (q (q (w 0x348c5644adb8db2 0x1d40924ac980f2 0x3145aece39023e 0xbb456d8ac90012) (w 0x267444487f30fda 0x32456546d98db2 0x33c63048898476 0x2b2636c89bf133b)) (q (w 0x2a1256dc44b0bf9 0x46c0408a57015e 0x1b6456480cf023e 0x2e4467688be8103) (w 0x1b664698ecf1d96 0x311a2d0c2510b41 0x4102564c2850162 0x3dbc40987dd137e))))) (q (q (q (q (w 0x7b429081270252 0x1cdc7748fc0986b 0x33c062885d0012 0x132c39b4c61817a) (w 0x321e05987ee8e6f 0x20ca651c0f30d7d 0x4823a9ce650ea6 0x343e4d1883380da)) (q (w 0x361e16481951f2d 0x1fe42b18cb50f91 0x377c2ca866c9b13 0x234c3c286030986) (w 0x1fe4336c8cb11c2 0x321c04087530fd2 0x14640678c509b1b 0x36bc079811a9b5f))) (q (q (w 0x363462888890012 0x3b743f34d8d8a32 0x1fec6438d8d024e 0x1f4c6308b449b1b) (w 0x1fa44318563196a 0x216c26186ba98c3 0x318442f81c511a6 0x1fa432a88630ac6)) (q (w 0x3daa0e2c0cf0fe6 0x3624774866d13de 0x2cc0678c51038a 0x1d4c3f480810a32) (w 0x130c5a741c59b1a 0x19b626084bd07f2 0x26a43e9856311d5 0x232c4804b4f90c6)))) (q (q (q (w 0x29bc45a87e9169e 0x2cc090806d00f6 0x178450d4b4f800e 0xa541498e1c98c3) (w 0x24044788ddf079a 0x232c7b586fd0f0a 0x7145a7490183da 0x2b7c3e441c58ea6)) (q (w 0x7145a7c7ef0252 0x181c47041c58166 0xf444808485168a 0x1fa432a81ed1ede) (w 0x1d4c64380810ff2 0x321e65d80089203 0x11c43f941c5838a 0x1f9a65ac4790902))) (q (q (w 0x36be0938d8981ca 0x71405987ef1202 0x30d661a87e89b6f 0x28bc0e687930575) (w 0xbdc1e386d50d4a 0x40947b786b9050e 0x1e4e02f812903da 0x1e4c00480e31025)) (w 0x292409380d5023e 0x24043f48c351b6e 0x1d4c6c681c50fde 0xe2c7fb0166)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2877773149089082458118),(9,10847144907794660253719),(11,59485062437019035034756677438475403335),(12,7674746351356946292876),(14,13423141001),(22,891813343278465159),(32,9298276011972355948638),(45,99516339609744),(49,11585361491348481859613),(53,136905573081177),(57,6494042137350181625991),(64,41875712499087294454457318150903701598),(79,6368958884011645846577117779017768),(89,1116998822741934174),(91,120406858768467),(111,1824007880823758854),(117,842270998262947987),(118,6899906541816393212043),(130,386576056749472643801173466243810168381466),(131,66196621656182437750923407),(133,120956816359563),(134,15101198425),(139,15975704609031612399663),(146,85771571437601),(150,21269960379812885529550588767753338927),(151,222104838832168),(165,63145469517485573163278127267844948048),(166,16175177921),(167,8929061902373466005673),(168,788223404620783751),(174,14429921343),(178,8486484144393913065499),(184,1080959577744744497),(188,316941969976580763639286816797),(200,8855446057364291846193),(203,842269347921715334),(211,73148092724462484783751307),(224,599232499111769452597506089134),(226,41210936217145001308512552325196030046),(228,1892398),(232,118209849516210),(233,12550848575),(234,1085497266528452713),(237,9298276039460415529135),(249,792320313167227027617246085137),(253,33851841631294956146851856),(257,136902151102633),(258,98967926202513),(279,36272091640008663909163026),(280,34456525915544702910005266),(297,309514329630138468605683433504),(300,126034796609696959604080660),(316,574474002033400409435051335854),(318,828762948696719399),(331,2361439976303886696488),(333,9150679558429120848019),(335,9150666047630171045977),(336,139103322202320),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,1414162721943142426),(353,9297861642867312123931),(370,37478951172067865624117276),(371,4612109392530448465962),(374,516155),(375,1072111691360620170398830813226),(391,216059672625224),(401,100949106390483070995275783),(405,6775131975356348764950071230414920),(406,1013428127551529110),(407,123709823836364),(415,977398780709625990),(426,1228827),(427,1094502817254269129),(430,6494010598407284031622),(433,15637487750),(435,27506161805062804009533446),(449,199018182058061),(453,114852675792881974466011165),(456,14832722075),(465,963221926042033300959301853199),(472,1013428677844287695),(474,37783396483989687744757812),(493,116562259992721),(499,123709286916241),(511,14429913271),(515,9150593984536695742522),(517,856689267197407851383156326406),(519,34457669766817254566592530),(520,56831271426894235342291427456484769871),(523,972895731307430035),(526,69521315270132641979064454),(539,7627107077052457967525339045756980),(540,37783101187441528345460753),(542,120406322323590),(550,810734254925430924),(553,309521584070567438007828676663),(556,11142112676136213594126),(558,1835103),(569,74055672591451736891768982),(574,1824024375511933004),(577,1013428677374484683),(580,4427619445341766123592),(588,9187577550176570228920),(607,990912328102002771),(623,37480131907821365445066780),(629,986399382491603098),(631,132504104665233),(642,1135030266232520860),(643,106389641527148872540094481),(646,4612208489316584243260),(647,58491143595836943550005854831098126368),(648,12987052816778924777545),(649,34760417753075723381653526),(650,100948885029553636389298190),(651,100949106403997718168084494),(685,986407080079843475),(697,36271648864101102147436584),(705,74962293209714411527602344),(706,131957033476281),(707,108203325476541837037101126),(719,13577366650333038387277),(720,309519165997517732022860587048),(724,1085495067303846033),(725,626472622208433570111582273709),(727,138554371711148),(747,9187564034979104710865),(748,139104932995265),(749,15906513073),(754,63145348290971402350547985950191345693),(761,8486331036855090684078),(779,921139219441970303187357696050),(788,1139547061408858292),(790,9298280542513306992820),(799,38690090862203211029659704),(804,1630362445313171503),(808,1121530463204868153),(813,1842038771873669164),(822,36391713812676230963383885471431262230),(827,233105055793214),(838,213856219643910),(839,100615448510598),(840,216055242899462),(841,213308745809960),(842,213310893555784),(843,222652312666118),(844,1012735900909727103666564030482),(845,224853617901608),(846,1581151),(847,3449143),(848,3023169),(849,38689205319407381120532512),(850,3547451),(851,783705505234690097),(852,1878064824006098994),(853,3186967),(854,3186971),(855,3514653),(858,218256548134952),(859,216057524879400),(860,237503102304318),(861,990912328437547147),(862,3187043),(863,11745312907),(864,162181455118376),(866,2089320948200596116642836349575182),(867,100949475365906288218857486),(868,38689906390261073732845630),(869,14631485535),(872,38689094494803009225408526),(874,3547439),(875,9335174029561080512725),(876,1427417850008216563584075850067695724994560032),(877,1139547611231617208),(878,1121524415823773900),(879,136901546647641),(880,3187015),(881,3383607),(882,297140370178339762276472905775),(883,1810527),(884,968376736504209471),(885,3547447),(886,114852565094406981922807837),(887,3350841),(888,126447528566823),(889,963886330949066886),(891,138553499058305),(892,74962256266689967145156752),(893,136355885244595),(895,3383643),(899,3547457),(900,38689094494807957900247062),(901,3099395317538511470598),(902,218258695880776),(903,222656742391880),(904,220457719136328),(905,11806479192865622130736),(906,224306009833544),(907,911181903773496907051444265040),(910,181972664418344),(912,3023183),(913,12802463769505168965646),(915,3481935),(916,3514703),(919,3187027),(921,1139543211977154769),(922,3383639),(923,2596433184796258281169245700333590),(924,34760602274561305340469327),(925,3514711),(927,13577312604388663763017),(928,2596457948432857965714303527542844),(929,3416411),(932,3514715),(934,134156727894099),(935,4612122917624927993888),(937,9150409292967616167999),(939,221199),(940,279807093454708262015361998880),(941,1121531013698519208),(943,12322888962033217830991),(945,8855473062466562695215),(946,3449191),(947,13245041498890371907606),(948,257522661627190393526674931791),(949,33853797224871843798024232),(950,9335174030111037399213),(952,3383659),(953,3416427),(955,3481963),(960,200666509836360),(963,4237634337858303434304845512151844530707300381),(964,12953518129),(965,16980344949),(966,11585073225236054728730),(967,1099011914909311159),(970,2353044269853599608671035514503206),(971,35063092006406587828027439),(973,4464535439940503601184),(978,1121530463808848081),(980,3449209),(981,11585118278274758623261),(982,837771247530205330),(983,2535600817008984084450777093382206),(985,316950432973840416403817455645),(986,824256598411174023),(988,14020088512500852293692),(989,127005942538378),(990,8855477601807164309648),(991,209465555796030),(992,230906032537662),(993,792320313167227029267520159773),(994,316947410474810426097557692478),(995,36573880323514957748928556),(1008,8523364151434700570771),(1038,105565331505215),(1039,102266258841655),(1040,38689426680315922522431502),(1044,9150593984535890436142),(1048,37783101182934629377777678),(1049,84672462856331),(1053,1967626492090138453476072975892512),(1062,9298167937122211668057),(1090,927837190817448070),(1091,13893034119),(1092,69521167570066619963170950),(1111,113811735593098),(1113,8264925050529462878257),(1114,864786795631353905),(1115,12322934001327489499206),(1116,14832836817),(1117,963870385950048399),(1118,9150621011627119288416),(1119,38689094508322055652769824),(1120,3383599),(1121,12987052816778052313120),(1122,13872496542763753201752),(1123,15101296841),(1124,1532058),(1125,227057741840446),(1126,12282159242),(1127,4722789854223926706202),(1128,37783396492988639521259576),(1129,38689205319407381657403424),(1130,38689205319405182097276960),(1131,3383611),(1132,73148055835457595490033799),(1133,3481959),(1134,38689869442727530151264294),(1135,623996742166805835105208590519),(1136,36574286196931022201487422),(1137,100617260548153),(1138,111610229284998),(1139,119311240405195),(1140,916185046192899940987576410215),(1141,316946806048807612779791245329),(1142,91277699689437103546294314),(1143,37783101187438229072502798),(1144,11806425149669892284448),(1145,8855419025868775497821),(1146,235304079048766),(1147,8855139778499468304443),(1148,105565599940671),(1149,1360119526280519694),(1150,139104933011692),(1151,911162559004888571988586995760),(1153,1094477525801844870),(1154,118209782169742),(1155,11437526296992653131814),(1156,102816284000428),(1157,9150512881256066572303),(1158,517290349550174368700421426912865582178348),(1159,13577348635934796931113),(1160,118211527385238),(1161,1040450275608158358),(1162,837771247731761298),(1163,139104596893867),(1164,2629947),(1165,220455571390504),(1166,123709823869082),(1167,1139547611231568050),(1168,842269349062525062),(1169,842273747377537158),(1170,309517654397566396361548759069),(1171,132506252411087),(1172,13892968602),(1173,1116994424628740273),(1174,96718788228420168709439520),(1175,3514721),(1176,2892097),(1177,1823996883291488266),(1178,38689094494809606697902094),(1179,132506252411081),(1180,15033442369),(1181,1906744597028558015456429025345550),(1182,133605831155925),(1183,2842939),(1184,3416379),(1185,1008911882130563130),(1186,316941063208429071974319644701),(1187,1008926176184377434),(1188,316950432973840415854866948125),(1189,86322065850502),(1190,10537361542),(1191,100949475365900790123339790),(1192,3099395317540793450536),(1193,13892763787),(1194,1139534415615688911),(1195,139103322177743),(1196,1013431426891784399),(1197,139103322218696),(1198,1094495670428688586),(1199,1094495120471548102),(1200,119861130412127),(1201,3481903),(1202,113809252540550),(1203,1094495120471548054),(1204,139104060383445),(1205,11437814525719537303574),(1206,105558351282222),(1207,123709286916303),(1208,120406926311558),(1209,14698111110),(1210,133605831188693),(1211,777500098112323837167787278395),(1212,9335065931624279081170),(1213,3449175),(1214,8486511180284925698087),(1215,2810191),(1216,12953444525),(1217,139103053766856),(1218,9150593984536427307062),(1219,2892119),(1220,3416445),(1221,9150593972441799458873),(1222,4427475312559356477480),(1223,13892821131),(1224,13893066891),(1225,118207567044691),(1226,869297544769192109),(1227,842270997189091467),(1228,139104597319899),(1229,120409073827982),(1230,118209782104198),(1231,78624410157102),(1232,102814740201606),(1233,12550627462),(1234,96217603424395),(1235,102816082477195),(1236,864771402401169472),(1237,113811198787734),(1238,7969961798984629567622),(1239,102816619585650),(1240,136905573990569),(1241,986402131471908998),(1242,15435980899),(1243,1139547611231699122),(1244,94018647244934),(1245,842273747645841542),(1246,14698602643),(1247,1035928531287302278),(1248,3383631),(1249,14698340499),(1250,299610809242050439560963653672),(1251,1139543211977187537),(1252,136352327803005),(1253,9335174030110500782264),(1254,9298172437973059895374),(1255,1139547611231748312),(1256,136352327802993),(1257,138555109933185),(1258,136355549806721),(1259,136354475802753),(1260,12953485487),(1261,37783101250499619911499793),(1262,16174817453),(1263,132504104632488),(1264,12349530247),(1265,16174817463),(1266,16913399937),(1267,990912328639307915),(1268,8929260079443331440723),(1269,1134992872366907451),(1270,37782400143611082966302749),(1271,8486340029205837258813),(1272,8929206021953145167936),(1273,13208413754460270542886),(1274,1099011914909573335),(1275,3481969),(1276,73450729886136376067539078),(1277,1135030266030686301),(1278,118211594494102),(1279,136351858475181),(1280,96718788228417968880746513),(1281,1089973926376145066),(1282,3449203),(1283,3039553),(1284,986403780940742794),(1285,842273745968119942),(1286,113809252540554),(1287,1035943925054292115),(1288,8486484158686758821927),(1289,13892731023),(1290,38690090808160015501213752),(1291,136352395346100),(1292,14429642890),(1293,599232499111764944048062873734),(1294,120410952917143),(1295,102816753819802),(1296,118210050613399),(1297,14429937839),(1298,98967926169768),(1299,101716906614956),(1300,869296994879168658),(1301,1918659564040838266886),(1302,1918673076490464280582),(1304,842258352066740240),(1305,1859630),(1306,3416435),(1307,13651153631026661179442),(1308,13355929148158552530991),(1309,2580783),(1310,136352327213111),(1311,2596309380213084992755351517659162),(1312,1116994973847191595),(1313,12482633771),(1314,120960977617083),(1315,31131758528153741401669642),(1317,13208332681418425950255),(1318,3121467),(1319,8154384215269987958920),(1320,13892763783),(1321,1974318),(1322,8117553800061904306330),(1323,11745247375),(1324,11476877451),(1325,1139531116342493384),(1326,109411541598346),(1327,14161232019),(1328,1117027414004408500),(1329,1103514963975757970),(1330,120960977617035),(1331,16980344941),(1332,4280162598437968822346),(1333,4722789854223926706223),(1334,93698170950976262201860146),(1335,1080977169931051089),(1336,186372858675272),(1337,9298086821201158496334),(1338,123709756735695),(1339,1085491220020134095),(1340,12765709902292852490266),(1341,1080943079768596527),(1342,1711436585461579836),(1343,9298276039463032750258),(1344,1094477526070509718),(1345,8302003222551797006486),(1346,8486470663288824971407),(1347,8486470663288824971398),(1348,132506252378321),(1349,1094495120404332698),(1350,1657393389933035568),(1351,9335151502766045298844),(1352,1013431426891849928),(1353,7084252354570109820987),(1354,118211594215559),(1355,995413729243398294),(1356,1612351895430021158),(1357,134704738697416),(1358,134704738697353),(1359,123709622509772),(1360,968389382498336903),(1361,69955552220664109067963232467118645286),(1362,136904298930380),(1363,38689869442727530419699754),(1364,136352328261805),(1365,864793387331870763),(1366,837769589873303595),(1367,255041944849036826302558306322),(1368,134156727574675),(1369,123709890977992),(1370,1035933475129811008),(1371,864792845495992497),(1372,136904768684149),(1373,136903694032953),(1374,864792845495984296),(1375,9187577558973267247304),(1376,1121515066820534441),(1377,233653469265962),(1378,6774938895399978805198602399047727),(1379,118209782145162),(1380,8929174493463661822102),(1381,8486326530506415587462),(1382,1859759),(1383,14631419999),(1384,1080970025589129360),(1385,1630371792168960074),(1386,17833685210871661313736710),(1387,120410617782426),(1388,15101264077),(1389,1094496219781808306),(1390,123709555384531),(1391,10335953035),(1392,136354543091917),(1393,9335151511562608091308),(1394,1094498968359362743),(1395,14630510679),(1396,1950091077466054670),(1397,1204366),(1398,1013426478418329745),(1399,14362984543),(1400,123709823754385),(1401,123709823811787),(1402,38689094629935189986885658),(1403,9298276039463033086162),(1404,4722780864068645937214),(1405,4612122917624525439038),(1406,16711688375),(1407,1974499),(1408,1121520016703504534),(1409,1139547611231781084),(1410,990912328639299788),(1411,14161502355),(1412,14698373298),(1413,916185041101049062167285293083),(1414,27506272503542194532073478),(1415,134702725243050),(1416,113809789468811),(1417,86322065784966),(1418,123709555384477),(1419,287236849347507371761057022026),(1420,14698127502),(1421,316941969755165787161733890065),(1422,136902151184556),(1423,228707009282110),(1424,569517707998579937309006938246),(1425,316950432568012044583183843357),(1426,176480206962750),(1427,38690238436163497690366014),(1428,824257699399393415),(1429,15200693646216236204092),(1430,4722789853673566847002),(1431,118761685926023),(1432,4612194976867696492592),(1433,12953452601),(1434,128106058088617),(1435,8486475169637500305608),(1436,8486470663288825380953),(1437,111225344855148633803726895),(1438,75264635363109005894017224),(1439,1121520017039089872),(1440,623996742240588306150480822446),(1441,8486331036855090659496),(1442,174245177351909006016041866308099236151328),(1443,130307229155533),(1444,75264487744112722557165768),(1445,1121498024323219628),(1446,13208413754460270772294),(1447,864775800179400737),(1448,4722789853673566887962),(1449,1121530463808970968),(1450,1139547609688015048),(1451,12765845008632473411658),(1452,9187577558973266985127),(1453,940909693458982192140555878460),(1454,6752296543385723609121),(1455,109416789780675347083845706),(1456,9298276039463033012434),(1457,297140974715045566830726447156),(1458,891425031574052344718489616454),(1459,75264118786712700272099528),(1460,27506272503543844001349638),(1461,599229175598864247485581377675),(1462,69521536631065378811396296),(1463,1085473625149415592),(1464,132503232192657),(1465,15101239504),(1466,12550815901),(1467,1139544861982859464),(1468,13355929138811495735323),(1469,100949475365906288218857546),(1470,98416425255046),(1471,1040450275608510671),(1472,626471111014243031384363171990),(1473,1228939),(1474,69520060747405050101547142),(1475,827009236169686802115452338255),(1476,1121530462130938039),(1477,132504104632497),(1478,990912328303329419),(1479,133605831123122),(1480,1842040971433844776),(1481,102814740267142),(1482,9187573055923462799573),(1483,26297235985448724523532298),(1484,1022417731935420554),(1485,190773858123838),(1486,119861331779735),(1487,9003105606939157643476),(1488,133597307232307),(1489,123708816728209),(1490,95669055742095),(1491,279803768724178326555694850080),(1492,40378910957826702094111176657683841050),(1493,981886983818403975),(1494,25390246441298028774383656),(1495,133603012305043),(1496,100615380738099),(1497,1040449724778430602),(1498,9150566911255912357917),(1499,120960977158227),(1500,120960976576539),(1501,133603213631642),(1502,990912328639324365),(1503,9187573047126564462797),(1504,1040449725516931207),(1505,1581105),(1506,38689869442723682464489519),(1507,103371275130816213738512454),(1508,1581113),(1509,4543769838734523589023009973076015),(1510,113811735634063),(1511,9799082127),(1512,1666466560019808338),(1513,198463056855046),(1514,10067517575),(1515,124526480408516941180502096),(1516,4612194982366194303038),(1517,13577366650333038387279),(1518,9335174027361318961352),(1519,13208765064919227703399),(1520,2596428235151315392007591835336736),(1521,1085491220087267537),(1522,12549775387),(1523,3039579),(1524,118211594018951),(1525,129662016957052695708631120),(1526,4169401060405654708286),(1527,139103053611165),(1528,136354476007629),(1529,37480832969660159670714408),(1530,14020088512500852465756),(1531,118761684885575),(1532,8929206035155875692742),(1533,16174817425),(1534,103375480398456633684475911),(1535,1139544311555875029),(1536,1139544311555596466),(1537,12322848430735546228806),(1538,6937420966373282454330931436748870),(1539,116008611299462),(1540,916177787583101432530488442964),(1541,9150593985088197378198),(1542,1433678),(1543,198465338834984),(1544,8523368657785053659340),(1545,1040432131183132807),(1546,134702188298408),(1547,12765561280205808951325),(1548,11437787504121840328726),(1549,124524082079557739037982752),(1550,8929215044004330766538),(1551,101167351947411),(1552,132506252443860),(1553,4612109392530448449568),(1554,103367400792108542938767439),(1555,1089988771796639931),(1556,63144820480378256494233441151901745212),(1557,132506252443863),(1558,1089990971021205705),(1559,8929264583050610270409),(1560,73148092724472930144239754),(1561,73148129640483477639512268),(1563,626464155521392693811075334200),(1564,136904768422005),(1565,127008090284167),(1566,118761685827719),(1567,972895730502123655),(1568,297137346941367964621597106216),(1569,1094480824873967784),(1570,1139544862318362829),(1571,8929061901822569136274),(1572,1089998115900416135),(1573,1080969473349263407),(1574,136903762043084),(1575,1040450275608289415),(1576,136354475982937),(1577,9298280542513911234761),(1578,792320315380849830561017430048),(1579,11806479192865622065184),(1580,1139547610493149365),(1581,616564265785070719723181252782),(1582,139104932823221),(1583,1135044011537080521),(1584,569508639874179046496250413171),(1585,1121523865061089449),(1586,1121523315305275561),(1587,1139547611231748280),(1588,623997044361407791259610415304),(1589,842273747646120104),(1590,1094498968963268755),(1591,8892393620597372199057),(1592,9335174031209609765079),(1593,36573585135079581041541152),(1594,120408805351558),(1595,986403230916870298),(1596,1121529911972421813),(1597,73450729886136926427529384),(1598,195166803951656),(1599,13892796561),(1600,9187564044322335940742),(1601,921139219441970303187357958226),(1602,1121523865060548665),(1603,100615649837190),(1604,6937391252185562137352696987500616),(1605,8265136760399987286172),(1606,1842034374364004401),(1607,13208413748962376736809),(1608,599232500034174211926862971030),(1609,121510599155912),(1610,316946805790553200696800821280),(1611,63140926257734053179022696360545189960),(1612,1094493471136735379),(1613,1121529913046393045),(1614,1094493471136465043),(1615,13624262795),(1616,205064556347464),(1617,12550791307),(1618,1630356946144419851),(1619,1089990971155439762),(1620,1040450275608486035),(1621,139104395952333),(1622,17833574498881471909085190),(1623,9335169527061635563692),(1624,21270102383924464616588045829473239072),(1625,34155991763780352463994912),(1626,945838393240854617),(1627,12618090910408166268950),(1628,12618090910408166268998),(1629,12282183827),(1630,232760536037143348928926007322),(1631,12322934001327489499150),(1632,1139547609419415733),(1633,9335174031760506552529),(1634,139104932864208),(1635,139104530170037),(1636,139104530301109),(1637,4722789854223926640666),(1638,8117553800061904339148),(1639,1121520016837714127),(1640,1121523865061171369),(1641,139104597442737),(1642,106114953126033),(1643,13892763793),(1644,37783396502006285545832488),(1645,104575551798932480008347677),(1646,62478746394127924395127306217507848288),(1647,972895730300936330),(1648,972895730904776839),(1649,15053052128636160344140),(1650,96718677800160054565314592),(1651,1747432393037717551),(1652,123709890822301),(1653,13429788193594314203180),(1654,1819489987075645487),(1655,120410617757883),(1656,139104060448981),(1657,981904030141407378),(1658,34457448261756137867935784),(1659,133603213615274),(1660,123709823770769),(1661,12953428113),(1662,133603213394067),(1663,8892393607401084952716),(1664,139102986313901),(1665,1121529913046163637),(1666,118761685434503),(1667,12550750355),(1668,15975159617400802197518),(1669,109417084843005535440339018),(1670,6899906535768877908119),(1671,842255603422290054),(1672,8966135548799832473746),(1673,14020102025498824507437),(1674,1094498968963571890),(1675,1094498968963571893),(1676,73450582456316567458594962),(1677,96718788228419618215272465),(1678,968391031765778567),(1679,1008908577555210283),(1680,14429937811),(1681,14698004619),(1682,1139531112785330316),(1683,1040449725651321031),(1684,8855274904080005603375),(1685,111829918476942290041921591),(1686,38689094494803559316799526),(1687,11437499272096421175334),(1688,132504104665261),(1689,128107534688406),(1690,599232499111764944048062873743),(1691,96718677547955175890878481),(1692,123709353599116),(1693,120410684416142),(1694,139102919409821),(1695,117659959222411),(1696,101167352037514),(1697,1089992620221554834),(1698,12214329391),(1699,11585118260682304167978),(1700,1013431426690441373),(1701,1013429227130282184),(1702,139102986543277),(1703,1121520017039106255),(1704,136903963304031),(1705,1035947225669755014),(1706,1666395641519857714),(1707,9335174031210079281335),(1708,12322888959833724805134),(1709,111225898279992691517685777),(1710,8264843975289668640829),(1711,12550643862),(1712,138544975421531),(1713,138553095626845),(1714,13577366650333306880080),(1715,12987016787981905813536),(1716,14698373290),(1717,26599578134329822517215302),(1718,120409074057386),(1719,11745280135),(1720,12550750347),(1721,133055739748507),(1722,9298276039463032791218),(1723,8486466149785069477952),(1724,995415378779332754),(1725,139104596877450),(1726,12282282131),(1727,102816753819818),(1728,833262149740863630),(1729,1135026963334570077),(1730,1008891537675518010),(1731,842273746907775115),(1732,10403012636),(1733,75264598406562216347639958),(1735,8265123232005697019962),(1736,106691282672723124969152526),(1737,4206317070397085155368),(1738,1504252308690165830),(1739,827006212637382408263510179854),(1740,14429692051),(1741,123708816728212),(1742,73450730012249808406995078),(1743,118210050777151),(1744,101716906614955),(1745,118209245298823),(1746,968374537145409671),(1747,12885418031),(1748,12886327359),(1749,9298172442927037055132),(1750,1067476821309317323),(1751,698134364810649633),(1752,118210855911559),(1753,8929066406522781909138),(1754,806229005225246854),(1756,139104597442732),(1757,97318457401482),(1758,9298248997517256466510),(1759,5111736710019457214804648511569964),(1760,13577312602188029632529),(1761,1035927977571672118),(1762,1532043),(1763,9298276039463033053394),(1764,53199082445646305766228104),(1765,139104328622261),(1766,106115422920874),(1767,14698528915),(1768,1135028616763613340),(1769,1135030815786868892),(1770,136902151110825),(1771,15100256345),(1772,139104060317896),(1773,38689094508320405579890717),(1774,13577348635934797389872),(1776,1085466478122467473),(1777,131957301805227),(1778,9187564045973885362352),(1779,139104932954293),(1780,1085491220020134100),(1781,1558296054712623130),(1782,132505379938449),(1783,4908912642396202648349303235002568),(1784,106114953109672),(1785,134704335896755),(1787,972895727415115923),(1788,1080981022584717456),(1789,8597218685024632193230),(1790,133606099534002),(1792,968376736503939206),(1793,1121514518809747640),(1794,9298167934925336166493),(1795,8855364996965891448886),(1796,123709756252314),(1797,1013430877001801935),(1798,123709488234700),(1799,68009899714159784504950952),(1800,73148314112430563477078228),(1801,12214345791),(1802,100949106403997718168330257),(1803,1116998822675218605),(1804,12765583798204147130397),(1805,73146875099735434166681735),(1807,1612351895497400358),(1808,9298086833846011830353),(1809,7600761199081552486428),(1810,130873009199294454394388527),(1811,316950432973840415855202492445),(1812,13208337187767973437478),(1813,132504037572671),(1814,74055635513298410416554126),(1815,599232499111769452597506064552),(1816,9298194954321929101383),(1817,69521204589668203077222534),(1818,6937153602757642903437406078885910),(1819,136901614297260),(1820,12282208403),(1821,75264635363083714307678358),(1822,133602945056915),(1823,12349530259),(1824,10537255051),(1825,1117016417009008840),(1827,936828446616674440),(1828,114358941212808),(1829,828762948495360138),(1830,8265069165717538734161),(1831,11745280145),(1833,100615649910926),(1834,14698274955),(1836,136351186878542),(1837,846818694760842776950768074774),(1838,12765570287405265182746),(1839,1630356947285434410),(1840,1139543762806513837),(1841,56524108186546687029100686),(1842,1523775),(1843,12550594707),(1845,132504104657065),(1847,139104395952301),(1848,1859751),(1849,76171477315259724081848489),(1850,1139547061408899245),(1851,1013431426757615773),(1852,916151800548492188689950965810),(1854,1094495120471548039),(1855,1040432131317530791),(1856,133603213631658),(1857,1094477526137757831),(1858,6899911046515666509959),(1859,34155253799430815851380785),(1860,13577366650331360264209),(1861,136903225057464),(1864,968375087236792467),(1865,37783396492988639789695036),(1866,11437499272096421175318),(1867,38688983890914605919617038),(1868,1491007),(1869,8486430115490425069607),(1870,11409768506),(1871,136904298914000),(1872,35063092006406587828068399),(1873,75264635255001721230229672),(1874,36271907132035531643879464),(1875,1008926177123631179),(1876,136905372475561),(1877,9150620988537844391975),(1878,1094495120403939478),(1879,1094495120404390089),(1880,1094502817254269082),(1881,1909594969065898043),(1882,1139544311555645621),(1884,10335936647),(1885,792320314938127972792055226400),(1886,93694038682141518159069203),(1887,7140032168159245697032361563897888),(1888,136355549028417),(1889,13356005721448120803375),(1890,12953444497),(1892,1099011913835569335),(1894,1679904787778666545),(1895,1837537373954220104),(1896,297140974715081595626671513649),(1897,6863017558368784269427),(1898,37783396502000237560561704),(1899,15053088161831360036940),(1900,36271648864101102483046444),(1902,1532061),(1903,50180425800181033961131493015947657256),(1904,108203325476538538166509615),(1905,11745312913),(1906,233653469462570),(1907,106390084321065885076029457),(1908,10537279627),(1909,5030592243525468268268450694545440),(1910,4612194979067659247658),(1911,123709555335313),(1913,8966135553199758000274),(1914,14698340497),(1915,11437733509854981972018),(1916,63145347830456799898220095703066435610),(1917,963870386218524806),(1918,37782510950181812616658984),(1919,123709555376273),(1920,7896026214897271586959),(1921,227057741840443),(1922,9335174030111306162393),(1923,96718788228417418722279441),(1924,136905372737756),(1926,139104933011676),(1927,65894353213230434428870807),(1928,316941969976580762539573641245),(1929,891425031574052344718489354278),(1930,136189122091238943172161781766),(1931,1121520017106231513),(1932,14020088509750865256508),(1933,16711688373),(1934,136902151078056),(1935,1414163272303001647),(1936,1121528813467566281),(1937,136904298856652),(1938,136904298856605),(1939,13355951670003637805101),(1940,91276187042908412123127846),(1941,950361788171845811),(1942,139104530170069),(1943,626465670110194018049816928398),(1944,132506252443793),(1945,195612359892300956744911486991),(1946,139103322177736),(1947,1089998668676251814),(1948,309514329703889416103032922159),(1949,139104530211029),(1951,139104060121269),(1952,1666395090958565426),(1953,1139547611231355037),(1954,626472924366146514227314466984),(1955,1139544311555612853),(1956,13429788193594314154028),(1957,936862535235256395),(1958,1010270902270517682980094640178),(1959,299616854461565931802300153900),(1960,7261399777570449922909246547361830),(1961,37783101250491923128770592),(1962,1139534415615631505),(1963,9298276025712023183453),(1964,8486150848334338334799),(1967,7600761188634916823101),(1968,108202661326189092844003375),(1969,1080987064529297504),(1970,8043708210992957235217),(1971,136351656190009),(1972,8043428987816060264527),(1973,34155622684767196247613472),(1974,76473745663672971553325268),(1975,316949224232528776009104212016),(1977,9150404794861318774800),(1978,53174150319632040882461218977415028768),(1979,7600923328665922953231),(1980,6937183316949163745137512682283054),(1981,12765709902292852531226),(1982,9298140877039728304144),(1984,1837521980522823709),(1985,15089729419808250069021),(1986,1008923977161121878),(1987,15089999668772650590265),(1988,136904768684089),(1989,6604510890821396422682),(1990,8043708243427744768027),(1992,435611611727694491975387501541289779003406),(1993,13356510112510483324975),(1994,316941969976580760890507526170),(1996,37782510950181813489213480),(1997,1139547609419653304),(1998,1035941177416278155),(1999,36574175430877293685628960),(2000,911161652310523858267926855728),(2001,38689869402176441069002778),(2002,54105001920977349363826743),(2003,108202698242195238399959087),(2004,1630442168093589546),(2005,113643491624268673533354039),(2006,13208332681419566997542),(2007,1080977168656080974),(2008,9150512902143969075257),(2009,139104060399773),(2010,316941969976562747592248115232),(2011,7600761173241754034209),(2012,29319919406308679481688093),(2013,2271889873847501996386049052737575),(2014,9003105606937009922230),(2015,284752506234715910802440798214),(2016,7084252339178893434944),(2017,13208386727914703872047),(2018,316949224343182218854067060792),(2019,6774894324722861442214566746865711),(2020,1116994970222714923),(2021,139104597442741),(2022,138554572284001),(2023,747778050270619949720538570766),(2024,1080966172666880043),(2027,8855364976073895190575),(2028,13355960682703403573295),(2029,9335174031759701098680),(2030,9335174020763913486517),(2033,79171347423311),(2034,113259362132049),(2035,871572052649856674244758044704),(2036,79170139185167),(2037,106114953052305),(2039,9298275991627162722397),(2040,9298086840441269624910),(2041,58491143491831240866600528985042124832),(2042,9298239962829606887517),(2043,8523364136590689566854),(2044,136902151053457),(2045,131955220553809),(2046,871582330806719663732727447584),(2047,8043708236831480209423),(2049,8854874055127880818750),(2050,8855364950236311781438),(2051,12550750365),(2053,940910601038889697840082829372),(2055,9003105606939157668054),(2057,8043708243429020115022),(2058,69521167673662056447795350),(2061,8892366589653893169286),(2063,37782510954696409776373792),(2064,1135009369000632363),(2066,316949224232528776009641082936),(2068,1035937327380496551),(2069,13577366650332568223761),(2070,38690238436166246469435454),(2071,1892464),(2072,76169927396920719559073873),(2074,114856808282398596600119356),(2077,14698029195),(2078,1040432681274458250),(2079,12282110087),(2080,86321461862534),(2081,100615851221126),(2082,12282208401),(2083,14429905038),(2084,118209782104209),(2086,810734254925430923),(2087,73148498426729119146492050),(2089,1094495120403906699),(2092,981886983818363026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546963,get4 s2546963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d143c9c5bb10e5 0x23d464a873b196e 0x1fd45db84629203 0x234c480873b0986) (w 0x31443f9865511ea 0x1e40908905017a 0x7143a980810a32 0x325480988d29203)) (q (w 0x29262658d66945f 0x3772517c5bb145d 0x323434d88bf0356 0xa54149843b0e2a) (w 0x232c3c2902511c2 0x95c7668436968b 0xa1c31e82ff0606 0x4e462382830bc2))) (q (q (w 0x217a4f9c56313e6 0x5e6424880902f2 0x1bf43d3876513e5 0x5e43fc88cb0f82) (w 0x32d423a83f90632 0x11e424087f3019e 0x3cc07280f5145e 0x2d120bcc0070166)) (q (w 0x31cc46983cd07a2 0x20432a817893e7 0x20648081c50ea6 0x25b20bcc4150bf9) (w 0x2b22480c1bb192a 0x326465a847517be 0x12043f9896d8192 0x1d94004890108f2)))) (q (q (q (w 0x25b400449018f82 0x27cc23c84810fe6 0x24063e087651202 0x1d4c0598a0b0ff2) (w 0x217a4b6c081038a 0x28be46989f39f82 0x2d164b680811341 0x29c65a8c950f25)) (q (w 0x24044b68009015e 0x1d4c0e28081168a 0x1afc00440818166 0x1fba3a9c1c51976) (w 0x397442d47939b5e 0x29c5ae490190be 0x1d4c4b6c7930012 0x1fec05981c50102))) (q (q (w 0x92c74340818ffe 0x3e5446783d1085e 0x3c4470c82ff11a6 0xb4c2658fb901b6) (w 0x23d43a488cb0dfa 0x1e448241c585da 0x10be11f8c6c8497 0x1d2446989930951)) (q (w 0x38547bc475391ea 0x1cd43e9807b1352 0x343c09089a71382 0x1cdc29280bd0ea2) (w 0x219c43180070996 0xdac6b5473790be 0x16cc42d8d770792 0x3ba43e9885d080a))))) (q (q (q (q (w 0x217424087371012 0x3de239bc86710be 0x20a44128525130e 0xbac77549878a32) (w 0x261e28c85b3130e 0x12043e285b31015 0x204c406881705d6 0x1fd4401c4cb1006)) (q (w 0x205e2da8bbb130e 0x1f3418f836b1635 0x20ac41488251046 0x442411c51905d6) (w 0x9743158047089e 0x130c33482c9058e 0x232c3a888d31fe6 0x113e2d98080808f))) (q (q (w 0x113c2da8823008d 0x1cdc40b8c511dd2 0x146404080b31776 0xbac5928a00808f) (w 0x11e02387f4889f 0x10a4189843f1c65 0x1ec4fc8a850e6f 0x1c482824b019e)) (q (w 0x22240044047808e 0x208e2028f40902f 0x1b62023c0471415 0x339431d82950ad2) (w 0x1f043d4860511a2 0x286a36cc8cb0dfa 0xd1c5864829819e 0x228c2328463064a)))) (q (q (q (w 0x1c50d48a3996e 0x1cec26388a3017a 0xdc47a88d318e6 0x2a1a4c3c7f30902) (w 0x1c41447378e6e 0x261e0238e65130e 0x131c45180bd1349 0x23d44698c730e76)) (q (w 0x228e3f98481006e 0x228a0f9c29503e5 0x261c0238e650496 0x261e0f588fa9147) (w 0x441eb886310a6 0x1cb45868bfd064a 0x118c1a384a1061e 0x3f1a1ebc7f308ca))) (q (q (w 0x1cb628c8d8f1dd2 0x264e42d8e150fa5 0x1a9c58dcf930cd5 0x17c036899311f6) (w 0x20042d9872d0242 0x130c3a78b1f0ee6 0x131426383d7017a 0x1ae436a88d318e6)) (q (w 0x23e447a87290e76 0xdc3f487f30902 0x37438543d78b7e 0x2cb47da836b17fa) (w 0x3bcc2d9821b10e6 0x1c1eb88530316 0x1cec394853b006e 0x234c26384c511ea)))))) (q (q (q (q (q (w 0x1fa447c87f30902 0x2cb42518fa881bb 0x3721ebc4c30316 0x1bec33440dd8166) (w 0x33c2d98acb150e 0x130c3a7808110b2 0x1a9e05988f911a6 0x33c565821b07ad)) (q (w 0x1d3c46986a71002 0x23e43f48b1f0ee6 0x3652353c0b3008e 0x16cc4258af90a36) (w 0x2412396c8f50e52 0xb9c40049939352 0x2cc0c58af91326 0x2be43f849939ac2))) (q (q (w 0x1cb44c985b307ae 0x11d41fc821b0632 0x11e40678cb51596 0x20445180dd000e) (w 0x23e43f48b1f0ee6 0x37435380b3008e 0x16d402380811146 0x1aac06140dd8102)) (q (w 0x32e400a83470d2a 0x286c04b87fd196e 0x23d439d82650d1e 0x14a429284c7098a) (w 0x1fcc47c88cb0ea2 0x30e059804701ba 0x406a1ebc9870f91 0x30c00480c9141e)))) (q (q (q (w 0x32d2061c08101ba 0x1fcc06784751922 0x11c06184790902 0x8fc5078600808f) (w 0x14ec347c0090187 0x202023c0dd008e 0x11e3fa80470b6a 0x339474984871e71)) (q (w 0x1bf416a86d91846 0x2daa06ec2ed1196 0x35a45058053000e 0x1aae02982c88d4f) (w 0x200236cc6e91b51 0x86c7a046e9946e 0x1fe43e08a05058e 0x1aac26083f90ffa))) (q (q (w 0x2cc6d486a7102e 0x1aae04085b5008e 0x20043fc80dd0ff9 0x1aac3f487ef0fda) (w 0x37604085b50166 0x1cb63fc88e90ff9 0x1cb240bc25d0cd1 0x281402388d30986)) (q (w 0x37458f87730f82 0x37605986ab11f2 0x1fcc23c855b1051 0x11c35580dd0902) (w 0x216a06ec0810b6a 0x2694004455b9aee 0x106c06784708d57 0x234c23c84810fe6))))) (q (q (q (q (w 0x12f402681208e5b 0x1cec3f98463017a 0x2eec47c841b11ea 0x2425d83f90166) (w 0x108420d87f30902 0x20a602380dd0976 0x23e441484c30e59 0x2cc02380dd1776)) (q (w 0x2684023c0810b6a 0x200a06ec04701e6 0x1cb604087f50b6a 0x1cb406785b30e6d) (w 0x2047158a2f11a6 0x11c4a580b301ba 0x200e1b588728e5b 0x1fcc06785b51435))) (q (q (w 0x374040872d0902 0x16d45c28c1e8e5b 0x1f62414c0a7015a 0x20a404048a39eca) (w 0x219a396c0470e5a 0x20a643188491fb2 0x1cb63968973008d 0x86c0728b511b1d)) (q (w 0x14640048ef311d3 0x1fa446980d50a76 0x252e3f9848111f2 0x17fc30188e31f89) (w 0x252c05680a7015e 0x16d43f9853b11f2 0x1cb402380810166 0x23a456545ff81ba)))) (q (q (q (w 0x14ec06a80cf0d1e 0x35406787530fd2 0x23e428c85ff008e 0x37439687f50166) (w 0x180206ec0810b6a 0x3722ffc0ad015e 0x14ec2ff804712e2 0x1f22023c0470e5a)) (q (w 0x2d3c00440dd8252 0x1a3e02380b31976 0x233400480ad1595 0x1a3c02380b30f26) (w 0x1d4e29b8e5e8e5b 0x1e4e433885f10b6 0x11c059896d0d1d 0x1a3e3ff80478e5a))) (q (q (w 0x241213ec28704f9 0x1cb63538d690096 0xaea471c4091f7d 0x1c1437a82ff1762) (w 0x11742488c4e8deb 0x23a42db8aee91d3 0x23e64438aee91d3 0x37624a5ca7508b9)) (q (w 0x37a418b8c69168e 0x104c1998b3f08ba 0x11c473e84750962 0x117447c80d10922) (w 0x3412199c6cb11d2 0x117419980d10922 0xccc065811a8667 0x23a616987e68667))))))) (q (q (q (q (q (q (w 0x27d424589790c5d 0x117420d8e7d1a2e 0x2942199c8f90666 0x24124b6c8f901a2) (w 0x55c03e8c4701ee 0x25b42de80d1000a 0x25e629d833311f2 0xccc0688005209d)) (q (w 0x23e44bc85b50a76 0xccc07b811a8667 0xa0a199c8f901a2 0x14f42af85b10b0a) (w 0x2f04627833b0836 0x23e4068833302b6 0x2a82199c96d159e 0x23e60028d1d0852))) (q (q (w 0x28da46cc00511b1 0x1b9c25e496d940e 0xccc00480f506f2 0x261e199800892f3) (w 0x2bbc29d842f12f1 0x2d84701831692f3 0x12dc27284e309c2 0xccc22e82771366)) (q (w 0x264e20d8601085e 0x2a0c00484e313cd 0x10bc199845d1326 0x33c54349938836) (w 0x14ec20d83331326 0x187c0bc497992f2 0x122c5ce8b6082f3 0x186c59e49938922)))) (q (q (q (w 0x25e406786ca9353 0x8fc20f860093cf 0x281c4a98008940f 0x25e436589e70666) (w 0x254e4bc8acf0a76 0x25e600380fb16d5 0x283a4f3c5bb1435 0x4d42d54a1b8b76)) (q (w 0x1174272866b0b5a 0x1aee07a86ba8b57 0x261c0788a1b0975 0x1aee57786e70d76) (w 0x261e06789730235 0xfda35dc3330d76 0x1aec3654a2f98be 0xee405689048d97))) (q (q (w 0x286c2dd84771596 0xccc00480cf0666 0x38044f343b98d96 0x33c1dc800700f6) (w 0xee64a983330d96 0x2bc14281dd1209 0x2a1c39b80b1141e 0x1aec1dc8961019e)) (q (w 0x2e320eec33312a6 0x32420e43b981ea 0xddc07d84bc883b 0x212c268838a86ef) (w 0x1fa235dc86f1016 0x16dc0ee46cb839a 0x261a4a9caef03bb 0x4ba199c9530666))))) (q (q (q (q (w 0x1aea4a9c70f030a 0xccc56746bb9f5e 0x3cc4cb41dd83ba 0x19aa199ce01047a) (w 0x258654f8397872e 0x2c124c3d0491fed 0x2d1c2d54997977a 0x3a522d5c45d0cd6)) (q (w 0x1c4a4f3c0bd050e 0x25b6147822912da 0x25e22d5ca890b55 0x3cec4b7437986f2) (w 0x2a0e4ac845c9437 0x1f22418c0651061 0x3345ea4aa18246 0x2d1610f8906964b))) (q (q (w 0x2d1e18a84191609 0x14c25a7cd210011 0x31c64e4b518dce 0x2a8655087e696bb) (w 0x1725b5cd3f0241 0x2e1604680930366 0x257a5c6c2e314f9 0xce461e495f9a4e)) (q (w 0x26c455e85fa976f 0x37044214abd8c9e 0x21625dec8390f9e 0x2e364038855171a) (w 0x11724f5c9eb0fd9 0x10545b34b5196a2 0xcba5b3c491172a 0x11745678b5107b2)))) (q (q (q (w 0xcbe57387f30dce 0x2cf21f0c3e10ff5 0x1244220844b16fe 0xc0417187e6959f) (w 0x19c454687910e0e 0x7e45a883bd0cea 0x106c55989968ce3 0xcbc5a8845d1d5e)) (q (w 0xfac5598c2a8ceb 0x3412573cb5108ba 0x2b9c3fd4b7f819a 0xd4c2374ae7865e) (w 0x7e44b687ec972b 0x25b60ee87eb0f92 0x2476197891d08b9 0x215c40c81230871))) (q (q (w 0x3dc074896d0fc6 0x104c1f387fd123a 0x1174373899707f2 0x19d41978b51077a) (w 0x1a743f7467595ce 0x16aa33ac8010cea 0x265c20d841312c2 0x2d4422e867509ca)) (q (w 0x2a0c5a845ab865e 0x2d441f0845c8ceb 0xf6454f894a87c3 0xcbc2d58b5108ba) (w 0x2acc7578c5e8b57 0x14bc22e8b5109ca 0xcbc22e85ab0922 0xf8448ecaef0b57)))))) (q (q (q (q (q (w 0x1f9c091867087c3 0x106425d80e90f92 0xc5c5a8845d07c6 0x2d4422e83dd07b2) (w 0x1b9c197891d07c2 0xbf21f0c69d0fde 0x114c3fe46718d42 0x16ac3f98f670fda)) (q (w 0x1a743f787eb03ba 0x20043ff83e103ba 0x3dc1d784bc83bb 0x2474373832f03ba) (w 0x111c29741dd96a2 0x24740ee866912de 0x7765a8845d0dce 0xcbc48e86751aa1))) (q (q (w 0x60c56a41dd83ba 0x3cc56f432f8312 0xf862208b36875f 0x334229c07f0241) (w 0x16ae51e883688bb 0x19d634086791159 0x1a7643d8deb1129 0x11d2161c2c31129)) (q (w 0x1fea350c0250042 0x19ec71346e783da 0x217c42d886b0b2e 0x24760ee88651012) (w 0x252e33c867b1155 0x1efc35d867b10e9 0x14ca35dc1dd1296 0xbb457c47bf9512)))) (q (q (q (w 0x11d4350834092db 0x24d24cbc0cf120a 0xbb43f8896d1ffe 0x4a43ea493583ba) (w 0x3152541c87110b6 0x3f5c4774ae785da 0x390453787e900be 0x240728ee90d7e)) (q (w 0x308a577c87110ea 0x3546f54b5183ba 0x2e6e0ee8b9a97ab 0x2f7e3d88a7d0ff5) (w 0x77406d82db1979 0x165c3d94c2386d6 0x252c176888f101e 0xad453e47b383ba))) (q (q (w 0x1d243d885911bd6 0x3acc47a88cb0eee 0x7742cb867b05da 0x217c16a9034856b) (w 0xf1c5f587b6986b 0x1ede0ee888f186a 0x1bfc1b58b791bd5 0x2f0c5464b798ee2)) (q (w 0x30d649b8ce897d7 0x2b642d883e10a11 0x3e2c5d443e19ba2 0x36aa5d4c1dd05da) (w 0x294a61ecaff12ea 0x30d461e4c558316 0x31a63508008987b 0x31b618883130a01))))) (q (q (q (q (w 0x3c7c2c98ba1094d 0x1bfc46b836b0316 0x25b246bc1dd0ee2 0x130c2d88b3707f2) (w 0x1fc461e86f718da 0x36442934ba18fea 0x32760ee83c900ca 0x24d206ec0dd0fed)) (q (w 0x24d63f489d31786 0x24d478d8ea9026d 0x33fa49ac5b513ba 0xe541ce8935042e) (w 0x2cdc4ba83f90a02 0x27742d885af0a76 0x30f463684c31742 0x274e62b885a926b))) (q (q (w 0x1b460ee81430da1 0x3c725adc28716b5 0x2c825d0cea913ba 0x318a590c0050152) (w 0x2c8448a4c3d8afe 0x112c2fe8b890c9e 0xb548054b218882 0xdac15a4c5790b6)) (q (w 0x205265ac865056b 0xad43fd4cff856a 0x2c7c4c48c57056b 0x24d44a582ed18af) (w 0x1d02682c1dd0986 0x34143fa474183ba 0xfe415984a89a0b 0x2f423786350e12)))) (q (q (q (w 0xef4488835317b2 0x20e46748b270a66 0x21d443c900b0d76 0x1d0c05984c31f5e) (w 0xabc4a58b1f1312 0x2ea2159c1dd05da 0x2be231ac2db01b6 0xfdc1a9846f07f2)) (q (w 0x252c56c853307ce 0x18d467f84f505da 0x24d44a584c30566 0x2dfc57742b39a0a) (w 0xacc28282b516ba 0x2b4a159c9350986 0x158c4a88ed506d2 0xb645ec8b3103ee))) (q (q (w 0xfb481a83bd0fb2 0x183c3068533068a 0x40b467487731312 0xbb426187b3163e) (w 0x774449888f1296 0x40b43198bd883ef 0x222c0ee83c717da 0x21bc447889303ee)) (q (w 0x252c17684c30566 0xfb429941f7926a 0x90e20f82428567 0x13d427c86dd0c95) (w 0xbb42618c56856b 0x15ca1f6c1dd126a 0x148c5ed816906a2 0xf1c3a88785151a)))))))) (q (q (q (q (q (q (q (w 0x2194430859716f2 0xb5416b82d910b6 0x2a43d646bb83ba 0x19ec33f88648f67) (w 0x192a1f6c93507da 0x2bbe22589750a9e 0xcc474585f104f1 0xc5c60882b50af2)) (q (w 0x9e62dc8aef0a12 0xad66e88b211b55 0x2c72198c1dd1e05 0x3a2c2f8c5bd1302) (w 0x14cc13c82b519d2 0xfb449a82af15b2 0x30ec004427983ee 0x14041ce844d01ca))) (q (q (w 0x141478d8b5d15de 0xad42f88306856b 0x7dc1f6893504f2 0x192c2a885f883ef) (w 0x17ec152824284f3 0x90e5c4864f0bf2 0xad61538ac11ba9 0x1104225827908dd)) (q (w 0x20040fb87f487db 0x11366d287e883ef 0x18d22f8c6751161 0x21bc43c880b0cf2) (w 0x24d631a87e68ceb 0x16d45208c231031 0xabc49a894b0cf2 0x124473b87f50cea)))) (q (q (q (w 0x127233ac1f70986 0x19d40fb844518da 0x2b062cb8898926b 0x2c7c4c486612006) (w 0x235c5ef4aef83ba 0x1edc44546bb8d76 0x1edc35d81c88f6f 0x24d431885b10fe2)) (q (w 0x7dc23c84c30a7e 0x3c7a35dc6750dee 0xfe410d84a7127e 0x197c30185f90bf6) (w 0xb541b588d70f62 0x2be23dbc1dd10c2 0xb5428686030e9a 0x1fbc29d87b705da))) (q (q (w 0x1fc437b85b50fd2 0x130c16a8aee8a1b 0x143465a847905da 0x19d435d87f10dee) (w 0x14363fa84c303ee 0x7841538feb1795 0x22641578309060e 0x80c09b46bb9742)) (q (w 0x3c6c35d87e91302 0x1aee6368445093a 0x12a400483f917d1 0x3aa44ef46f783ba) (w 0x33547fc80188e9b 0x23d4497852314de 0x165c51c401983ba 0x3c6c3a680188f6f))))) (q (q (q (q (w 0xe741ca82ed0986 0x140463684790cfa 0x19d449a86bb088a 0x223a00cc50d03ee) (w 0x3faa0fbc86f078e 0x140678d839d9ff2 0x4dc286c25b060d 0x1aee1b58ad28ceb)) (q (w 0x344200cc0191001 0x1d365ae8471019e 0x643dfc4f30f7d 0x24d62b18dc091af) (w 0x217c446888f0fb2 0x232c4b687851126 0x1f6249fc1dd05da 0x1c1c42f880f1a36))) (q (q (w 0x77417686b912da 0x16e449f4aef9896 0xfe43f88aef0fd2 0x14cc1f3835308de) (w 0x256c27984c311ae 0x217a46bc01909f6 0x219249fc8930d0a 0x1efc4e8c9d11d82)) (q (w 0x11d246bc01911ae 0x265c06780fd1f3a 0x2bbe2618af8932f 0x2c863f889d70fea) (w 0x16c429d874d07f2 0x2de646b82af05da 0x24bc7fe8c171021 0xbb458f88f50e86)))) (q (q (q (w 0x32f25bfc9d703ba 0x3a9c0c580db05a6 0x1fc25c4c1dd1022 0x20425bfc7f516fe) (w 0x36c18c8815116e 0x1ca41fc8deb08de 0x2c7c47a896d0e86 0x22de0ee836b05da)) (q (w 0x217c40781271115 0x1fc45bf88b712db 0x386440548b793ae 0x130c45b4b7f90de) (w 0x2bba45bcb7911ae 0x13f460883f913ae 0x1fd417687f109fe 0x22de00c88b711ae))) (q (q (w 0x2c82577c1dd1ff9 0x1d341fc88d705da 0x1d3615788b70a76 0x22de68880a90c01) (w 0x322a46bc4fb0fed 0x34461f4b218622 0x217c093880e96f3 0x2f2e06e87ee9753)) (q (w 0x2af25efc1ed05f9 0x34cc29d85fb04ee 0x192c36d895b0af2 0x154c23a4c178c32) (w 0x5e45474553819e 0x192c36d8553122a 0x17ea0bccb5d0c32 0x5e429d8997122a)))))) (q (q (q (q (q (w 0x2c8436d861916ba 0x643a68c17055e 0x17ec20f87ac82f3 0x15e4699853b1bf6) (w 0x1b6c157817917de 0x643a686190c96 0x1a1c345886482f3 0x41640678a168aa7)) (q (w 0x199a3a6c2af16ba 0x1eb600c8179029a 0x1eb44cbccd30611 0x177a3d6c01902f2) (w 0x2e2c59ac583166a 0x39ac0678b8096bb 0x308e57c87f49703 0x1eb4310874d02f1))) (q (q (w 0x62c3f4474d8032 0x188450b8178987f 0x27523d6c7ad0032 0x13ec3d680b31702) (w 0x77400c81790e9a 0x1eb634187fe8e9b 0x154418b844108dd 0x23f429d839b0af2)) (q (w 0x1d3430c864b0486 0x5e600c82af02f2 0x2182121c48f12b5 0x3edc42d45519712) (w 0x1114590849c8e9b 0x127600c81790486 0x2a5a46bc01911ae 0x164c1fc8535116e)))) (q (q (q (w 0x62c3f8836b15f2 0x2c7c3b984c3055e 0x1f4a45bc1dd05da 0x412408b80dd0112) (w 0x148c45b829b019e 0x1ae447a88d3125e 0x275c23c85b50fd2 0x13fc0ee84c305da)) (q (w 0x5e400c88d709f6 0x219208bc7f5093a 0x11e4802449d91ee 0x45c0bc82ed0986) (w 0xb43f4411791ae 0x22de7b38302805b 0xc1c0a68f3f142d 0x5e412187f6829b))) (q (q (w 0x2cc0a648d78032 0x6446b87ad03ba 0xbb48024117822e 0x5e423c84c3022e) (w 0x1114547411791ae 0x45c24880190c32 0x124c00c8bef02f2 0x21aa00cc179022e)) (q (w 0x45e4e488b10d0a 0x5363c7823d1681 0x2cda0bccdab0a09 0x37440bc84410b62) (w 0x1eb61aa84a882f3 0x53440e8b1f0e86 0x2d844c985b507f2 0x11143f685b10a76))))) (q (q (q (q (w 0x141400c84c302f2 0x1aea0bcc1dd022e 0xfe43b88b610a6a 0xb8c5c687410f62) (w 0x2164403884910aa 0x223a0c1171096 0x326462787718666 0x23243a18b5691af)) (q (w 0x304a47bcb1f06d6 0x8f46908987019e 0x241d787c8930f 0x2a821d7c7e70246) (w 0xebc066811f00e2 0x77447b43af9a42 0x1fc44c38117103a 0x640bc87410b72))) (q (q (w 0x76c0a648f78986 0x1d0c06a86f6829b 0x2c7c4d3811b023e 0x107c6d581d31326) (w 0x16f40edc1dd16c2 0x141447b853b029a 0x640bc8741022e 0x3d7c43d41178986)) (q (w 0x1dcc3018b5e829b 0xdac58f902d15f2 0x11bc2ab8b3682f3 0x45c22089750916) (w 0x1fb208bc5051ba2 0x11045b646f78032 0x23de1e58be08e83 0x3aea08bc1170fe9)))) (q (q (q (w 0x14ec4c9498785d6 0x3541f0811b0b62 0x207c58f87431bd6 0x212c42784c30b6a) (w 0xf860ee85050032 0xc1a0bcc1dd02f1 0xf8442a817902ba 0x215c33c8041106a)) (q (w 0x130c427884b10b2 0x5760ee81170032 0x2c3c11c8d7f04c5 0x84c08f8ba5026e) (w 0x36ac5ce80b9166a 0xe541cd841f13ba 0x2bfc3a0850916c2 0x5746e885b50b62))) (q (q (w 0x2bda05cc505022e 0x220bcc46f0aae 0x155c23b80cd1b8a 0x5e2131cd2116c2) (w 0x98c0bcc4410916 0x2e743d642638a0a 0x2c7c3a1826307f2 0x5e46d581d30986)) (q (w 0x5e60ee850511be 0x5e4131c94b0be1 0x77402081da82f3 0x5e429d87410b7a) (w 0x374426180b904c6 0x1fd4282811702ba 0xdac03283ac8083 0x2e60ee885b0fa6))))))) (q (q (q (q (q (q (w 0x37442488b671b55 0x26a208bc0410a0a 0x45c6d5849107da 0x141402084911ba2) (w 0x1f740a187ce8083 0x5762208ada822f 0x2a020bcc903058d 0x1bda0edc15b01a2)) (q (w 0x10602083e19dba 0xfb643d8faf0b1d 0x14163008b2f1205 0x14260ee836b0759) (w 0xb322f8cac1113d 0x111459b42cd9206 0xa3c55147418882 0xc1c568892a8f5b))) (q (q (w 0x50c421481f8612 0x3d8c44f48df9142 0x26c4751492b9f9a 0x264e220844b18f2) (w 0x1efa4d4c1dd0f81 0x308a3dfc0410486 0xfe42dc881d13a2 0x13dc26182431822)) (q (w 0x1043df87f109e6 0x1bac05e8c18903b 0xfe435c8a970c02 0x27260ee84c315f2) (w 0x2cbc28280f3032d 0x7e447b4197952e 0x223c3ec85630246 0x141657c880f111a)))) (q (q (q (w 0x217a47bc9c91125 0xacc47b85051392 0x28f42de819707f2 0x256c29d89d109ee) (w 0x1bdc02084c30486 0x65e40e87f10f7e 0x19dc4fb82b31779 0x210441b88430ac6)) (q (w 0x256c1218197108a 0x20743df89d10082 0xba43f7419783ba 0x1bdc0e981968a0b) (w 0xb1c7d2811a832f 0x2c7c3a18deb01aa 0xa3c3dfc1dd0986 0x49c351481d93ae))) (q (q (w 0x22ac44e88f7878e 0x209a4e4c1dd1032 0x222c0938ba70b72 0xa3c40e880f111e) (w 0x1fbc4eb84c31392 0x16c40cb86f70fe2 0x7543d6481d8fd6 0x1d343cd87c103c2)) (q (w 0x21e441c88731d36 0x7744eb887110b6 0x234c1fc8b388f83 0x1c2a4e4c1dd15f2) (w 0x1a4033809b090a 0x241c13885690a4a 0x1b8c3d6892f039a 0x1bf438087051182))))) (q (q (q (q (w 0x77414781430606 0x1c403682cc8dc7 0x275c51e87be859b 0x28c45d282cc8e03) (w 0x1f640be8131149e 0x7840f585df0b06 0x223444581270dc6 0x1c04407889310be)) (q (w 0x1fa43e0837f0dee 0xe541cd8b210b6a 0x10429d8bff0a06 0x20740cb89d70986) (w 0x20dc09389c882fb 0x5f441e8805107e 0x275c2da87e90f82 0xe6c1ca84c31642))) (q (q (w 0x207429d8bff0a06 0x40920bec1970082 0x226457c83f91672 0x275c44e88971316) (w 0xb364eb89c903ba 0x190416e84871389 0x7d438387a905fe 0x32cc3ae875503e2)) (q (w 0x222c2b1828f1ace 0x224c42f888d111e 0xb364eb82cd101e 0x2c84166870112d9) (w 0x14ec5ff850306fe 0x20740be87f10082 0xb3626186f7032e 0x20fc41b88f71085)))) (q (q (q (w 0x5f43f882cd100a 0x7740cb89d70986 0x21c20bec6f703a6 0xf840be41978e9a) (w 0xb3675a8a1682fb 0x10437b817d159a 0x36e46698e1687c3 0x1b8e0ee88ca8c83)) (q (w 0x16c43208621142d 0x2d72380c04102fa 0x3ad428183950736 0x256c29d87410b7a) (w 0x5f41f087010082 0x16c440f43e18dee 0xc4454f82b30b72 0x1c0429d82cc8e03))) (q (q (w 0x5f437b83e11642 0x77457a417d8082 0x1bdc76e817c859b 0xf862488c1682fb) (w 0x2a3a380c4451325 0xf8437b87010c32 0x265a1f0c04102fa 0x5f430c83e10bb2)) (q (w 0x14ec55e43e18082 0x1864626864b0af2 0x15f44cb8bef09fe 0x13fc5f78c4d0c96) (w 0x1040be861907c2 0x3a045bc89b882fb 0x281c4ad82431776 0xdac39184a687c3)))))) (q (q (q (q (q (w 0x90c46b470183ba 0x5f402083e10a76 0x2aa474147238dee 0x13c00481990f7f) (w 0x2bfc5038bbb1d02 0x13c74047c18b6a 0x76c3b8481d9776 0x232e0be86f70ee3)) (q (w 0x369446bc81d0011 0x1f0411e88cb0b7a 0x1c8c14d817d0dee 0x2b1c239429b82fa) (w 0xf84121853b0aae 0x27547358c4287c3 0xb140598d7b07c2 0x1bdc0be881d047a))) (q (q (w 0xa6e0ee80410536 0x1864764841f0ee1 0xa6c37b8d570a76 0x37ba020c04102fa) (w 0x5f60208b370e82 0x1eaa14dcdbd10f1 0x11821f0c6ed149a 0x774294446183ba)) (q (w 0x14960ee852488e7 0x12a2255c1dd0955 0x77425344a983ba 0x149e0ee8526894f) (w 0x1192291c1dd0a45 0x774233446583ba 0x118e0ee846288cf 0xea2256c1dd0959)))) (q (q (q (w 0x7741d543a983ba 0xe9e0ee83a68757 0x27b21d6c1dd0759 0x774469452983ba) (w 0x1bde0ee883a8aaf 0x2342283c1dd0a0d 0x774384472383ba 0x18fe0ee863e8e13)) (q (w 0x1ae23a0c1dd0f5d 0x77458f46b983ba 0x1ebe0ee88f48ee3 0x2c5a33bc1dd0ced) (w 0x77419547c183ba 0x1a660ee86988657 0x301241dc1dd1659 0x7742f248cb83ba))) (q (q (w 0x23460ee89488bcb 0x300a191c1dd0645 0x7745c348d383ba 0x23de0ee892491eb) (w 0x3222492c1dd178d 0x77446a494983ba 0xb9e0ee82e691ab 0x336a4a2c1dd1289)) (q (w 0x7745ec496d83ba 0x23760ee88dc9327 0x376a364c1dd0d91 0x774351499783ba) (w 0x23860ee88e08d47 0x24ea4dcc1dd1b2d 0x774593493b83ba 0x27260ee8e92938b))))) (q (q (q (q (w 0x1e6a467c1dd119d 0x7744ed479b83ba 0x276e0ee8c7293a3 0x3bb24f6c1dd1d65) (w 0x77477c4a3183ba 0x293e0ee8a6a949b 0x3d4a535c1dd1661 0x77445f4aa383ba)) (q (w 0x52e0ee814a917f 0x407a553c1dd154d 0x7746964abd83ba 0x20860ee88209583) (w 0x332a362c1dd0d89 0x7747f34ac783ba 0x2bd60ee8fb895b7 0x3daa57bc1dd1f3d))) (q (q (w 0x7747d14b1783ba 0x2c9e0ee9024963f 0x23aa596c1dd2059 0x77471a48eb83ba) (w 0x14560ee85149663 0x285259ac1dd1d7d 0x7745914a1583ba 0x2ce0ee80b29647)) (q (w 0x113a023c1dd008d 0x774480444f83ba 0x2060ee80809203 0x32c259cc1dd1929) (w 0x7747b74b4183ba 0x19b60ee866c96af 0x30da0e2c1dd0389 0x7743474b5d83ba)))) (q (q (q (w 0x5f6559817c83bb 0x177a347c57f19a1 0x19fc4004b5f9e0a 0x1cec2324b618fde) (w 0x2db618f87f896cf 0x2e7a5c0c0f70979 0x1254296475b8eb6 0x125430d87a51842)) (q (w 0x177a3d2c7fd1842 0xb6c78f4ab7956e 0x2e1e43588091092 0x4c40ba85af0bbd) (w 0x139457f8b9e8b5f 0x256a5c4c61909e6 0x2e24248864b0afa 0xb6c4294b898c32))) (q (q (w 0x27743ad4b8d9026 0x2bfc4ba8ab30082 0x2d8434789370b66 0x1a3e3fe87a51712) (w 0x2bfc5cf8647060d 0x12543fe8b8916c2 0x2a443d2868f0922 0x1a3e3d2868f092e)) (q (w 0x1d6e23384050fe9 0xdac4468d5910f9 0x8446c47a58752 0x2a462728c2c91b3) (w 0x2e261b5818b1275 0x2b3e1ee8acf12dd 0x15ec632833f0abd 0x8d611a8e90867f))))))))) (q (q (q (q (q (q (q (q (w 0x173220bc0c9082d 0x1d443c28527071a 0x3446704ba5879a 0xefc2638526977b) (w 0x2f666998580978f 0x2a1a601c163038d 0x3b7a602c005141e 0x1b547c84c039806)) (q (w 0xb3c17e4c118e0e 0x62434b812f0512 0x72c09d81410306 0xba438386d5039a) (w 0x1ebc49785228307 0x30a2609c6830902 0x1ae437187070f62 0x305e33f82ed05aa))) (q (q (w 0x2c5a60cc9890ee1 0x62c41d4b1785d6 0x30a617189869847 0x2b2a61bcc6b0589) (w 0x2ac50447b58f6a 0xea262bc0f91887 0xa8c14047218e42 0x35644bf8c2498cb)) (q (w 0xe461c883ba92ff 0x2f72612c4050599 0x12b2635c3ef07d2 0x1a243fd4c6d880a) (w 0x1a143ff4c738fde 0x1da629b876898f3 0x5f46f485d70a59 0x175e2d985b1166e)))) (q (q (q (w 0x154c44c868910c1 0x219c37288368aa7 0x1b9441f4c8990c6 0x3222372c8971136) (w 0x2d82372c6e50d16 0x31e43f74c898cce 0x322e06a84a898f3 0x325644b868b10c5)) (q (w 0x226a64ccd7f1405 0x163c41485370d16 0x20a64a1818b192a 0x32c641f868b106d) (w 0x219a659c22910a9 0x1b9244dc89b0d16 0x16cc6394cb59c6e 0x332e3a48dea997b))) (q (q (w 0x216c3c980db0ef2 0x13fc2a8868b1012 0x32f45b08c4d0032 0x62c261894713ae) (w 0x216c34588708033 0x10245e94551997a 0x11845b28067001e 0x25ec3b288fb038e)) (q (w 0x20a43bd87750daa 0x275c31886730316 0x14dc15785530b7e 0x154464a831f1136) (w 0x226c30c900e8ef3 0x11e45b089470e72 0x1ce67c2855113ae 0x6643c9c05312f1))))) (q (q (q (q (w 0x18643318c329053 0x4dc151891492f3 0x26dc2fc825b0162 0xa1c65a89d716c2) (w 0x16fc4eb86310c9a 0x16d43f48aff0b62 0x35ea5b2c9430aa6 0x2d2c50147938f26)) (q (w 0x25e42d387931afe 0x2d8465e89d70aa6 0x1bac5368cb08f27 0x86c1fc84610e7a) (w 0x1e4c4db85f90f1e 0x25e43268b65050e 0x32f45b086730b4e 0x16d457f89d708f2))) (q (q (w 0x16c464a8f85063e 0x35a239ec5510aa6 0x154c2da81311052 0x4dc0d68d688f27) (w 0x322430c87931053 0x1cf44eb8b611bce 0x250c47e87788f27 0x1cf42ef81e10f26)) (q (w 0xd7c2498f850e72 0x2d841888313068a 0x325457f89d708f2 0x154c2da87e90b62) (w 0x2d844c1866886bf 0x313400c8c448e7b 0x275c5b0873d0e72 0x1fa42d88c9515fe)))) (q (q (q (w 0x664a185530b6a 0x177c10d85f31961 0x226c2d28ea10f2e 0x18643218647062e) (w 0x250c00c86030c46 0x16c464a89d716c2 0xd7c2a985b50fd2 0x1a418e870a8033)) (q (w 0x71c0e6854d031a 0x1dd420086d50eca 0xdac2c68a690ef6 0x251a200c5370ce6) (w 0x154411584011612 0x32540a181e106fe 0x154c2da87e90b62 0x15341d2858c8803))) (q (q (w 0x1b5446d8777039a 0x10042f5879d0f32 0x15442f98cb10286 0x14dc33985b50fd2) (w 0x7842a985b1192a 0x1cf64c1866a8803 0x1ddc2c6836b128e 0x100410d85eb0f32)) (q (w 0x226c2d285370bbe 0x18643218647062e 0x275c5b086030c46 0x154c2d88c950aa2) (w 0x333200cc01906be 0x313418b8739088a 0xd7c00c8c890b4a 0x2bfc4eb8cbd16c2)))))) (q (q (q (q (q (w 0x662a985b1192a 0x275c2ef86430ccd 0x2d8400c85950aa6 0x50c114879486bf) (w 0x70465844018ce6 0x1fa44a1818b0802 0x325444d853703c2 0x3ddc34587da8383)) (q (w 0x1b540e5840180ca 0x86c5b885eb0f3a 0x15442a98cbd0ce6 0x124c52d473983c2) (w 0xd944a383f91f0a 0x164c72f85e91ec2 0x1b3c3b98a350eca 0x32c40a181c70d9a))) (q (q (w 0x1fa42a887390be6 0x180c0f086730b6a 0x226c29b86470c4a 0x16541af8c890c32) (w 0x32544eb8b610032 0x280a39cc5530b62 0x191c0e087390302 0x16c42da86030c32)) (q (w 0xd7c64486250aa6 0x2d844eb80190b2a 0x154465e84008383 0xa0c0678f848803) (w 0x7341d68139063e 0x1e6436a87270802 0x86c5b885eb0f3a 0x1ce42c481c10be6)))) (q (q (q (w 0x1864323889b0a6e 0x78464486030c4a 0x1fa400c859506be 0x19cc2d885b5192a) (w 0x15442a989d716c2 0x226c4bf89468033 0x16c45818c6b192a 0x15442a989d716c2)) (q (w 0x12347c285d3077a 0x11e445c89d71bda 0xfd20e0c0190aa6 0x32f45b081c1072e) (w 0x70600c83591172 0x25a42a985d30031 0x154c5b080191bda 0x154c52981c10802))) (q (q (w 0x643998b608033 0x6ac0d182bc8383 0xd667b385aa8347 0x32aa1afc4e51865) (w 0x2a9463c43f589ee 0x70429844018032 0x642008b6109ee 0x70665e87f08033)) (q (w 0x14ea200c3e70a61 0x64639454f8a9e 0x154627d852e8033 0x24ea2a9c2b31e69) (w 0x198c55b45ab80ca 0x2cdc49b89388be7 0x31cc2d88019197a 0x1ce620283f90fe6))))) (q (q (q (q (w 0x218c3b281431531 0x154c05c85b10e4a 0x1fa400c8cbd16c2 0xa1c3b340b98b6a) (w 0x50c29b8e030a9a 0x32f42d88863166e 0x11bc18c86730fd2 0x1c9600c8471017a)) (q (w 0x33c41b80b913ae 0x217423784710632 0x31cc00c85b50e72 0x192a05cc40507f2) (w 0x1d9e5a987399bf6 0x17ca3bcc9371e69 0x272c5448de90c8a 0x2d8431186250032))) (q (q (w 0x16d449c87248be7 0x32f43b385f31962 0x17ce00c8471019e 0x226c30c8aff0bf1) (w 0x31e4322cb610d1e 0x2e663983f90172 0x12dc296838f1609 0x2d844eb893f09ca)) (q (w 0x1fd2347c019197a 0x643bc472589ca 0x2c123bdcc7316c2 0x2d8465e87939956) (w 0x1e5e026811c8f2b 0x413a259c4b306f6 0x3c407a80090196 0xa1c37284b30982)))) (q (q (q (w 0x16c42da86530fd2 0x13b431885bf197a 0x1e544c1857d139e 0x12ce4a18b610032) (w 0x2e4347877b128e 0x2822347cc7307f2 0x3dc2608d6900a6 0x251c65e868f0f2b)) (q (w 0x2e61fc80b90ef6 0x275c2598cbd0f29 0x14dc53444b398e6 0x16c43258c950c06) (w 0x644e7889b0b2a 0x1a3e5b0836513ae 0x1dee4eb80190c95 0x32546588ea10fd1))) (q (q (w 0x16c461e89430b6a 0x189433181371702 0x226c347877b0c06 0x16544eb8019139e) (w 0x31cc2e88b610b4e 0x15f439e468f8172 0x19aa39ecb6113ae 0x2d823bdcb6109da)) (q (w 0x33c3da47958cd6 0x1b945078427120a 0x16d432987e9050e 0x273c31885bf0b62) (w 0x1b965b089d70032 0x1e546b986671be6 0x273c3bd8bdd0626 0x250c5b089d70032))))))) (q (q (q (q (q (q (w 0x31cc259868f0e7a 0x1e6634787948ef7 0x30f46c38b790011 0x194c5838c271b66) (w 0x1e644c184e9139e 0x1a3c39e877b01ee 0x31cc00c8b610966 0xb1c4a144b393ae)) (q (w 0x35cc21480b10dca 0x275c00c89cf0882 0x1b944a1468f96c2 0x10a405880af160e) (w 0x644e786650c46 0x31cc3478b6113ae 0x37bc211468f8966 0x2c0c33286230847))) (q (q (w 0x12cc00c8cbd16c2 0x31cc34785770afa 0x2bfc7b646e593ae 0x1b9422084230082) (w 0x2d84347857d0aee 0x275c6398019197a 0x110462e44238966 0x15f42bf8317026e)) (q (w 0x1a3e4eb8c7316c2 0xdac29b8ab914d1 0x275c00c89cf1136 0x16c464a46e596c2) (w 0x169c2d2868f0dca 0x31cc5b084230b2a 0x108e25989470172 0x192a347c5b118e5)))) (q (q (q (w 0x3e1430187690ac2 0x1e5426185f30f82 0x2e400c836b0a6e 0x19143478c95128e) (w 0x31cc25989d70846 0xc7c3b38f848be7 0x180c3ba87650a8e 0x1b94534858d0ac2)) (q (w 0x17cc2ca836b0a6e 0x108c322868f192a 0x32f44eb84b3128e 0x2e605c8c730032) (w 0x2e2211cbe70951 0x2d8400c8c730ef2 0x2b2c05681208033 0x31400380050106))) (q (q (w 0x6600c81c08173 0x361a0e0c6e31835 0x208441a44b381e6 0x12a22f9c8fb10a6) (w 0x10142334645880a 0x21443e188108d1f 0x1bf2372c01910c2 0x218239ec2ff0dc6)) (q (w 0x311a3b4c12501ba 0x1fc23bac0050196 0x35fc327477b8b66 0x7b45f047958c4a) (w 0x1e764fb86768f33 0x17323dacfb110b5 0x27dc47f47c183f2 0x18d244dc6770382))))) (q (q (q (q (w 0x1cec233463589a2 0x24e60f681c091ff 0x1014354c6a90ee1 0x24fe56186769277) (w 0x19da4a1c4c90a49 0x1b8c59549478eee 0x9124b4c5970cf6 0xf5429349798162)) (q (w 0x6d447e8c9893af 0x26c1184a69835a 0x2a661e3847294db 0x2bc45a388c7062d) (w 0x18946dc4ab799f2 0x7e48154625826a 0x2b0e58786669573 0x3c4a3b5c1690ed5))) (q (q (w 0x1ca43d74b0f84ce 0x2d2e4ff8d309657 0x109249fc36b127d 0x2d4e22084b1015e) (w 0x2d8611c81351211 0x12b2480c9f11201 0x19824f8c40506d6 0x62c6944b659832)) (q (w 0x218a5bcc1cd039e 0x11fc38a4bd3969a 0x90c3354bdd88f6 0x3066595875e97cf) (w 0xf061e283c10e29 0x306e1848da1060d 0x309e33e84db0d45 0x48c1698019117d)))) (q (q (q (w 0x2d9c3d74c5d85e6 0x7e45a84b67863e 0x2d9616a8b6498d7 0x11824e2c6051389) (w 0x251c2c94c73961a 0x31e61558304928f 0x71a41dc2291075 0x10ec30941c783da)) (q (w 0x1ec416a8b650cba 0x1c842e646138dc6 0x3e45838a088cbb 0x2c541f940f9800e) (w 0xc1c50f8c1a87e7 0x2f72390c0e70592 0x32fc43d4c898d36 0xf1c5354c95913e))) (q (q (w 0x21cc411886c9963 0x225a65ac86f10ee 0x10fc3274cbd8a6e 0x155c05b846299a3) (w 0x2a3205bc9a912f6 0xc7c3474cd583da 0x23c0d781988d1f 0x255c6678cc4835f)) (q (w 0x256c6a68b5499b7 0x3cdc2bd8579026e 0x338627b8d4c8af7 0x26ea3cec79d0b9d) (w 0xfa42ef4cff8196 0xd8454e80310b4a 0x3554448403182fe 0x33fc0ca8d7082ff)))))) (q (q (q (q (q (w 0x8cc316857f026e 0x209a448c23d04ee 0x20bc412882b0a26 0x1f745b387d68a27) (w 0x16cc65a482580ca 0x281436a81cb104a 0x144c6d389a90d72 0xb240c085b10d4e)) (q (w 0x11e401881e1042a 0x15fc61e80190c9a 0x3cc44884b30bb2 0x8f410d85b5019e) (w 0xc13d8277017a 0x264467f403199fe 0x646d387ae8a27 0x16f419f84b28d4f))) (q (q (w 0x144c29e80cf0006 0x8f413d8cff0062 0xc667f80f30d7e 0x5fe2f6840502fd) (w 0x1a8a13dcb3110dd 0x110c214433f8996 0x20960ca81b88a27 0x209e45681ed10d5)) (q (w 0x2182415c4951f35 0x393444c482f9aba 0x7840e0489194de 0x33fe17187ca953b) (w 0x2142682ce670011 0x29065208c3f0d06 0x30fe27a83e71e49 0x14bc298849515d9)))) (q (q (q (w 0xeaa576cba3187e 0xd3c76c4c3f8796 0xbc460687e89a1f 0x2ce57e80b2981b) (w 0x1fa43f58da70ce6 0x19ce3f885bb181a 0x354a0acc1590fd1 0x1864669446b88d6)) (q (w 0x1fec34087fe981b 0x2bf4059c0b31a37 0x21e268ec7f10b66 0xc41414d278cf2) (w 0x107c06484769a53 0xa45404337866e 0x15644fc4d2d8056 0xa145dd85ff159a))) (q (q (w 0x156611e80051cce 0x34c611e8e710509 0x34ce11e80f71de5 0x34cc5de86470559) (w 0x2eec2ac815b0b7a 0x17ec130828502de 0x34745c9823d0502 0x34c45dd85590ef6)) (q (w 0x2ef40ab8b92977b 0x156411e82851776 0x156406588d69727 0x23c43fd4b939726) (w 0x219c411885e977b 0x280a433c86310ba 0x2a7c6f44d1d826a 0x12044624d3189ca))))) (q (q (q (q (w 0x378c68e85ac918b 0x353624085249a67 0x482694cd2904fd 0x354607b807d0196) (w 0x354e0a982a31a51 0xa8422389611c21 0x399c09044478a5e 0x35762bc89829aaf)) (q (w 0x17e26b0c1ed1fa1 0x16d45b04d6b8c32 0x2226002888896c3 0xee26b8c4ed1955) (w 0x36244664d7389c6 0x1076002841c9aef 0x261a573c67f15cd 0x13ec29849878d12))) (q (q (w 0x23b617888ec9b0f 0x250a4ebc68713ad 0x207468249438cfa 0x2a663438a989a0b) (w 0xcca023c683008d 0x1a2461443338006 0x2e963438ba49853 0x1f0a62bc00718ad)) (q (w 0xbac0e347c385da 0x7ce34281f2838f 0x3f3a57ac2ed15e9 0x144df4d898ce6) (w 0x5ee0bd85ae937f 0x31722d7c2ed1711 0xbb45b24b8985da 0x2cb633d8b2c96cb)))) (q (q (q (w 0x2f82591c67d1645 0x1a045ab4be18d12 0x1cb6079872c96af 0xfca62ec2eb1ee9) (w 0x1a2c5a043f38626 0x1a2634487989683 0x1eb237ac2ed0de9 0xbac60847998d0a)) (q (w 0x71609381c48f5b 0x3bba342c68516b9 0x47c2db802908d6 0x2d761f180770776) (w 0xc0617980190601 0x11a235c02908d5 0x1a0459340478c62 0xbc617886d0964f))) (q (q (w 0x2d92368c6791389 0xa747a2467f8cfe 0x3ee07d81a6938b 0x30120d3c6871671) (w 0xc541f94b398192 0x2586295896087e7 0x712175c2eb0d11 0x2f423141c58d16)) (q (w 0x2d960f1876a8d13 0x2eca194c5450651 0x414c756847701e2 0xda426f40f18836) (w 0x26564ff899489bf 0x12f24ffc2d91a25 0x2ece2728be71b5a 0x2042209c4131a61)))))))) (q (q (q (q (q (q (q (w 0x2db42304be781b6 0x30841f28ccc980b 0x179c72f43e58542 0x19e444a4c11895a) (w 0x19e43f14ccd9126 0x253c4464d138fca 0x34c643e87d9111e 0x1014261874312d9)) (q (w 0x278c0594d8d8ee2 0x1943ef40b395fa 0x15562aa865293c7 0x23de1e3859711ed) (w 0x2bf64008c270fcd 0x1fca4a7cb2b129d 0x2cac3d24d919ab2 0x36860f587c89b2f))) (q (q (w 0x155a6d2c1eb0fb5 0x27a26d6c8d52062 0x5fe3548a3502fe 0x1fba4f4c7b30bf9) (w 0x358c2934daf8166 0x9e630d82789b67 0x1f4c3f282530fb1 0x354c09b4db78fa2)) (q (w 0x107c12086009aa7 0x37161b588949b7b 0x325643d88ad192a 0x3372207c0a1081d) (w 0x275444c889d117a 0x219414788aa99bb 0x69c4554dd59086 0x1f6c5378db69bb3)))) (q (q (q (w 0x36de1b587f494df 0x22fa6edc18b1cbd 0x132443d4ddf83f2 0xc7c2304de390de) (w 0x37be2dd87e89bcf 0x350e25e8d430981 0xf8c5ae8d4b1ddd 0x168478c4d4b9ba6)) (q (w 0x216a2d0c485090e 0x194a6f9c865078e 0xf1c42a4df5954a 0x38060b888be9bff) (w 0x149423983c31d9d 0x74614381d09c07 0xc5a082c34d0209 0xfca708cbef1956))) (q (q (w 0x2a6a1f9c3e707e2 0x2a6e27d8551118e 0x383454f83e307e5 0xcdc6fe43f39746) (w 0xf8219bc23f083e 0x249c0be43e18452 0xa1c327441f8922 0x385605987ea9bfb)) (q (w 0x1b1603281ef0d89 0x16061ad85dd0b01 0x177627b84f30db9 0x160429946dd9a02) (w 0x1ff22c0c1310dba 0x385e0da86dd91fa 0x101406d84231a55 0x21bc425880b1072))))) (q (q (q (q (w 0xf2c03289b88847 0x1c9c5028d2b0f9e 0x10144b687470e8a 0x108c3fa87fb0fd2) (w 0x192c30187e719b6 0x139427d84c3055e 0x176405985811a02 0x7f670b81fd0416)) (q (w 0x108e68084fb0fcd 0x108c3fa82ed1b19 0x139470b81fd0032 0x1c9468041fd9a02) (w 0x1c961b584a68847 0x17b410d82c50fd9 0x19cc3928745140a 0xb3406a8e9c8bdb))) (q (q (w 0x101405980190bda 0x180c26181ad0846 0x108e2c08d010c96 0x6d447e81ad1a39) (w 0x385c0fe84230fda 0xd4c29941fd8fe6 0x23f40fe8bf912b6 0x340427284f3036a)) (q (w 0x108e5cd8dea83fb 0x2d322c0c36b0751 0x35922f6c31f0a6e 0x7f450b47258b2e) (w 0x1d1605981350612 0x216a4b6c6191361 0x24024d8c80b05a6 0x2b1a480c0191736)))) (q (q (q (w 0x1e2c69549b98316 0x2cc50b4b9b946a 0x1ff43e287f89a03 0x24ec43b4d1d8fea) (w 0x375249dc86d10de 0x34ae00c82ff130e 0x1f02338c6710b99 0x2a9429747c18796)) (q (w 0x208c4504d6599c2 0x22a644188a9111e 0x14ba6c6c1ed0b99 0x19a409a8d6514c2) (w 0x4c425988ae9acb 0x3592457c1b11a0e 0x22bc3148aa512aa 0x2092457cce1026a))) (q (q (w 0x33840228aa503fa 0x75c3238d28904b 0x393c02c81b903fa 0xb141648031104a) (w 0x18a433385bd0326 0x359427d8ce1026a 0x295c7314059915e 0xb1401885bd1c76)) (q (w 0x2cc55441939a0e 0x1f220ebc5bd1c96 0x64c0eb46298f82 0x17b444641939a0e) (w 0x64a0ebc89310fa 0x198c0da81b10966 0x22bc6b2813100b2 0x64e54f8c2e80b3)))))) (q (q (q (q (q (w 0x245c10d86031275 0x309406a82c9058e 0x21dc4ad819310da 0x130c670867310de) (w 0x2f9435441b589ca 0x47a331c405184a 0xf2c380882580be 0x154c466882d0f9a)) (q (w 0x10143318da70966 0x6d42dc84c30262 0x180c0598019115e 0x18ac02c8ce1154a) (w 0x1fcc6b284f3026a 0xcd42bd8aa8836b 0x12cc81e800904ea 0x6d448b82c51a0e))) (q (q (w 0x2cc02c8131026a 0x1fd43fe8d6512b6 0x256a0dacd6509ca 0x338402c81b50326) (w 0x379202ccd6509ca 0x7f4279895b1512 0x16473a85a7154a 0x1efa02ccce11aca)) (q (w 0x15640d8800911fa 0x2cc02c8e81103a 0x64e05981d280b3 0x40f200bc0170a8d) (w 0x3a220dac0050006 0x74e43287d31896 0x227213ac2610cd1 0x2b1a19ac8791bb2)))) (q (q (q (w 0x1f8a2bdc0db05a6 0x3672094c89d0252 0x132c4514663800a 0x1efe2ab88d51c46) (w 0x314a3e6c3490e29 0x3ca4349482d8bc2 0x21de144828d19ce 0x6260c4806705e1)) (q (w 0x1632451c0bf1d79 0x15221c0c3810712 0x3cb20b1c16b02c6 0x99c389438989fa) (w 0x1b8c5278ac10dfa 0x193a2a4c2d50316 0x49c3f7458d9f7a 0x214a457c7e70fee))) (q (q (w 0x120446a48fd8a6e 0x25560c588ec9277 0x3d825f2c7290759 0xbc44d4858b0eca) (w 0x30be18f8b2b075a 0x12625f4cbe90011 0x1b6e30c86db154a 0x2c62629c4c91825)) (q (w 0x2a32683c0e91d72 0xdca6b2c8651896 0x1c761c281ab0e3a 0x342e44c8cbd1a15) (w 0x1dc20d7cdbb035d 0x208c3ee417f82fe 0x36ee0b881c09b3b 0x214444c8aa3113d))))) (q (q (q (q (w 0x379655188009bb3 0x386a2c2c5852079 0x7e45c44e17800a 0xc0c0f081b89c37) (w 0x3bcc0578bba9c3b 0x19fa11ec23d15ca 0x17165a886a30b8a 0xbcc6d3889b13b5)) (q (w 0x371c597489b83da 0x23c44988a9893b7 0x148c2e086d09263 0x25522e0c6e30ea2) (w 0x3944194dc783c2 0x11c44f4864e9067 0x2cda4f4c4150c36 0x15c0894b95972a))) (q (q (w 0x3c450e8ad680af 0x7e43e440f18836 0xc5c13c846e8227 0x384c3f74279989a) (w 0x32c079892288df 0x26845054923919a 0x248c4d389231ade 0x28643f9446f88de)) (q (w 0x36a42378e649247 0x26860598d4488df 0x34a4d3c0cd023d 0x282e575811f0166) (w 0x11be23780b31d31 0x1a8a50ec42310e1 0x184a575c67d0992 0x32342f186138f46)))) (q (q (q (w 0x165c6a3858f05ce 0x1ae435289ed0eee 0x351617682d512d2 0x184e1768c8d0c25) (w 0x35142f18b630b95 0x27dc6a3858f05ce 0x1ae435289ed0eee 0xbb416a89690876)) (q (w 0x178e2cb867f070e 0xe1c2f1834f1759 0x1c4c53585cb051a 0x1ae438389ed13ee) (w 0xbb416a89690876 0x21e22f1c5970cfe 0x1ca42c583a70b6e 0xeac00684648b17))) (q (q (w 0x2841b9840d0d2e 0x162c2f78ad30942 0xd2c1a88565114a 0x1ebc39d87290e2a) (w 0x1dc451a89ed0eee 0x25a421d85bf1296 0x165c33f82ed05aa 0x1cc438f8857031e)) (q (w 0xe0c29b8572801b 0x1ddc2e3800d061a 0x184c646867f13da 0x215c2df894b0b2e) (w 0x360fa81f1025e 0x344c983c11cb1 0x184c3f482290f1a 0x178c0f68d45191a))))))) (q (q (q (q (q (w 0x16fc4a586b90d4a 0xbb416a89690876 0x3642b85970cfe 0x233c0c7c0bd06a9) (w 0x34144821d04de 0x16fc4a586b90dd6 0x3642b82d505da 0x2a6c69c805515c5)) (q (w 0x13ec2988ba307ce 0xdce6cc8008861b 0x2a921e0cb251dd2 0x306a206c52f15e2) (w 0x97c08445739e36 0x138c7908ab28213 0x1db42ef425f9e12 0x1204232458b8b4e))) (q (q (w 0x1abc0824697863e 0x1ebc5918c270e7a 0x18e4752471f89b6 0x1afa31cc16b06a2) (w 0xf1c613473181ca 0x128625083a68edb 0x116c34c88d317b9 0xcfe093833e88b7)) (q (w 0x2e444b482550e79 0x1ef4706478d991a 0xaae05982aa8f7b 0x20224a5c4e50979) (w 0x312c47d49ed81b6 0x163c0c082c89537 0x100c2f74ae38b2e 0x1dfc346870d044a)))) (q (q (q (w 0x170c2d18bf30efa 0xec00881a902d2 0x387c0e78ac10696 0x19dc46d86b90daa) (w 0x251c1c28771146a 0x2cc32042258a6e 0x11e43c588e08807 0x123c4ad86730b47)) (q (w 0x1ffc3f885b30ff6 0x1fba386c7f90922 0x16ec3f481ed0616 0x2c9c2e5828703c2) (w 0x1dec3fd85630b2e 0x200433c86e30f0a 0x1fc433984790e1a 0x16dc24887ff0ff2))) (q (q (w 0x26846d4470d8fe2 0x3b5a3bfc5b90fd2 0x18fc31d84cd0cb6 0x24fc0c28ed5165a) (w 0x165c48787a70d76 0x19dc3bb86e30f0a 0x7bc4e8465b8d02 0x1fd45598af10f92)) (q (w 0x2cc3f5837f0cb6 0x296c6db865c921f 0x1bec0f783cb00ca 0x16541c989090f92) (w 0x19043358ce115e2 0x2cc487880112b6 0x1ffc3fd86810fd2 0x194533865c8c83))))) (q (q (q (w 0x1f2232ec1ed0796 0x1a041b5865d0802 0x3dc5d9465d8fde 0x122c4ad865d0fea) (w 0x19043fd87e90ffe 0x14fc3bf85b90b62 0x12442478a9f0e1a 0x2bcc4ae465d88f2)) (q (w 0x1bee2478ab30916 0x1c8c14381b51ecd 0xddc00486fb0ffa 0x123c23c8ab301f2) (w 0xe8424887ff153e 0x254a07cc77f0e1a 0xa4c14a84cd078a 0x1c8c3688a6b127e))) (q (q (w 0x6d62cb81ed0d02 0x1ff40ed855911ad 0x1fd432d87eb036a 0x1fbc32e880101f2) (w 0x16c43f487fb0c82 0x1ffc24784790b72 0x1c3454f837f0922 0x25da07cc77f0a7e)) (w 0x1b58836 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2877773149089082458118),(6,74960263567918360487796791),(9,10847144907794660253719),(11,7261360160768925175141195976376392),(12,1572993),(14,13423141001),(22,891813340661211182),(24,1121499123834839191),(32,1094496220117393614),(35,1035928528602734689),(43,990904629574475924),(44,1139534413333717165),(45,99516339609744),(49,11585361491348481859613),(53,136905573081177),(57,6494042137350181625991),(64,74962256289190918019350625),(79,6368958884011645846577117779017768),(89,1581239),(91,4442229027421021012352150330933270),(92,8486430116046624153744),(97,8966153571994233585811),(110,123154966519841),(111,1824007880823758854),(117,842270998262947987),(118,6899906541816393212043),(120,1094501717742641357),(124,1040455223545094331),(125,8929210537654111821963),(130,47189460052425859396275059923991371802),(131,66196621656182437750923407),(132,833265447403208844),(133,120956816359563),(134,15101198425),(137,79172421034033),(139,8486322008206566809616),(146,85771571437601),(148,9150593946049359388705),(150,21269960379812885529550588767753338927),(151,222104838832168),(165,7708187196958688130282974519984208),(166,9298086840439994327101),(167,8929061902373466005673),(168,788223404620783751),(172,127005875298350),(174,133605495578802),(177,1612345298024603689),(178,8486484144393913065499),(184,1080959577744744497),(188,1094477524124123270),(189,9298244502169805332649),(190,69521536658088626178605256),(191,4908912642392955575482632607612978),(193,8782600290678451883182326737420302),(196,38689426612764127604891659),(199,221207),(200,8855446057364291846193),(201,12953542719),(203,8265069192108703334433),(209,1414190210337841178),(211,4169401058206027333664),(215,62870562857093628412641416),(218,777500098112323837168122822715),(224,4722659250934043246624),(226,4169401059854355226653),(227,11142342363015744405542),(228,1892398),(232,118209782366265),(233,911196411547415071451825831983),(234,1085497266528452713),(235,7261716725888061932480330596040783),(238,9150620989088540393569),(249,96718529974004235079254033),(251,8855419053355559501905),(253,33851841631294956146851856),(254,9335174021313803460781),(257,136902151102633),(258,98967926202513),(274,21270163236108662838164513141180153894),(279,36272091640008663909163026),(280,34456525915544702910005266),(282,968375087236817043),(286,8966135553199758074039),(289,1139534415615697111),(293,968374536943911051),(297,309514329630138468605683433504),(300,126034796609696959604080660),(303,136905372737755),(305,138555110064257),(314,139102986379445),(316,75264598429080214484648136),(317,6937153602761000305435512970862614),(318,824256598410469415),(331,2361439976303886696488),(333,9298276038911934242894),(335,9150666047630171045977),(336,139103322202320),(341,1116998822876577960),(345,123709555286161),(346,136903694753961),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,1414162721943142426),(353,9298140883638609731611),(358,4722780864068645797914),(370,37478951172067865624117276),(371,562985691509047338),(373,34155991687204313848209440),(374,516155),(375,1072111691360620170398830813226),(376,4722830383870988599310),(384,11806208975238779502624),(390,1139542662220849297),(391,216059672625224),(401,12322888955985366491143),(404,98531328466168114862940166),(405,827042477460455760500823244872),(406,1013428127551529110),(407,17833685210873310782750726),(408,27717009467),(409,1094492919501873291),(410,614090803299794646622169186336),(411,1094492920844050579),(415,38689205305889984162021405),(426,1228827),(427,1094502817254269129),(428,136352328237113),(430,6494010598407284031622),(431,626470808192510343313691885772),(433,15637487750),(435,27506161805062804009533446),(441,118208037208198),(444,8929210537655454359691),(448,199018181959757),(449,199018182058061),(452,139104530112669),(453,114852675792881974466011165),(456,8154397743114857177230),(459,139102986576077),(462,136902151143569),(465,963221926042033300959301853199),(467,1504246261309063238),(468,1504246261309063182),(469,1504246261309030414),(470,1504245711217672206),(471,968376734691368993),(472,1013428677844287695),(474,37783396483989687744757812),(476,120960977576075),(480,14429692049),(491,11142481974604998238222),(493,116562259992721),(496,37783396492986988307603485),(498,76473450434699700440080590),(499,123709286916241),(502,109417084915114256768811050),(505,123709487816849),(506,139104395993293),(511,14429913271),(512,123709823811729),(513,1139547061543108801),(515,9150593984536695742522),(517,856689267197407851383156326406),(518,136904298954897),(519,34457669766817254566592539),(520,56831271426894235342291427456484769871),(521,76473450434699150415782092),(523,972895731307700371),(526,8486488680436113793171),(527,75264524637605818315497672),(529,4722780864068444471322),(535,1094498968963309715),(539,7627107077052457967525339045756980),(540,37783101187441528345460753),(542,120406322323590),(547,9335156016261747146971),(550,968374537145081902),(551,4722659247634904252433),(553,113809789468807),(556,11142112676136213594126),(557,6774564996098088503714114319867922),(558,118211392782471),(560,1540279456911474758),(561,1540279456911474710),(562,1540279456911376406),(563,1540278906820018198),(565,126458401448087),(567,63),(569,12987084341976047943712),(574,1824024375511933004),(577,1013428677374484683),(580,4427619445341766123592),(588,9187577550176570228920),(590,8855301932278463569979),(592,100948737442092447257190470),(595,1558296054712647754),(596,1558296054712647706),(597,1558296054712582170),(598,1558295504352788506),(601,102816619495563),(607,990912328102002771),(623,307037240588872627375456190492),(629,986399382491603098),(631,132504104665233),(640,16711688337),(642,12885418039),(643,12987016787981636993041),(644,1504252308622983182),(646,12953493683),(647,58491143595836943550005854831098126368),(648,12987052816778924777545),(649,1103514964244193426),(650,12322861933837510909966),(651,100949106403997718168084494),(657,12987084341976316444752),(658,12987084341976316444704),(659,12987084341976316379168),(660,4611978786491248934941),(676,316950431387276292734308450351),(679,1908963),(680,139103322177693),(681,139103322177681),(682,1121523315305283751),(683,4722803382616941117472),(684,133603213631635),(685,8486466157489234174016),(697,16711688363),(701,4722776346173823598621),(704,1504252308690165774),(705,74962293209714411527602344),(706,72544146400066922349740170),(707,108203325476541837037101126),(709,76473745654655874479030445),(710,75264635376617605148655798),(719,13577366650333038387277),(720,517249969361719402061986086023539039084584),(721,76472675635365374679900222),(724,1085495067303846033),(725,198094285300995605387404460049),(727,27506014231101416629723150),(736,21270183533375360719076945436978380862),(738,2596457948432968646164450791350304),(747,9187564039927108395208),(748,139104932995265),(749,15906513073),(750,9335174025712856998109),(753,2596457950549179004699921609031728),(754,7708172398800220013494626989596701),(758,108203325485551235315195983),(760,1135039062525976672),(761,747785303826006048140717056014),(767,133605830647955),(777,21270183530899178409064774434367635505),(779,921139219441970303187357696050),(786,139104932987061),(788,111226488643361994382630977),(790,9298280542513306992820),(794,8965694149300729634845),(796,4132543599405718667321),(799,4722911482202137542712),(802,12765664863547799822362),(804,1630362445313171503),(808,1121530463204868153),(817,8966153565948462940307),(822,4442347877523953975019148354519062),(824,2596428236360241211622221278543920),(825,639039),(826,106114885976232),(827,28455206974),(831,563009333223759931),(834,76472675203001665288912952),(836,1540314091594899538),(838,213856219643910),(839,103367400792108542871592982),(840,216055242899462),(841,213308745809960),(842,213310893555784),(843,103367622153040725921095702),(844,123624987840968476690931730),(845,224853617901608),(846,104581381537576550012780570),(847,3449143),(848,118761685377159),(849,4722803382616404246560),(850,3547451),(851,28724166703),(852,4722888963653842223154),(853,788214607252701318),(854,3186971),(855,3514653),(858,218256548134952),(859,216057524879400),(860,28992077886),(861,13356005721448121065551),(862,3187043),(863,11745312907),(864,162181455118376),(866,279805581928444819058503049233),(867,100949475365906288218857486),(868,4722888963654916128830),(869,11142617080943813640206),(872,4612231017211466842174),(874,3547439),(875,9335174029561080512725),(876,968379485551779903),(877,76473745663670222505738424),(878,139104932954226),(879,136901546647641),(880,3187015),(881,27717009470),(882,6490925728341436618938218147414048),(883,131945757810735),(884,13651725588179337232434),(885,3547447),(886,114852565094406981922807837),(887,3350841),(888,126447528566823),(889,963886330949066886),(890,8681324441756734285428465414176794),(891,240188176162134634838995894304),(892,74962256266689967145156752),(895,3383643),(896,3394610782213994307598),(899,3547457),(900,4722645736836559159318),(901,3099395317538511470598),(902,123709622509646),(903,222656742391880),(904,220457719136328),(905,11806479192865622130736),(906,224306009833544),(907,911181903773496907051444265040),(910,269898132273184108093777444874),(911,21270183473939125378862925483224571930),(912,12953542813),(913,4612231017210124419128),(914,1657393389933232208),(915,3481935),(916,3514703),(918,8929210522810436378758),(919,3187027),(920,11745337483),(921,1139543211977154769),(922,3383639),(923,599232500292500697545736077446),(924,75264635318065312367788238),(925,3514711),(926,4722659250934311747616),(927,13577312604388663763017),(928,309521584107542002496432513086),(929,3416411),(930,1139534415279956141),(932,3514715),(934,7600923335265207566369),(935,4612122917624927993888),(937,13355960679953819361322),(939,221199),(940,279807093454708262015361998880),(941,12618554794363857715222),(943,12322888962033217830991),(945,8855473062466562695215),(946,3449191),(947,75264635367604908268863694),(948,1008911880117420065),(949,33853797224871843798065196),(950,37783101264010418793480221),(952,27918336062),(953,3416427),(954,1089973376687325319),(955,3481963),(956,139104395993304),(957,1974350),(959,1892415),(960,200666509836360),(963,4237634337858303434304845512151844530707300381),(964,12953518129),(965,16980344949),(966,8295822478326691380630683948220448),(967,1099011914909311159),(969,9335137989768207024334),(970,9335174016364055011498),(971,13624361099),(972,1042418959786412277015595376678),(973,544971292731113504),(974,4722875446807511941168),(978,100953792421997814362005518),(980,3449209),(981,11585118278274758623261),(982,8782736489774992637541603795533838),(983,28723642430),(985,102266997989527),(986,9150512907648506642489),(987,109412398870099158672826415),(988,14020088512500852293692),(989,127005942538378),(990,72544072586067931645411472),(991,4422075372045669932871609907396640),(992,111225898279994890541080593),(993,96718788228419618752167965),(994,316947410474810426097557692478),(995,36573880323514957748928556),(998,1837517581872365639),(1008,8523364151434700570771),(1025,1035941170838724683),(1035,139102986346675),(1038,133603213631627),(1039,9150666030585593839760),(1040,4722830383871055749134),(1041,13651108585133172252722),(1042,1228815),(1043,9298239982621621100591),(1044,986391134812381352),(1045,1139547610023633080),(1046,9298280541962477576307),(1047,8265006121920630620221),(1048,4612194968619949875217),(1049,86321730297995),(1053,4722884429266077171738),(1062,9298167937122211668057),(1075,916148777569752264776211759154),(1083,7870322661647908724924154431004710),(1090,927837190817448070),(1091,13893034119),(1092,8486470650642897944723),(1096,1080987069696835665),(1101,316949224232501746713751838752),(1105,93694961032858202682998803),(1108,916148777938741191646431281202),(1111,123158188490785),(1113,8264925050529462878257),(1114,864786795631353905),(1115,792356585258650822265140543520),(1116,14832836817),(1117,963870385950048399),(1118,9150621011627119288416),(1119,4722659250934311682080),(1120,3383599),(1121,12987052816778052313120),(1122,113643491678320666228826199),(1123,15101296841),(1124,1532058),(1125,846853145309220565352855535686),(1126,12282159242),(1127,576493741612089370),(1128,38690238400125353480118301),(1129,1504253408134668358),(1130,4722803380417380991008),(1132,1089990971020664967),(1133,3481959),(1134,4722884453456339779622),(1135,8855473083357954695207),(1136,4464634545523806371902),(1137,34759827421229969580310534),(1138,111610229284998),(1139,119311240405195),(1140,85766269542459),(1141,38689795660246588066226193),(1142,11142297321521979711530),(1143,37783101187438229072502798),(1144,11806425149669892284448),(1145,8855419025868775497821),(1146,100953275899619970961244239),(1147,37783101264010418592153629),(1148,8929206034605582499975),(1149,1360119526280519694),(1150,1035930176594927674),(1151,1932092074401251350),(1152,599228873072216347671039295514),(1153,1094477525801844870),(1154,118209782169742),(1155,11437526296992653131814),(1156,102816284000428),(1157,9150512881256066572303),(1158,517290349550174368700421426912865582178348),(1160,118211527385238),(1161,1040450275608158358),(1162,837771247731761298),(1163,139104596893867),(1164,2629947),(1165,220455571390504),(1166,623994323392716799523829579835),(1167,1139547611231568050),(1168,842269349062525062),(1169,10134569046),(1170,12618563858742213533766),(1171,132506252411087),(1172,13892968602),(1173,138554573062273),(1174,96718788228420168709439520),(1175,3514721),(1176,279803768576604373966018437152),(1177,1823996883291488266),(1178,111225640025575109828288529),(1179,132506252411081),(1180,38689795484596856347287584),(1181,38690090776630969282052128),(1182,133605831155925),(1184,3416379),(1185,12987070831177367224352),(1186,38689020838445948128845853),(1187,576514633339748394),(1188,846849518089030855946956030024),(1189,1139534415481356442),(1190,10537361542),(1191,316946806011882599434980302862),(1192,3099395317540793450536),(1194,11142297323721472737327),(1195,139103322177743),(1196,1013431426891784399),(1197,139103322218696),(1198,1094495670428688586),(1199,73450766923757856256327884),(1200,1139534415347245265),(1201,3481903),(1202,113809252540550),(1203,1094495120471548054),(1204,563013732679532604),(1205,11437814525719537303574),(1206,1139547611231617193),(1207,123709286916303),(1208,120406926311558),(1209,14698111110),(1210,133605831188693),(1212,1089987120515678387),(1213,3449175),(1214,8486511180284925698087),(1215,284757342233196325944519417870),(1216,12953444525),(1217,139103053766856),(1218,9150593984536427307062),(1219,11806425149670160719904),(1220,3416445),(1221,9150593972441799458873),(1222,4427475312559356477480),(1223,13892821131),(1224,13893066891),(1225,563012082808258622),(1226,9150454358104572575917),(1227,4722659249284238802973),(1228,139104597319899),(1229,120409073827982),(1230,118209782104198),(1231,78624410157102),(1233,12550627462),(1234,96217603424395),(1235,14429569159),(1236,28186771518),(1237,113811198787734),(1238,7969961798984629567622),(1239,102816619585650),(1240,7600923335263932358715),(1241,986402131471908998),(1242,15435980899),(1243,1139547611231699122),(1244,576493741612064794),(1245,842273747645841542),(1246,14698602643),(1247,126456119541907),(1248,3383631),(1249,14698340499),(1250,76473745650164369345388712),(1251,1139543211977187537),(1252,4612231017210392854588),(1253,9335174030110500782264),(1254,9298172437973059895374),(1255,1139547611231748312),(1256,4612194968620151210001),(1257,792343891906466246480739303456),(1258,136355549806721),(1259,12987016787981905428497),(1260,12953485487),(1261,76171477315281166639186055),(1262,16174817453),(1263,132504104632488),(1264,12349530247),(1265,8855085735304879267855),(1266,16913399937),(1267,11437814574651831443511),(1268,9187573042178493685946),(1269,1135009371148263485),(1270,7084252335878412132379),(1271,8486340029205837258813),(1272,12765664862997775507482),(1273,8043645193034236928064),(1274,1099011914909573335),(1275,3481969),(1276,73450729886136376067539078),(1277,1135030266030686301),(1278,118211594494102),(1279,14020102025498824499245),(1280,96718788228417968880746513),(1281,1089973926376145066),(1282,3449203),(1283,1094498968694874259),(1284,986403780940742794),(1285,117660697346182),(1286,113809252540554),(1287,1035943925054292115),(1288,8486484158686758821927),(1289,13892731023),(1290,4722911475605067776056),(1291,136352395346100),(1292,14429642890),(1293,1139544311488717007),(1294,554659402002359395574820093978),(1295,102816753819802),(1296,118210050613399),(1297,14429937839),(1298,98967926169768),(1299,101716906614956),(1300,869296994879168658),(1301,1918659564040838266886),(1302,1918673076490464280582),(1303,623997044361407779714067169424),(1304,563012082405433386),(1305,1859630),(1306,3416435),(1307,13651153631026661179442),(1308,13355929148158552530991),(1309,2580783),(1310,136352327213111),(1311,2596309380213084992755351517659162),(1312,9150593969142727974955),(1313,12482633771),(1314,120960977617083),(1315,31131758528153741401669642),(1316,106389641527147222668673053),(1317,13208332681418425950255),(1318,7708172342585058572317944185184282),(1319,576493741612089391),(1320,13892763783),(1321,1974318),(1322,8117553800061904306330),(1323,11745247375),(1324,11476877451),(1326,109411541598346),(1327,14161232019),(1328,1117027414004408500),(1329,1103514963975757970),(1330,120960977617035),(1331,16980344941),(1332,76473745411448850015985837),(1333,563012081197498416),(1334,34456525915544702910005271),(1335,343044507239979073989135416893476788502544),(1336,186372858675272),(1337,9298086821201158496334),(1338,123709756735695),(1339,1085491220020134095),(1340,12765709902292852490266),(1341,1080943079768596527),(1342,1711436585461579836),(1343,9298276039463032750258),(1344,1094477526070509718),(1345,8265069192107898028065),(1346,8486470663288824971407),(1347,8486470663288824971398),(1348,132506252378321),(1349,1094495120404332698),(1350,1657393389933035568),(1351,9335151502766045298844),(1352,76473487328188397346496713),(1353,7084252354570109820987),(1354,118211594215559),(1355,995413729243398294),(1356,12987016787981637378080),(1357,91282754682830180527235086),(1358,6530723898583773806624),(1359,123709622509772),(1360,85771571175457),(1361,4612194960923368480800),(1362,136904298930380),(1363,4722884453456608215082),(1364,136352328261805),(1365,864793387331870763),(1366,837769589873303595),(1367,255041944849036826302558306322),(1368,134156727574675),(1369,123709890977992),(1370,1035933475129811008),(1371,1094498419274899601),(1372,13577366650332568363025),(1373,136903694032953),(1374,4612122918174683807776),(1375,9187577558973267247304),(1376,4722645732437975711782),(1377,1139540460647653546),(1378,6774938895399978805198602399047727),(1379,576493741612023834),(1380,8929174493463661822102),(1381,8486326530506415587462),(1382,1859759),(1383,75264487721597473333584079),(1384,1080970025589129360),(1385,1630371792168960074),(1386,17833685210871661313736710),(1387,120410617782426),(1388,15101264077),(1389,106393072833234457305251872),(1390,123709555384531),(1391,10335953035),(1392,136354543091917),(1393,13356284967166818525282),(1394,1094498968359362743),(1395,11806479192865622130720),(1396,1950091077466054670),(1397,4612122917624391122976),(1398,136904298438801),(1399,106394327491054646451732512),(1400,123709823754385),(1401,123709823811787),(1402,436884901942657053),(1403,4464621008333423632416),(1404,4722780864068645937214),(1405,4612122917624525439038),(1406,9297861628023166976032),(1407,1974499),(1408,1121520016703504534),(1409,1139547611231781084),(1410,990912328639299788),(1411,14161502355),(1412,14698373298),(1413,916185041101049062167285293083),(1414,27506272503542194532073478),(1415,59822521210098784730594229708680224808),(1416,113809789468811),(1417,86322065784966),(1418,123709555384477),(1419,508942496047685664),(1420,14698127502),(1421,109417121718467188446683183),(1422,136902151184556),(1423,4722884429816101527578),(1424,1008927827197239452),(1425,4612122915973915475997),(1426,14429593735),(1427,4464621029226359275576),(1428,824257699399393415),(1429,22482518078),(1430,563013732679778366),(1431,118761685926023),(1432,846820508149126327687409426454),(1433,12953452601),(1434,871585958027251672001020698656),(1435,8486475169637500305608),(1436,8486470661088258408595),(1437,111225344855148633803726895),(1438,75264635363109005894017224),(1439,1121520017039089872),(1440,299615645240530842604924239904),(1441,8486331036855090659496),(1442,93696215650149293718151206),(1443,1094495670428672206),(1444,75264487744112722557165768),(1445,1117025211692531885),(1446,13208413754460270772294),(1447,118210050474118),(1448,562985691509030944),(1449,121510397894811),(1450,1139547609688015048),(1451,4464621029225822404656),(1452,9187577558973266985127),(1453,940909693458729988909940834361),(1454,123708951314577),(1455,626472924403049032116258603184),(1456,133606837543093),(1458,277330306866150151540777033775),(1459,38689426653311919024750614),(1460,27506272503543844001349638),(1461,963870386151342219),(1462,126449676312647),(1463,1085473625149415592),(1464,132503232192657),(1465,15101239504),(1466,12550815901),(1467,1139544861982859464),(1468,747788326140383911643862843406),(1469,100949475365906288218857546),(1470,98416425255046),(1471,856720401243413320762238025787),(1472,120960977551547),(1473,1228939),(1474,62871669594184056575180936),(1475,777502514082242013876017578031),(1476,292766414593564689),(1477,132504104632497),(1478,8486340029207381065789),(1479,133605831123122),(1480,1842040971433844776),(1481,133603213631566),(1482,8486475169637500330190),(1483,26297235985448724523532298),(1484,1022417731935420554),(1485,1032518465439183130984138104887),(1486,119861331779735),(1487,9003105606939157643476),(1488,16712081601),(1490,15200626076826045120544),(1491,279803768724178326555694850080),(1492,8043645193034236903457),(1493,981886983818403975),(1495,133603012305043),(1496,100615380738099),(1497,9335065931624279105690),(1498,9150566911255912357917),(1499,118761685901447),(1500,120960976576539),(1501,133603213631642),(1502,11806997106822568337440),(1503,9187573047126564462797),(1504,1040449725516931207),(1505,1581105),(1506,38689869442723682464489519),(1507,106390194929469433955590176),(1508,1581113),(1509,123158188392481),(1510,113811735634063),(1511,9799082127),(1512,1666466560019808338),(1513,886434588447054839993682411584),(1514,1558330689396105295),(1515,124526480408516941180502096),(1516,8855486620552029077654),(1517,13577366650333038387279),(1518,1837521980254511180),(1519,792320314938127972792055300143),(1520,279805883901577742343670726688),(1521,1085491220087267537),(1522,1932087675817869326),(1523,8264843959346414444571),(1524,968389378404638858),(1525,1657430774133956688),(1526,4169401060405654708286),(1527,139103053611165),(1528,136354476007629),(1529,37480832969660159670714408),(1530,14020088512500852465756),(1531,118761684885575),(1532,8929206035155875692742),(1533,16174817425),(1534,103375480398456633684475911),(1535,1139544311555875029),(1536,1139544311555596466),(1537,50180425800181940729301195231133532202),(1538,12618608822715979284559),(1539,116008611299462),(1540,916177787583101432530488442964),(1541,9150593985088197378198),(1542,1139547611231813809),(1543,198465338834984),(1544,7343088965789065153786194986090522),(1545,4464548965584940433470),(1546,134702188298408),(1547,37783396483980339681173563),(1548,38689426666822717974110270),(1549,12953485483),(1550,8929215044004330766538),(1551,101167351947411),(1552,132506252443860),(1553,576493191252271130),(1554,38689869393186286123597850),(1556,96718677764131256539545629),(1557,132506252443863),(1558,1089990971021205705),(1559,316943783107001714360000569358),(1560,73148092724472930144239754),(1561,73148129640483477639512268),(1562,1085491220087242909),(1563,842273747176341672),(1564,136904768422005),(1565,127008090284167),(1566,1121528812863414441),(1567,12322933991431280402446),(1568,297137346941367964621597106216),(1569,8080601730480551911562),(1570,1139544862318362829),(1571,8929061901822569136274),(1572,1089998115900416135),(1573,1080969473349263407),(1574,136903762043084),(1575,1040450275608289415),(1576,136354475982937),(1577,37783396411922196894187582),(1578,16173719595),(1579,986401580642394259),(1580,1139547610493149365),(1581,616564265785070719723181252782),(1582,6490985146439458115534816635379744),(1583,1135044011537080521),(1584,569508639874179046496250413171),(1585,1121523865061089449),(1586,1121496924475957398),(1587,1139547611231748280),(1588,972895726811078794),(1589,4612194960923368357905),(1590,12765664862997775466522),(1591,8892393620597372199057),(1592,9335174031209609765079),(1593,6936809416135599331503817682403334),(1594,120408805351558),(1595,986403230916870298),(1596,9150454355355659272360),(1597,73450729886136926427529384),(1598,195166803951656),(1599,13892796561),(1600,9187564044322335940742),(1601,921139219441970303187357958226),(1602,1121523865060548665),(1603,100615649837190),(1604,29319735037954830299922472),(1605,1558330689396105298),(1606,1842034374364004401),(1607,13208413748962376736809),(1608,599232500034174211926862971030),(1609,121510599155912),(1610,827020117424715826828330106894),(1611,63140926257734053179022696360545189960),(1612,1089973926577488042),(1613,1121529913046393045),(1614,316941969902739739749866799121),(1615,13624262795),(1616,205064556347464),(1617,12550791307),(1618,1630356946144419851),(1619,1089990971155439762),(1620,1040450275608486035),(1621,139104395952333),(1622,17833574498881471909085190),(1623,9335169527061635563692),(1624,4612194978516896825392),(1625,8855274888140710928435),(1626,916148777569752264777151397938),(1627,12618090910408166268950),(1628,12618090910408166268998),(1629,12282183827),(1630,1035951067315855456),(1631,12322934001327489499150),(1632,1139547609419415733),(1633,9335174031760506552529),(1634,139104932864208),(1635,139104530170037),(1636,139104530301109),(1637,1932094823784374298),(1638,1135043460169998426),(1639,1121520016837714127),(1640,1121530461929758904),(1641,139104597442737),(1642,13577366650331427512367),(1643,13892763793),(1644,37783396502006285545832488),(1645,139104932864207),(1646,7626800101776549316084055187292256),(1647,972895730300936330),(1648,139103322087597),(1649,15053052128636160344140),(1650,96718677800160054565314592),(1651,1747432393037717551),(1652,123709890822301),(1653,13429788193594314203180),(1654,1819489987075645487),(1655,120410617757883),(1656,139104060448981),(1657,981904030141407378),(1658,34457448261756137867935784),(1659,133603213615274),(1660,123709823770769),(1661,12953428113),(1662,133603213394067),(1663,5756032738067560767504),(1664,16644579508),(1665,1121529913046163637),(1666,1094477526070386822),(1667,14698127495),(1668,15975159617400802197518),(1669,896344759624724147112873033802),(1670,6899906535768877908119),(1671,36271648864106050285371436),(1672,8966135548799832473746),(1673,1135043455203942416),(1674,1094498968963571890),(1675,1094498968963571893),(1676,73450582456316567458594962),(1677,16644964481),(1678,599232500292108819502740398142),(1679,1008908577555210283),(1680,14429937811),(1681,14698004619),(1682,1139531112785330316),(1683,1117005965943611470),(1684,1121499123901980838),(1685,53174150463247594541649066376441487392),(1686,1094484123408851079),(1687,11437499272096421175334),(1688,6774919088359793276237139554197518),(1689,8929305125891811532982),(1690,599232499111764944048062873743),(1691,96718677547955175890878481),(1693,120410684416142),(1694,139102919409821),(1695,117659959222411),(1696,101167352037514),(1697,8929210537655118545042),(1699,11585118260682304167978),(1700,1013431426690441373),(1701,9298172442926432616593),(1702,106390195037559124419862560),(1703,1121520017039106255),(1704,986391135013691527),(1705,9187320822455069933703),(1706,1666395641519857714),(1707,102814673166478),(1708,12322888959833724805134),(1709,111225898279992691517685777),(1710,9335174025712856965339),(1711,12550643862),(1712,8855274860648692310059),(1713,138553095626845),(1714,911196411547415071451892940847),(1715,12987016787981905813536),(1716,14698373290),(1717,1139547611231699154),(1718,120409074057386),(1719,11745280135),(1720,139104395944141),(1721,123709756645515),(1722,9298276039463032791218),(1723,100615717052444),(1724,995415378779332754),(1725,139104596877450),(1726,12282282131),(1727,102816753819818),(1728,833262149740863630),(1729,1135026963334570077),(1730,1008891537675518010),(1731,139103322112157),(1732,91281500277175285891588110),(1733,75264598406562216347639958),(1734,111225898279994890608189487),(1735,8265123232005697019962),(1736,12323388868188455952398),(1737,4206317070397085155368),(1738,1504252308690165830),(1739,569518312424226892029377363982),(1740,14429692051),(1741,123708816728212),(1742,916145147618989501822013947920),(1743,118210050777151),(1744,79169199677487),(1745,118209245298823),(1746,8264789916149141086255),(1747,12885418031),(1748,12886327359),(1749,9298172442927037055132),(1750,5111677298569826727285816451121184),(1751,1499200),(1752,118210855911559),(1753,106394770266955611009318944),(1754,806229005225246854),(1755,14630379595),(1756,139104597442732),(1757,594263812443374558039622746144),(1758,1094498968694907027),(1759,5111736710019457214804648511569964),(1760,13577312602188029632529),(1761,1035927977571672118),(1762,1135026961186938955),(1763,11142630614283422457903),(1764,53199082445646305766228104),(1765,139104328622261),(1766,106115422920874),(1767,14698528915),(1768,1135028616763613340),(1769,1135030815786868892),(1770,9150666030035837517881),(1771,15100256345),(1772,623994323613987603633131610144),(1773,13355884112162278826031),(1774,13577348635934797389872),(1775,38689795484596856615600145),(1776,1085466478122467473),(1777,9298140911124588765262),(1778,9297667955645594591264),(1779,12618036865563303231567),(1780,1085491220020134100),(1781,1558296054712623130),(1782,132505379938449),(1783,1695790),(1784,106114953109672),(1785,8855365002463449587776),(1786,1121523865665241272),(1787,972895727415115923),(1788,1080981022584717456),(1789,8597218685024632193230),(1790,136905573990457),(1791,8855274878243026100282),(1792,594263812443374558039622778912),(1793,1010265462251925877840346210336),(1794,9298167934925336166493),(1795,8855364996965891448886),(1796,123709756252314),(1797,1013430877001801935),(1798,123709488234700),(1799,68009899714159784504950952),(1800,1139543211104600221),(1802,1581110),(1803,8929061901823173116039),(1804,12765583798204147130397),(1805,508942495980429329),(1806,53173906908441734816112367946806263840),(1807,1612351895497400358),(1808,9298086833846011830353),(1810,130873009199294454394388527),(1812,13208337187767973437478),(1814,74055635513298410416554126),(1815,599232499111769452597506064552),(1816,9298194954321929101383),(1820,12282208403),(1822,133602945056915),(1823,12349530259),(1824,10537255051),(1825,1117016417009008840),(1827,936828446616674440),(1828,114358941212808),(1829,828762948495360138),(1831,11745280145),(1833,100615649910926),(1834,14698274955),(1837,846818694760842776950768074774),(1839,1630356947285434410),(1840,1139543762806513837),(1843,12550594707),(1847,139104395952301),(1849,76171477315259724081848489),(1850,1139547061408899245),(1852,916151800548492188689950965810),(1855,1040432131317530791),(1857,1094477526137757831),(1858,6899911046515666509959),(1861,136903225057464),(1866,11437499272096421175318),(1867,38688983890914605919617038),(1868,1491007),(1869,8486430115490425069607),(1871,136904298914000),(1875,1008926177123631179),(1876,136905372475561),(1877,9150620988537844391975),(1878,1094495120403939478),(1879,1094495120404390089),(1880,1094502817254269082),(1889,13356005721448120803375),(1890,12953444497),(1895,1837537373954220104),(1896,297140974715081595626671513649),(1897,6863017558368784269427),(1900,36271648864101102483046444),(1902,1532061),(1904,108203325476538538166509615),(1905,11745312913),(1906,233653469462570),(1907,106390084321065885076029457),(1908,10537279627),(1913,8966135553199758000274),(1914,14698340497),(1915,11437733509854981972018),(1917,963870386218524806),(1918,37782510950181812616658984),(1919,123709555376273),(1920,7896026214897271586959),(1923,96718788228417418722279441),(1924,136905372737756),(1926,139104933011676),(1927,65894353213230434428870807),(1930,136189122091238943172161781766),(1931,1121520017106231513),(1933,16711688373),(1934,136902151078056),(1935,1414163272303001647),(1937,136904298856652),(1938,136904298856605),(1939,13355951670003637805101),(1941,950361788171845811),(1943,626465670110194018049816928398),(1944,132506252443793),(1945,195612359892300956744911486991),(1947,1089998668676251814),(1948,309514329703889416103032922159),(1949,139104530211029),(1951,139104060121269),(1953,1139547611231355037),(1955,1139544311555612853),(1956,13429788193594314154028),(1957,936862535235256395),(1958,1010270902270517682980094640178),(1959,299616854461565931802300153900),(1960,7261399777570449922909246547361830),(1962,1139534415615631505),(1963,9298276025712023183453),(1964,8486150848334338334799),(1968,108202661326189092844003375),(1971,136351656190009),(1972,8043428987816060264527),(1974,76473745663672971553325268),(1977,9150404794861318774800),(1979,7600923328665922953231),(1981,12765709902292852531226),(1982,9298140877039728304144),(1984,1837521980522823709),(1985,15089729419808250069021),(1987,15089999668772650590265),(1988,136904768684089),(1990,8043708243427744768027),(1993,13356510112510483324975),(1996,37782510950181813489213480),(2000,911161652310523858267926855728),(2003,108202698242195238399959087),(2005,113643491624268673533354039),(2006,13208332681419566997542),(2007,1080977168656080974),(2009,139104060399773),(2013,2271889873847501996386049052737575),(2017,13208386727914703872047),(2020,1116994970222714923),(2021,139104597442741),(2024,1080966172666880043),(2027,8855364976073895190575),(2029,9335174031759701098680),(2030,9335174020763913486517),(2033,79171347423311),(2034,113259362132049),(2036,79170139185167),(2037,106114953052305),(2039,9298275991627162722397),(2040,9298086840441269624910),(2042,9298239962829606887517),(2045,131955220553809),(2050,8855364950236311781438),(2051,12550750365),(2058,69521167673662056447795350),(2064,1135009369000632363),(2068,1035937327380496551),(2071,1892464),(2077,14698029195),(2078,1040432681274458250),(2079,12282110087),(2080,86321461862534),(2081,100615851221126),(2082,12282208401),(2083,14429905038),(2084,118209782104209),(2086,810734254925430923),(2089,1094495120403906699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff20edc969205d 0x76c3018605036a 0x2acc3f684910ffe 0x3e435c86a5091e) (w 0x2f0c4e841b58efe 0xfcc3e48c210ff6 0xb6c16a87e70fde 0x1dfc386848b036a)) (q (w 0x123c55980f90fda 0x76e4dc81c8836b 0x16941f986290ff5 0xb4c33587e70b2a) (w 0x2a7c371878503b6 0x3e43f6877f0e1a 0x2ecc06a848f1566 0x25720edc1b51002))) (q (q (w 0x20ec3fe866b0726 0x16e43f587e90316 0x3540ed87ef0166 0x2a7c0da88011766) (w 0x123c55980f90fda 0x6d4340902e836b 0x16ba0dac4910ffe 0x16c43fd83cb03de)) (q (w 0x1c342dc87e900ca 0x6d43fa80f90fda 0x256c54f8af10f92 0x20c40e441db891e) (w 0x23443f383f30f92 0x19e42d887fb0b2e 0x1fd41b581db1002 0x1ffc07c87ed036a)))) (q (q (q (w 0x2bc207cc70d0922 0x180c3e489f50082 0x11e44c988e10796 0x14ec38683a1153e) (w 0x1fe424887ff0ac6 0x168c3ff41b581f2 0x256c07c87f90922 0x1fec0da8801091e)) (q (w 0xba40c987ee836b 0x16f20edc2ed0fda 0xbb43f683779b3e 0x3e438683a1036a) (w 0x1c341d08376836b 0x2584298437781f2 0x2384302880112b6 0x1fec247847906ee))) (q (q (w 0x6d43fe84910ffe 0x163a1bbc0f90ff2 0x1c5434d859b030e 0x181c3bb8b4d063a) (w 0x19dc3b2825502c6 0xbb44d48a1511c2 0x1ff429b83770fda 0x1fec3408563036a)) (q (w 0x1c3454f837f08f2 0x12443ff80f90ff2 0xdde4ad8caa836b 0x1f1c16a84310cbd) (w 0x17ac1148223052e 0x281431d89ff02c6 0x1b243d387b10eca 0x1c8c30286e31352))))) (q (q (q (q (w 0x14dc1bb88010cf2 0x1ffc3fc837f0ffa 0x315404f429785da 0x19e44ff828f05aa) (w 0xe4c18387ee8727 0x18fc31d828702d6 0x2a7c0da82970bc2 0x1ae43528479091e)) (q (w 0x19e437187b10f4e 0x1ffc07c87ed05da 0x10461543938922 0x180c245c9f5078b) (w 0x14ec1d088010726 0x3e40da87ed052e 0x12442478a9f0e1a 0x256c615429788f2))) (q (q (w 0xa5e0da848f052e 0xdde54f848f06ed 0x39cc63d4393836a 0x17ac10d81d0891f) (w 0xa1c24787fd0a6e 0x36a44d4863f140a 0x1ffc40086790ff2 0xba431f448f8b6a)) (q (w 0x1fbc24787eb06b2 0xba63ff88010cf2 0x1fa4247c0651041 0x2cc3f581e10412) (w 0x13be27787c9060a 0xba40c9863f050e 0x3e43fc870d08f2 0x200433c8297036a)))) (q (q (q (w 0x64e24887ff0726 0x180c302848b0ff9 0x6d41c988010326 0x1c341d080f90a76) (w 0x10207cc4910ffe 0x10546f481938b66 0x18143fe89f50bf2 0x14ec3ff80f90c06)) (q (w 0x13bc49387f0836b 0x1fe4400867901f2 0x242214bc2870ffe 0x50c136821b132a) (w 0x1bac14b85b50fd2 0x2cc3f581db0d72 0x20043fc87ff0cf2 0x197c261852e852f))) (q (q (w 0x30d461542e981f2 0x1ec417482e30fce 0x1fbc07c8da90dc6 0x19e40da82970b6a) (w 0x1f9a0dac8010ffe 0x130c32f82db186a 0x1b8c3d8852f01f2 0x1ffc400867901f2)) (q (w 0x6d60da87ed05da 0x14b46f484151729 0x2bfc4fa429794ee 0x18143fe82970326) (w 0x200407c81b50c06 0x24dc0be41938ffe 0x2cfc1f585d6836b 0x3e40da819301f2)))))) (q (q (q (q (q (w 0x2cac6ca41938b66 0x1de42d88192836b 0x2cc36c419381f2 0xbb40ed87ed0fd6) (w 0x393c5108ee285d3 0x1ebc39488f48727 0x26ac3f883cb0032 0x1f246518a1901f2)) (q (w 0xba40c987fb0726 0xc641e581b487d7 0x1fd42dd84750fe2 0x328c50c83eb01ee) (w 0x1fec07c83930f92 0xe4e00c82e90326 0x6419c848f0fe1 0x1fac23a87ef03da))) (q (q (w 0x30ec3fc81930ff6 0xa1c49c433981f2 0x64c3fd833907fe 0xe4c3f4801905d2) (w 0x243f780e7075e 0x222219cca1901de 0x1a8400480831952 0xfae41087f8875f)) (q (w 0x6400280831952 0x1fec3f787e903da 0xebc3f5805f0326 0x286404283390242) (w 0x48463480f90726 0xce650c80f90672 0xce43e48b25169d 0xebe1f587ea8673)))) (q (q (q (w 0x72c1d485890f81 0x1b8c36a87290f0a 0x1fc41e586b90f5e 0xba408e805f00f6) (w 0xe4c3f481ed0032 0x1f240c987fb0fde 0xce619c80f315be 0xe4e78685dd139d)) (q (w 0x14ba1f5ceaf1565 0x105607c85bb0082 0x1f242a986351001 0x7b43f780191712) (w 0x2c7c3fe84150fd2 0x3943fa87e705a6 0x1fac08e80d501ea 0xce43f687ef0032))) (q (q (w 0x411c07c81930ff6 0x122e067811a882b 0x1fbc33b896307ad 0x1e43f4801905d2) (w 0x1fb420a805f00da 0x286408d43398672 0x286408f43d78672 0x1a844d644158672)) (q (w 0x13be16a8800891f 0x28641eb848f0829 0x2b9a19cc0f90672 0x1aea1ebc2d516b6) (w 0x181459644158a6e 0x123e40087fb0ffa 0x1046d584410761 0x64c24783eb1dba))))) (q (q (q (q (w 0x14cc29784c305d2 0x285a1d8c0f90ffe 0x2cc0c983b11b96 0x1e5409b43b18672) (w 0x3e42b982b50e8a 0x102247c3b10672 0xa947f543eb87d6 0x2b3c1f58307145e)) (q (w 0x3e42998ad9056a 0x123c1d883390326 0x14ba15ac0f90a5e 0x123e07c83b187d6) (w 0xfda2d1c0f90a5d 0x16e61ca8a2f1522 0x19ec16d80db163d 0x256c3f387f51002))) (q (q (w 0x16e415983f31566 0x3e424787fd0b46 0x1fb419c80b30fd6 0x14cc0c987fb056a) (w 0x14ec2c6448f81f2 0x163605983930c32 0x14ba2d1c0f90a65 0x3e424785a3159e)) (q (w 0xf8c3de448f8326 0xf660c983dd07b2 0x256c3fa83e11001 0x2c543f3852f1566) (w 0x2cc3f580f90626 0x1ffc15a87ed0672 0x3bdc79b45a3891e 0xd4e1a9835b1222)))) (q (q (q (w 0xf9c1a98ad907ed 0x8a435c86eb0b46 0x1fb417480f90ffa 0x123c3ff8681056a) (w 0xf6419c80b30fd6 0xf641d881930ff6 0x18c3f3435381f2 0x1fd4674815d1002)) (q (w 0x25641ee896f12ae 0x1ae4352852f07d6 0xad43f682e901f2 0x1fec24787ff0d02) (w 0xf843f340638326 0x256467488010fea 0x2cc3f583dd12ae 0x123c3ff82b50fda))) (q (q (w 0x3e429780630ffa 0x1394374415d8672 0x5f45ca8c2d07f2 0x28143f687fd0452) (w 0x1fac15a80631352 0x123c3ff86810166 0x64c3fd835305d2 0x57419c80f90a5e)) (q (w 0x1fa2031c0f90a66 0x285c1048f3f1f26 0x6405983070612 0x1d1c3a187770ee2) (w 0x13ec3f380db1bd6 0xbb43fa85310986 0x5763f882a10ff6 0x1ca41b288250759))))))) (q (q (q (q (q (q (w 0x347405e87af183a 0x1fe45818b67063e 0x642d885a509ee 0x5742ec8495154a) (w 0x1fc417680630fe6 0xe9a0aec4790ff6 0x119c23f852116d2 0x1cec394831f16ce)) (q (w 0x115c25441938f5e 0xc841d542b58a3a 0x1474253836700d2 0xba623f852108f6) (w 0xd4e26284c70d29 0xba423380990569 0x64a04cc31f1bce 0x148422b8d5900d2))) (q (q (w 0x1ca439d87490132 0x128429140998f5e 0x1a541d18508856b 0xad41e183bf0a3e) (w 0xfec3538749125e 0x2c0c942b5863e 0x1fb400480bd05da 0x1d407380e3023e)) (q (w 0x22bc34587311dc6 0x64e06e87f705e6 0x1fa435387290569 0x1fdc179868b0326) (w 0xbb61e087f2856b 0x37417988af056a 0x64c491811e856b 0x22bc06e873100ea)))) (q (q (q (w 0x264176419385e6 0xad40c987e91b52 0x1fdc17988af0d16 0xf04457409981ba) (w 0x20ca0c9c0dd05e6 0xefc29142b59a7e 0x32fc81742ed898e 0xbb458681c900ce)) (q (w 0xc6c190845516d2 0xe425542ed8d16 0xdb41d383ad0a3e 0x14845fe8c728643) (w 0xdac1d383c3077e 0x1cec3a482ed0642 0x1b8c3d787510e52 0x1fe43fb868b1d32))) (q (q (w 0x2660c987f30132 0x1cec3a482e908c5 0x243d780970e52 0x4743f980bd00e2) (w 0x411474c83c10236 0x3ba43458ee30fd2 0x47c34487f28327 0xb3439d851d0782)) (q (w 0x411474c868b0f5e 0x394071800900e2 0x1fa2071c19301aa 0x264071415182a2) (w 0x1fdc17988af208a 0x7b44aa409981ba 0x16dc3fd87e90ff2 0x39c3f685b30b76))))) (q (q (q (q (w 0x1fc435c86d518fe 0x3a643f5868b0132 0x1fdc17988af208a 0x3a463f409981ba) (w 0xbcc45780990fea 0x310c00440e381ba 0x411415a8d0701c6 0x22bc074811b01ba)) (q (w 0xf0404c87f505e6 0x26617980dd115e 0x1fea06ecd150ff9 0x1a0c34387ff0bb2) (w 0x20ec5dc86a881c7 0xed40a541938452 0x18f4290851d090a 0x1e9c3a886050e46))) (q (q (w 0x52e33e86e30f62 0xfe42bc8a370ffd 0x1fe479b84c109d6 0xeac09c81430632) (w 0x1bac3948a0504e6 0x1ae43d789a90452 0x1ff4164867d0fda 0x349454583c91002)) (q (w 0x1343f880bd0fd2 0x12c08d86bf0086 0x3a4004805f00f6 0x1f2468389bd1632) (w 0x3a643f587f70782 0xad604c87ef0166 0x40ec59289bd0011 0xad63fb82b5024a)))) (q (q (q (w 0x1eac071c0e31001 0x1d2c3a186a50ee2 0x1fac11484cb1bd6 0x1a1c61142e98166) (w 0x16cc2dd87fb0fd2 0x35474c82e90fe2 0x1ff407987ed0452 0x1b408e80b30fd6)) (q (w 0x19f407142e98fee 0x1fa477087fe81c7 0x2bfc566891f0ff6 0xfe46888a290a6a) (w 0x18d416687651002 0x1fb474c87eb1352 0x3cc06a80b30ff2 0x1fc2176c009023a))) (q (q (w 0xba417685b70846 0x132c07180b31d32 0x47406a87f70fea 0xba6592800900da) (w 0x1fa43f8836b1289 0x1fb408f807500ee 0x132c1748d21018e 0x2643f780e30fce)) (q (w 0xba615a87f50fee 0x3fec3fd86870d45 0x38e07187f685db 0x21c44598ea70b55) (w 0x1fa444887db1132 0xc245348a168643 0xdb609a80b3060e 0x36e21d1c5570fed)))))) (q (q (q (q (q (w 0xec62ec836d0c32 0x280a1dac5730589 0xed428680b31836 0x2cc40f43b18762) (w 0xf663418472876b 0x98450f804f1af5 0xec41838a171afe 0x1a1c68f43b18166)) (q (w 0x1fa452085d91fa2 0x13d45448f2487c3 0xdde1bb877887f7 0x13942d983e50ef1) (w 0x214433e902087cb 0x62c0dd801907c2 0x34fc010808287c3 0x108e059811b023a))) (q (q (w 0x108c5d58efb1109 0xdb409b44558166 0xc2464c823902ea 0x2cc52182c5060e) (w 0x6211cc1810032 0x5ec185436d9b9a 0x27741b681370426 0x5ee295801904c6)) (q (w 0x8e44f28b8b0031 0x5ec78d80190612 0x5ee11c81810032 0x2734453806512fd) (w 0x25fc452448f877a 0x123c33c88791216 0x344c58287fd199a 0xef41f8843f127a)))) (q (q (q (w 0x16cc2988c2115c2 0x98c2df85b10a76 0x62131c7f308f2 0x98c15389e513be) (w 0x6407c817b06da 0x279207cc1810472 0x60411c836d1716 0x3e600c80f90616)) (q (w 0x1c020bdcd2710f5 0x1ff4202817b00ca 0x130c6898ccd12ea 0xef41f88be31512) (w 0x16c429d85330a5e 0x98e49380191d52 0x644ee836d026d 0x3e411c818104c6))) (q (q (w 0x24dc2d8817c84c7 0x249c13187f30a5e 0x290c11c89e501f2 0x5f65d0801881f3) (w 0xc1c1848d7f144d 0x280a11cc01913ba 0x27543128309181a 0x3e41f082391256)) (q (w 0x3e60c080190166 0x6211cca850241 0x83433a40e381c6 0x2112131c0190426) (w 0x46a185c8470cf2 0x2cc3d98915015a 0x98e13189e486db 0x6418383b106d9))))) (q (q (q (q (w 0xc2400c426384c6 0x3d2a131c26306db 0x2cc18543e18632 0x139425d430b8032) (w 0x12866ba87fc891f 0x12ae45386791149 0xc7c3fe83c50fe5 0xdac72f83ad0a6e)) (q (w 0xef46c843ad893e 0x1ff21e2c5311856 0xfe429b84eb8c02 0x11e43f98de71ec2) (w 0x2f8c27185331c1a 0x1941d68ccd078a 0x1d9439485b302f6 0x1b3c369877312f6))) (q (q (w 0x14ec25588ed0d9a 0x3e407181e104c6 0xdb410b8d130616 0x3e62d8817d0032) (w 0x31e20bdce611211 0x642ec80190166 0x646648b6f1992 0x10945a98a5e82fb)) (q (w 0x266427980410bfa 0xe841318621198e 0x4dc07c80e30ef6 0x5f607c817d0b4e) (w 0xe846c3837708a9 0x6ec13189090bb6 0x38c1b682170b4e 0x85e00c80f90ef6)))) (q (q (q (w 0x14b454f862706bd 0x4dc10b84e51332 0x169c2d2836d0bb6 0x38c3bd83a101f2) (w 0x3cfc183421782fa 0x176467886670c56 0x5f400c80f901c6 0x84c1b640f9842e)) (q (w 0x1ff207cc01901f2 0xaac00c417d981a 0x7f4707421382ea 0x84c31186470a66) (w 0x38c183817504c2 0x6ec00c836d19a6 0x3e44f240e381f2 0x179c27540e381c6))) (q (q (w 0x319a07cc3f90a6a 0x5d63fe89b70a9e 0x7f66628f550819 0x1ff2109c6211f95) (w 0x38c5294217923e 0xa9466042639a36 0x38c4c087e88557 0x1fa41018f1d0032)) (q (w 0x6600c826301c6 0x482071c3cb0d89 0x198c3fe426380ea 0x26604c87ee8617) (w 0x21644258cb110a9 0xdde48e884886db 0x1eba1d6c01917bd 0x643ce43c58032)))))))) (q (q (q (q (q (q (q (w 0x12ae5e9886488ab 0x1c2227acfe90fe1 0x3a6a284c019017a 0x21d2286c11700ca) (w 0x82c7f4452193c6 0x106c3fe420b8fe2 0x91e2f082468837 0x1ff211bc2370ff9)) (q (w 0x17ec3fe454f8c3a 0x16ae2fc87fc8b47 0x1ff22ebc5fd0ff9 0x178429e45db9206) (w 0x17762fb87fc8a7b 0xbf2181c0190605 0x178412242fd8032 0x10a62f08428848b))) (q (q (w 0x1492239c01908e5 0x18643fe45258032 0x17de30f87fc8bcf 0x18f22fcc0190c75) (w 0x10643fe45fb8032 0x109e2f084268833 0x1ff2215c5e10855 0x17d43fe44218842)) (q (w 0x173600c85cc8beb 0x19822e4c0190b91 0x642e545fd8032 0x149e00c85268b97) (w 0x197a291c0190a45 0x186c3fe46018032 0x90612087fc8c33 0xbfa11fc23f0ff9)))) (q (q (q (w 0x642e742ff8032 0x186e00c892c8b9f 0x298a30eca8b0ff9 0x1784530461f8bc2) (w 0x155e00c85568c43 0x1c22313cae50ff9 0x2a043fe46298032 0x18d679d87fc8c57)) (q (w 0x2fe231dcbbf0ff9 0x2ffc3fe463d8bc2 0x196e00c86e28c83 0x1ae231fc0190c7d) (w 0x644d4465d8032 0x198600c87708cbf 0x2be2331c0190ced 0x2ebc3fe46758032))) (q (q (w 0x19e64ba87fc8cef 0x179233dcb8f0ff9 0x326c3fe45e58032 0x1a0600c8c968cfb) (w 0x3122341c5e11865 0x31c43fe46878bc2 0x1a2e2f08c1c8d13 0x1ff235cc5e118bd)) (q (w 0x643e246c5973e 0xcc600c83308d9b 0x1ff2367c93d0ff9 0x345c3fe46d39a32) (w 0x1b8e2f08c468db3 0x1ff2374c01911a9 0x178469a46fb9a06 0x1c266c587fc8e03))))) (q (q (q (q (w 0x1ff2386c01911b9 0x64364474599fa 0x1d1e00c8d5a8d93 0x4b23a5c9b70ff9) (w 0x29fc3fe412d8032 0x1de600c89968ee3 0x1a8a3bfc9f50ff9 0x178473a46a38032)) (q (w 0x1e7674187fc8f2b 0x38b23c7c78f0ff9 0x30043fe47ab8bc2 0x1ece2f08cae8f5f) (w 0x1ff23decc670ff9 0x6446747c59a22 0x207e75887fc8f8f 0x1ff2419ceaf0ff9))) (q (q (w 0x2ac43fe48859d5a 0x22ce00c8e96915f 0x29321abc3570ff9 0x6452748cf8032) (w 0x22fe00c88be91a3 0x1ff246acf0d0ff9 0x3d1c3fe48d79e86 0x23d677987fc91bb)) (q (w 0x2a9a21bc019086d 0x6456049038032 0x244600c8a00921f 0x2b1a410c0191041) (w 0x6478349158032 0x143e00c850e923b 0x2b6a48fc0191789 0x6457749238032)))) (q (q (q (w 0x24ae00c8b1e924f 0x38ba3c3c0190f0d 0x64475492d8bc2 0x24de2f08c9091d7) (w 0x2cd249ec5e11cc1 0x178473c493f8032 0x254e00c8a14928b 0x1ff21c5c0190715)) (q (w 0x17840a74959a0a6 0x3ee2f080fa829f 0x1ff2227c019089d 0x30c3fe495d93f2) (w 0x20600c80808187 0x1ff24b0ca070ff9 0x6437a442f885e 0x19b600c866c8deb))) (q (q (w 0x2b2246cc5e111b1 0x178447c49758bc2 0x1cde2f0873691f3 0x1cb20eec01903b9) (w 0xccc3fe472d8bc2 0xde62f083788667 0x32722ffc5ff0ff9 0x1043fe49778032)) (q (w 0xbc600c82f08083 0x1ff245bc019116d 0x20743fe497f968e 0x257e4af87fc903b) (w 0xb323ccc7990ff9 0x5e43fe42cd8032 0xa6e2f0829a82f3 0x2f1a3bac5e10ee9)))))) (q (q (q (q (q (w 0x6461249978032 0x26a62f08f369343 0xd7a4d5c5e11861 0x1784501435f8bc2) (w 0x70600c81c0935b 0x60a3d6c0190f59 0x642f941838032 0x26de7b687fc8be7)) (q (w 0x1ff24e6cd6b0ff9 0x2adc3fe49cf939e 0x20ee00c883a93ab 0x31723e1c0190f85) (w 0x645b349e38032 0x251e00c894693cb 0x1ff24facbbb0ff9 0x6460c49f996c2))) (q (q (w 0x280e00c8d4c9403 0x34ca05bc019016d 0x646d94a078bc2 0x285e5c987fc942b) (w 0x18b2433c5e110cd 0x178465a462d8bc2 0x288668287fc943f 0x111a513c5e1194d)) (q (w 0x646d644478bc2 0x15662ac87fc945f 0x253a354c0190d51 0x1784289494f8032) (w 0x27fe00c89fe8a27 0x350a520cd2d0ff9 0x17844544a438bc2 0x293600c8d969153)))) (q (q (q (w 0x24023dfc0190f7d 0x331c3fe49018bc2 0x296e00c8e00949f 0x377a2bdc0190af5) (w 0x6439e4a618032 0x1f0600c87c08e7b 0x1ff2531c0191845 0x64701496d92da)) (q (w 0xcde19b87fc94d3 0x19c253bcdbd0ff9 0x640c446718032 0x29fe00c8a9c8313) (w 0x1ff21c4c3890ff9 0x33dc3fe46db8db6 0x26e600c89b89503 0x24e250ec0191439))) (q (q (w 0x646dd49398032 0x170600c85c09517 0x1ff22e2c0190b89 0x64617427984f2) (w 0x178e00c85e29523 0x5fa44dc0191135 0x385a0bfc5e10032 0x27a43fe4a9d8bc2)) (q (w 0x259e4b387fc93d3 0x3872552c0191b19 0x17844bc4aa78032 0x276e4ed87fc92f3) (w 0x152250dca1b0ff9 0x6430945498032 0x1c7e00c871e8c27 0x1ff2078c0f10ff9))))) (q (q (q (q (w 0x38f43fe423d847a 0x28fe00c8a3e9563 0x1e3219fc019067d 0x6449d478d8032) (w 0x89600c82249277 0x6d214bc2970ff9 0x641d741b58032 0xe4e1c987fc875f)) (q (w 0x1ff21ebc01907ad 0x17842dc43eb87d6 0x16362c687fc8b73 0xe8a0c9c0190325) (w 0x17840bd40198032 0x84e10987fc82f7 0x1f4a1d1c8b50d95 0x127442a45e19ee6))) (q (q (w 0x1b2e6ec8860893b 0x269a3fec2d30e79 0x2ed444e4ab780fa 0x2b1e1b58c109583) (w 0xb22564c9f31bd5 0x342a3a2c7451242 0x196c3d84acd9d4e 0x134466583c4959f)) (q (w 0x2adc0044ad988de 0x2b9620d8a0895b7 0x37143f28515113d 0x233c15e451590f6) (w 0x233e06d84d105b6 0x1aaa4d2c0e51349 0x3d9c0e046ab9b46 0x198c29b8ee495df)))) (q (q (q (w 0x222c240889295f3 0x2c3638688129607 0x1aa258ac70d10a5 0x1a941118f1f04ae) (w 0x386440c4b1f8cba 0x158c70f4b2b913a 0x173468785ca966b 0x2d3e6468f4c968f)) (q (w 0x20d24e2c1331389 0x20da5adc8531f86 0x363c2ab4b619f86 0x1e7c30b4b6390a2) (w 0x2d865b0886296cf 0x215442881a71095 0x2dbe114862896d3 0x18fa5c5c22914c5))) (q (q (w 0x102a5c7c5d70c06 0xf143a4892f0a22 0xe442db846a8817 0x36c4d04511822a) (w 0x12dc21f868a9727 0xc5c1cc810e973f 0x32dc4bd865e9743 0x17062e085f89747)) (q (w 0x14ba5d6c0e91c11 0xf747064baf9c16 0xf765d78ce909f2 0x14ba27cc0650b5d) (w 0x16be7928ccf1a92 0x2f74180891d1f05 0x120440c88690fc6 0x1da432d85570dfa))))))) (q (q (q (q (q (q (w 0x196c37e4baf8a32 0x2ed63cd88609767 0x14145da84810aad 0x1de46b48856976b) (w 0x1da45da881910d2 0x784107820d144a 0x13c42618131026a 0x9945a54bb589ca)) (q (w 0x1f6c1f785de9773 0x2a443cc80650ac2 0x21c44be88970cbe 0x1e66282826510c2) (w 0x1d941de81d50a95 0x130c18f865f1826 0x16d43f481430a0a 0x65c2ab41d58b4e))) (q (q (w 0x49c2ab41978902 0x65c0ea881310c6 0x14143f487990902 0x16d42d887ff1772) (w 0x169c3f98bb50b66 0x260c27284f10986 0x177c41487c4832f 0xd5c41980dd0152)) (q (w 0x2bfc0cb841b152e 0x4c409a82651306 0x169c33584ed0b4e 0x2a9a0cbc5a70dba) (w 0x6cc32987d3050e 0xf242ef820f144a 0x4c409a86a3077a 0x6ce32e87070afa)))) (q (q (q (w 0x169c2ef8f8914fd 0x19441041d58afa 0x78410087e906af 0x1fa414389108403) (w 0x37b43ed85b50ca6 0x1dec0d9886103aa 0x13944c1857d09d2 0x197438385a70986)) (q (w 0x20a60cb893d0a0a 0x20a423c85250fed 0x196c3a884c309ca 0x20a60cb893d0a0a) (w 0x20a21f7c3ef18dd 0x260c2be83ef0ed2 0x24f427884e50b4e 0x1e542d3866b032e))) (q (q (w 0x4a44344197832e 0x15f6240863e8253 0x12043ed8201112d 0x16cc2d8863f1506) (w 0x1fcc10685050252 0x8062d386670c06 0xc5c2d985b10f31 0x1fa42d386670bee)) (q (w 0x1414094857d041b 0x1fcc10083090b6a 0x19ac27f86670c06 0x27743b487950b4e) (w 0x3ba476e819c8253 0x160a02ac0550372 0x6762818b2107d2 0x83c2d385b500a9))))) (q (q (q (q (w 0x199c2fb820f033a 0x4c42d381970cd6 0x18fa02ac7950252 0x1ffc544853308f2) (w 0x17dc4ee850500aa 0x1e542d386670c06 0x19ac2d9804080ab 0x1542d387950253)) (q (w 0x277451e4055832e 0x271c662405580aa 0x176404c419d9e12 0x15602a819d00aa) (w 0x6762d384fb0cd5 0x169c0ea81b310c1 0x1545f7877b0bb2 0x130c0ce85d90a0a))) (q (q (w 0x18f43f941b39cde 0x225c0da875f0632 0x198c35187271116 0x13f426185a70dba) (w 0x6cc1de85b10ef6 0x17642828055032e 0x620d9ce6f033a 0x39bc26181b308f2)) (q (w 0x1542ec8505033a 0x67620286a88033 0x6ce42b89551149 0x1fca0dcc0190f29) (w 0xef40948527041a 0x17ec53f85610bbe 0x1ea43a887ef051e 0x1540cb865f0cb6)))) (q (q (q (w 0x19ac27f84fb0986 0x169c0dc86670c06 0x1fca094c5b50a0a 0x21e402085611f4e) (w 0xb920eac5b307de 0x7ac48e828912aa 0x7544f187e31222 0x197c38386d50eca)) (q (w 0x21a44528e110cba 0x19542da87e90252 0x1540cb819f04ca 0x19ac1c4801901fe) (w 0x16c428285a70372 0x17645a5401993ba 0x2ebc430412984ca 0x224a0dcc5050382))) (q (q (w 0x2b0440c42019656 0x212a106c6a31276 0xfa642d880b0ffa 0x185a1f7c7c30fcd) (w 0x1a6c3cf876f161e 0x13fe144828d1236 0x1fa40a181e71ea1 0x67c2df81c10b6a)) (q (w 0x13fc282865f0eca 0x199c30185eb043e 0x169c0cf86550b7e 0x197c502876500aa) (w 0x18c429b81290a0a 0x397c0c089ac8afb 0x217c42485370ef6 0x1ddc09a82650afa)))))) (q (q (q (q (q (w 0x65c09485050cc6 0x24aa2bec7950ff2 0x594409886305a6 0x199c3018d548bef) (w 0x197c50285f70b4e 0x141400c857d0452 0x1b922bec1970252 0x27b442f45f79316)) (q (w 0x1d7e5f3888a8c7b 0x15f23b4c0db1125 0x1da440c457d8b62 0x1dee5d787f28ed3) (w 0x22940ea844f0fc5 0x141432f876510d2 0x177c53f87ee83ab 0x1ea40ea85fb0ac2))) (q (q (w 0x141402a81970cbe 0x16c42da87e90c06 0x199c2258a8912b6 0x15f42d386dd0cd6) (w 0x1b740948a3d0252 0x1dea0eac5a70afa 0x14140cf85b30082 0x262c0f0837f0986)) (q (w 0x160c094820f04ca 0x199c2258503072a 0x65c0ea8b210262 0x169c36e80190cd6) (w 0x6e43f9477b8afa 0x83c3bd85b30082 0xdfc1ca858303c2 0x112c0ea8b210a06)))) (q (q (q (w 0x19ac33386dd0986 0x15400c81290afa 0x4c40cf85a7032e 0x9bc009826c8033) (w 0x1562408b268027 0x18a2094c0bd0235 0x3a643fa89a1031e 0xa1c3f682290166)) (q (w 0x21e04388fa832f 0x2cc18381970fd5 0x130c3f980990e42 0x220cbc4f109f6) (w 0x36642148be9134e 0x67e0cb84f109fa 0x390402181092099 0x3664183819f01ca))) (q (q (w 0x42627d8099032e 0x181c25383670fe1 0x18fc3a480bf0182 0x65e20283c51746) (w 0x23469f80450231 0x1dc0cb419f970a 0xd142828265033e 0x14cc23c86311c86)) (q (w 0x3c8c7b387ff06c2 0x1fcc55080990a66 0x3544d0419784ca 0x6e67238b84833f) (w 0x246d4819f1975 0x40fc0dc806d00ea 0xf9c3f981970fd6 0x2a8404c855306c2))))) (q (q (q (q (w 0x256c3fa8553153e 0x139427b87ef1542 0x424261809909e6 0xec45c987ec832f) (w 0x76c03187e70fe6 0x1fac08484c30fea 0x67e27281970166 0x2f46288cd72009)) (q (w 0xa1c09b8629054a 0xc241838bfb0422 0x8a40598e990fee 0x33ec17483b10fda) (w 0x67c05987eb0986 0x1fda0dcc1970212 0x67c0dc81d5824a 0x49c40941098212))) (q (q (w 0x22120cfc89710c6 0x1b4c06e85ff0152 0x1b84202894883b7 0x191c310420f86a6) (w 0x1c8c13486a884df 0x1ffc2028ba30c0a 0xa963f587f51002 0x2e221a9c4c31245)) (q (w 0x3d5c44e437f83d6 0x112e14782fe872b 0xc12279c7b91001 0x2ecc17e430584b6) (w 0x27ac549886a89fb 0x134626886448a07 0x24ac4d086590d51 0x29f2282c229080a)))) (q (q (q (w 0x165c57c457d959e 0x169e261866e8b07 0x1f1a303c4790bf1 0x12045a046218436) (w 0x34454e46d3851e 0x13242cb875881a3 0x1dee0558a128e43 0xe8450b83790855)) (q (w 0x1bc1ed83ba86f3 0x215449c884880df 0x1e6647f83c48f2b 0x9120b8c1710601) (w 0xb241638199026a 0x1ff642688b08f53 0x140e28189eb1091 0x9cc755848112f9))) (q (q (w 0x1cec3758463130a 0x19ec1e2865d0436 0x16dc55f87e90a76 0x1fcc1d086730b76) (w 0x120c1be48298626 0x10fc56e44838776 0x11a4299483392de 0x12bc241484d9066)) (q (w 0x2bca241c3bb0a5a 0x120c679843f095e 0xc03f80290776 0x20cc055884d0de6) (w 0x26cc5e683ba8907 0x14cc67985b708d6 0x120c06780cb0156 0x264365446b9066))))))))) (q (q (q (q (q (q (q (q (w 0x110c55f86690102 0x2e742128d790626 0x2ac1bc85b71a46 0x33c06580b308d6) (w 0x233403d85bb0fd2 0x10941898b4886f3 0xde2241c0ab173a 0x33460343798b66)) (q (w 0xc541ba8424895f 0x12d625a811c86eb 0x34fc1ba807f06fa 0x20ce1bc80ab01a6) (w 0x275a100c20110ad 0x1f3c41e88050996 0x327a426c83f1086 0x12be41984af00f6))) (q (q (w 0x214444c81ef12a9 0x1b5441f87db112e 0xf6c419c65d0d46 0x301c01483bb077a) (w 0x1104261837908d6 0x1fa42d985b7097a 0x12bc2dd83a10ce6 0x314433687f691ff)) (q (w 0x31dc45c835b0c96 0x17d43f980290776 0x1ea4163841b02f2 0x11ac05580bd11fe) (w 0xde425785bb097a 0xc1bc86f28cdb 0x8942c747a98cda 0x25f444c8ae30a9a)))) (q (q (q (w 0x1d943b98cbd112e 0x197c33081810d46 0x106c1dd82c9077a 0x130c23587a908da) (w 0x16ec3f485b3097a 0x12bc2db83a10ce6 0xef441947a986f2 0x19cc23683bb00de)) (q (w 0x130c257846b0742 0x1ea406983790882 0x16cc3f4866d0006 0xde405585bb0b6e) (w 0x2ac50984af097a 0x1bc07a8c0680df 0x2bf4546889e8cdb 0x1fec3e488d503de))) (q (q (w 0x1cec3c2846318a2 0x10641ed83c50cb6 0xef41fc83a10ce6 0x187c1898abe8f53) (w 0x11e462887a9084e 0x1fcc1e2873b08c6 0x16dc3f4866d019a 0x19cc2dd85b30776)) (q (w 0x2ac1fc80bd0742 0x12c408a84af08d6 0x3d452e806f01d2 0x1bca037c0ab00de) (w 0x4561bc802908da 0x19cc3518e4113f5 0x20fa213c07b0742 0x1734430878912d6))))) (q (q (q (q (w 0x25f444c85f1154a 0x196c34f8785084e 0xe8433987e90cbe 0x262c3c48b56884f) (w 0xa1c10d8175113a 0x25f444c827104e6 0x1a7c3f4883f112e 0x19ec1ed41758cbe)) (q (w 0x18a4138821b022e 0x14ec0f081ef1666 0xe84339865f0d3e 0x19b653385cc83df) (w 0x196c3c283bd03de 0x27ca0f7c3a10ce6 0x19b40f688b51dd2 0x196c3c287e903de))) (q (q (w 0x19cc1de86a30986 0x5d43f587fb0742 0xef421383a10ce6 0x16dc03d85b30776) (w 0x1bc25781150b76 0x5d605e846b06f2 0x7be21284431051 0x5d460380cd0b66)) (q (w 0x11ac05583f9017a 0x5d60378b9d06f2 0x11ac05e84271431 0xde42db842b0b76) (w 0x110428985b30cd2 0x2ac03781750852 0xef44b283ba884f 0x3342578115084e)))) (q (q (q (w 0x2ac03781750856 0x45603d8d2280df 0x1441be8a1906e9 0x14605583b7023a) (w 0xa41a183130849 0xeea014c0ab08da 0x16dc02880290ef6 0x11b43cc87f28053)) (q (w 0x19cc3bd83bb0632 0x1461fc80bd0742 0xa402883b70969 0x14608a80088053) (w 0x2d241ed41758156 0x11e462881d507be 0x3341fc87f308c6 0x2c641e2873b02ea))) (q (q (w 0x11ac05e83a10ce6 0xa41d985b30b6e 0x371c184417580de 0x197436a88971b0a) (w 0xba617481248687 0x2641d086730686 0xde43f5846b019a 0x4742dd87e90b6e)) (q (w 0x1be03780290766 0x16cc1fc842b03dd 0x1bc0728a1883df 0x4740ba8b9d03de) (w 0x11ac1bc80290766 0x102014c0bd0156 0x24fc3fb406f8852 0x19742868d088157)))))) (q (q (q (q (q (w 0x11bc1524175921e 0xa9606a89b883df 0x1cf445f843b1da1 0x34a21a1c9690afa) (w 0xdd609a829d1d0a 0x2d521bcc2d50895 0x11e41eb43b389d2 0xdd61ba8d5287bf)) (q (w 0x4102212c50b1609 0x10446a4427a07e 0x1106480885c8857 0x149a039c1ff00e5) (w 0x1c409041ff877e 0x11ae07b80cd08c7 0x1702236c3611709 0x1fac0a582910b42))) (q (q (w 0x272436880b305ae 0x20043fd80990c0a 0x1e9c3d887ed0fea 0x52e3ff85190cb6) (w 0x302a257cd992091 0x2fca222c471088a 0x12d60d481ed03ce 0x7da274caf1153d)) (q (w 0x142e2ab86e90996 0x210c455837910a9 0x34aa1bcc8ad10ca 0x14366d3865b0dfa) (w 0x144e43a87b51271 0x168617983591271 0x170603480670d19 0x60415882c510a9)))) (q (q (q (w 0x93467385c1039e 0x9b43cd821b0136 0x237c4558dd504e2 0x1a7c28985a11086) (w 0x143433189630cbe 0xef47a542f385e6 0x151c1a485f88b43 0x13944db466d8ad2)) (q (w 0x1fa2339c63511aa 0x180c2d146f39446 0x3f8c57e477b8436 0x12041ec478988de) (w 0xf1623783c487b3 0xd9a32ec46f0cb9 0x127439e436788f6 0x27a3d4c46f10ca))) (q (q (w 0x1a9430d82ff02ce 0x15c23dac46f0e0e 0x9ac23345718ede 0x21d23b7c46f0e1a) (w 0x1ebc15648298b02 0x11bc0e647af8e96 0x72e23781ca839b 0xc0a0e7c46f039d)) (q (w 0x11bc180430388de 0xbf623782fc8603 0xbfa138c46f04e1 0x11bc13642ff88de) (w 0x9ce237827284db 0x155a294c46f0a51 0x11bc37b455788de 0x20ce2378afa8def))))) (q (q (q (q (w 0x1d3a391c46f0e45 0x11bc314474f88de 0x196e237865a8c53 0x1d0231fc46f0c7d) (w 0x11bc5f6474188de 0x197e237865e916b 0x198a330c46f0cc1 0x11bc33a466388de)) (q (w 0x1b3623786cc8ceb 0x1ba247fc46f19c9 0x11bc4c946e988de 0x1c36237870c9223) (w 0x1a8a364c46f0d91 0x11bc47046a388de 0x247623789c891c3 0x22ca49ec46f13a1))) (q (q (w 0x11bc53548b388de 0x22fe23788be92cb 0x2af2481c46f1205 0x11bc487496b88de) (w 0x26162378b26921f 0x23aa4c9c46f1659 0x11bc4a948eb88de 0x269e2378b2292a7)) (q (w 0x2f824d9c46f2009 0x11bc0d349c788de 0x27262378b56834f 0x22da342c46f0d09) (w 0x11bc16648b788de 0x268623789a0859b 0x304a4e8c46f1805 0x11bc0e049dd88de)))) (q (q (q (w 0x1b9623786e48383 0x1b424f1c46f16f1 0x11bc0f946d188de 0x279623789e483e7) (w 0x251a4b4c46f12d1 0x11bc500494788de 0x2de23780b693d7 0x28ba4f6c46f15f9)) (q (w 0x11bc3544a0188de 0x253e237894e8d53 0x1efa509c46f1499 0x11bc19a47bf88de) (w 0x24062378900866b 0x296a176c46f05d9 0x11bc5304a2388de 0x1cf6237873c944b))) (q (q (w 0x19c2451c46f1145 0x11bc43b467188de 0x28762378a1c90ef 0x2a2a49cc46f1271) (w 0x11bc2e24a2f88de 0x28f62378a908b8b 0x314a0bfc46f02fd 0x11bc22a4a4d88de)) (q (w 0x1526237854888ab 0x1db238fc46f0e3d 0x11bc19f476d88de 0x296e2378cb0867f) (w 0xc8251fc46f147d 0x11bc112432188de 0xdb6237836c844b 0x14223c6c46f0f19))))))) (q (q (q (q (q (q (w 0x11bc0c9450988de 0x6d623781b48327 0x24ea1d1c46f0745 0x11bc1d6493b88de) (w 0x29762378b0c875b 0x2bba106c46f0419 0x11bc0ba4a6188de 0xfa623783e882eb)) (q (w 0x112a369c46f0da5 0x11bc02a444b88de 0x160e237858280ab 0x2dba3ccc46f0f31) (w 0x11bc5d14a6788de 0x29fe2378b6294d7 0x2baa541c46f16d1 0x11bc2054a8b88de))) (q (q (w 0x15f6237857c8817 0x2e3a548c46f15f1 0x11bc22c4a9388de 0x2a5e2378b1488b3) (w 0x5c2553c46f163d 0x11bc27e417188de 0x4e237801289fb 0x1e52282c46f0a09)) (q (w 0x11bc1a1479588de 0x110623784408687 0x17da0a5c46f0295 0x11bc28545f788de) (w 0xde623783788a17 0xbca289c46f0a25 0x11bc0ce42f388de 0x19743758270833b)))) (q (q (q (w 0x11be42187e911be 0x28a2137c26104dd 0x1bc6bc4a298166 0x1cb6396881c80df) (w 0x26521fdc3fb1e11 0x1c826481d8166 0x2af61168a62932b 0x1f3a560c503162d)) (q (w 0x20dc41a88470872 0x22e452a44399086 0x20fc4eb87ce9173 0x106c25d49d79086) (w 0x2b3e53b81da94ab 0x177629d85dd1781 0x2b760f580650395 0x2b8e70f88db0cc5))) (q (q (w 0x26bc3ce8a210501 0x116e05f845a8f3b 0x288607980e50a05 0xc2e06283370615) (w 0x200219bc44f0f91 0x128413f4aeb96a2 0x2bbe39d83c484ff 0x962578c36f1949)) (q (w 0xa4c30880b50442 0x1a4418786b7059e 0x13fa05ac1490d86 0x14dc16888db140a) (w 0x22fc331865f0382 0x1f220a4c79b16a2 0x24bc29183c917f6 0x26445a87fb078a))))) (q (q (q (q (w 0x20043fa84c90a32 0x3a5417b82b88443 0x197c32e869f0d4a 0x2f413942598452) (w 0x18461128a908a47 0x1a46171871f117d 0x1b0e18f8be50789 0x3b6238fccb31085)) (q (w 0x2a641288af386a2 0x1bf43a883010606 0x2be62a185ea8603 0xafa57dc4c30d09) (w 0x6ac1804ac7958e 0x1b422e6c5cf0b9a 0x4e40e646d18992 0x1dc657f877095fb))) (q (q (w 0x2c6468388e50981 0x23964de841b01d2 0x9d618382751a01 0x12344f441098212) (w 0x8a45e4862893d3 0x47c7208a18961b 0x2c3e37582729433 0x986130825b0bad)) (q (w 0x52a174c51905d1 0x3eea0a5c5bf1dba 0x1fa424381cd1042 0x82412487230bf6) (w 0xc24680828703c2 0x6ac0a587fb060e 0x358c302891d0da2 0x1fd43ff81091002)))) (q (q (q (w 0x197436a865b0f4e 0x2652084c0b30fd6 0x23640a5c0090092 0x146415a81091e36) (w 0xba450c805f1b32 0x3664350814a8213 0x52e1748f1b1432 0xc1a104c98f1419)) (q (w 0x313405d8057163a 0x10478d814b091a 0x82428c82b50212 0x15e1748d991432) (w 0x240218049021d 0x9d411084790d42 0x8243f8804100ae 0xba46cc8a190212))) (q (q (w 0x1fda02bc519056a 0x2b7c004410980c6 0xabc6908d850297 0x90c2744209964a) (w 0x50c3b142438aa6 0xcbc48a42b593c6 0xba632e86a50576 0xcbe4be8b0f0cb9)) (q (w 0x9c202bc0570211 0x25f44874109817a 0x2144574865c891b 0x11d4513847689d3) (w 0x15c031809888ef 0x1466281892a80af 0x23404881770065 0x2464fe83168067)))))) (q (q (q (q (q (w 0x299a006c00d1161 0x10a20bbc92b05ee 0x77c3f442f7815e 0x81610287e883bf) (w 0x11d2214c21b0c51 0x69c1d584790632 0x15c430885b1be6 0x17f2368c3c50e52)) (q (w 0x172c097851f034a 0x167c66c870f0b92 0x195c2e4451f8c1a 0x17e428f83d113ba) (w 0x1e143d382910516 0x198432d89531312 0x183c77e428b8902 0x11941a384728523))) (q (q (w 0x119626b8ecf17ba 0x1e8430a824f0c51 0x44386451f8e1e 0xfc4a3459f801e) (w 0x35744e7403d807a 0x86c07c403f91aa 0x3e60a18f6104e6 0x186a306cafb0aad)) (q (w 0x13c4408460f85a2 0x1c8e4f287f88caf 0x83a4e7c6d30ff5 0x1ba439d8cb9068e) (w 0x232a107c3c50aae 0x234c26983c314e2 0x155c374897b0e4e 0x9ea1a3c65f0cc6)))) (q (q (q (w 0x5f4184427b94d6 0x134e369888e82fb 0x2282465c6cd1ed1 0x2dea4f2c873034e) (w 0xa7c581887906d6 0x1c7c45449fd8902 0x1ba238fc661146a 0x1a6467148a987a2)) (q (w 0x151c20483fd06d2 0x379c5988b7b078e 0xf1439d8729063e 0xff629b865f0eca) (w 0x1e6234cc4071505 0xb541a148e391c6 0xa2e2b1828a8687 0x22ac45283c713d5))) (q (q (w 0x21e2506c8791126 0x23dc4214a198cea 0x23de41c8835100a 0x1c1c1b68a5b13a5) (w 0xd0c42149d38cba 0x21e2513c837106a 0x4a51acd671406 0x78c3da40138d82)) (q (w 0x2d440c5865d0d83 0x35840e64a6785aa 0x3dec4284a71839e 0x2bee0b0801295d3) (w 0x2c3e32e86c116a1 0xc061e383010b9d 0x1fca58acbf71b29 0x135c2934b1d8da6))))) (q (q (q (q (w 0x1e1418043bf877e 0xb3c0fa80128603 0x183c180401385a2 0x35451f44d78dfa) (w 0x183e14381c08a4f 0x28d65018a351155 0x29a2009c0130895 0xefc4618715090a)) (q (w 0x2c863b58952963f 0x180c2c785350b45 0x27fe0c389ff0b3a 0x111e27284470cd1) (w 0x3f445a882d50d81 0x2c8e32e8855115a 0x2c9e6ea828f0019 0x31b250eca1d1115))) (q (q (w 0x1fa2595c88b1d4e 0x3e040ff4a9d953a 0xb74097869b0e1e 0xb76068808083ff) (w 0x1e6c1478af70025 0x1bf445088410452 0x4e32f869f0cb6 0x2cb60c3859d0b1d)) (q (w 0xac42c78f49128d 0x1a6c3c187a30c2e 0x197c50282cf05a2 0x61c0d4858e8f07) (w 0x5a40b08ae28353 0x14dc39e81c10f06 0x11f430188e082c3 0x13ec2ca85990cde)))) (q (q (q (w 0x1f9c6ee87f3025e 0x163e3fd83390ff2 0x19be1c085990b91 0x177c29685610c0d) (w 0x33ac24287808c0f 0x1a8c2ab8381069a 0xf9c4638e428f03 0x195a1f9c4fb07e6)) (q (w 0x1e8c21b465789ca 0x11e434248e18d36 0x2b8e1b586c28d0b 0x212a181c1f50605) (w 0xa341814b419bfe 0x8d614e82348607 0x25a457385611909 0x316a5a4c2d51222))) (q (q (w 0x1a2401f4b4b8926 0xc4c249895e807f 0x124c416495f8622 0x53e151814e8927) (w 0x1d9a416c53b1399 0x1a2620d85e70d12 0x14dc0b081a909fd 0x1d9e17388a689ff)) (q (w 0x196c3c285cd117d 0x2d5e1fc8bd08b9b 0x52255fcb37157e 0x1e2c2f544ff89fe) (w 0x14bc1598ab28f17 0x2cde467880a8567 0x11ce239894303ed 0x26243a18941166d)))))))) (q (q (q (q (q (q (q (w 0x29d45598d4e966f 0x2da630186a896c7 0x2dbe1598f170819 0xfda5bcc3191351) (w 0x211a5c2c531118e 0x370c4218aad1462 0x78459982709463 0x1a025c4c9550286)) (q (w 0x121c4544b8f879a 0x15c14587f29153 0x88c16b88d08517 0x2abc2c1861085af) (w 0x2a5c2b3822b043e 0x214c0a18b5b04e6 0x197c3b2869f106a 0x213c347884a8b07))) (q (q (w 0x1f42557caef10a6 0x38e429884b01c6 0x11b6271846d1565 0x2bbe4378b3710f5) (w 0x214a59bc0d518fd 0xa1c13881430b6e 0x37bc32e86eb060e 0x31f25c9ccd7017a)) (q (w 0x251c2c885390346 0x3c000813b0076 0x2e240f088fb121e 0x298c10e82270612) (w 0x2f45c98b8b0316 0x1b541d08def19ae 0x1dcc32e86a50dd6 0x21659b80850cc2)))) (q (q (q (w 0x35408d89e7060d 0x279e3f681a39716 0x1fa459bc65d0dd6 0x8945254b898b76) (w 0x2e4e6fb811a844b 0x45c46f8ee7114d 0x2f2469741178286 0x17fc01487c491bf)) (q (w 0x17ca2ffc11d023e 0x16cc2ff805f056a 0x2cc29d85bb0fd2 0x2e24042865d0daa) (w 0x17c2ff40858b6e 0x1fa429d80b313c6 0x62c5e1890e856b 0x216477388548bff))) (q (q (w 0x38525cec84f0fa2 0x129415f4ba3810a 0x19743528223154e 0x291c06f8abc894b) (w 0x166c1b884a5025e 0x1dcc6e18a910b26 0x21040a2813d0cc2 0x280423c86a0827b)) (q (w 0x341c0668b25023e 0x31440d341458012 0x69a350c7f10b37 0x341c0044a018902) (w 0xdce1b98d82954f 0x143a0a2c9bd0289 0x22b255ecd0717f6 0xe542408473034e))))) (q (q (q (q (w 0x2b6a1caca351bc6 0x1fb40d187e91caa 0x47a239c65d0dd6 0x2c3405e830903b2) (w 0x373c23986990b7a 0x22a400b41d99746 0x14dc2b184c7098a 0x21cc437887510f2)) (q (w 0x2e4a00bc65f0eca 0x69c23c8009018e 0x2c32239c7fb156e 0x11cc5c188a9817a) (w 0x68c3f482ed002e 0x197437584510fda 0x287c1fe89e488e7 0x1a6450682290902))) (q (q (w 0x76423987f30e3e 0x2e8c32f8a050166 0x21e45398d5483b3 0x22a454343fd90e6) (w 0x1fa42f78ab707f2 0x21cc11481a30a6e 0x281432e86eb1096 0x244464144738cbe)) (q (w 0x1ce432583f90ac2 0x2c5460446998c62 0x1e7c34c86030d92 0xd1434a87110e5e) (w 0x11e421a8383157e 0x23f45418b411ace 0xf14497872910aa 0x19843b9865f140a)))) (q (q (q (w 0x3954004469988a2 0x2762388cab7137a 0x1cc41b942ab8556 0x11e438882ab1b06) (w 0xf1449781a71ace 0x68c3f487fb156e 0x197437584730d32 0x36e20eccba303b2)) (q (w 0x182c65642ab9302 0xaac43d83ed165a 0x17ac2f786030812 0x14dc09f81470fd2) (w 0x21cc11481a311be 0x281432e86eb1096 0x1fcc33087730cbe 0xdbc2cf88e2827f))) (q (q (w 0x359c23f845b11a6 0x2d0418f8b7b0d8e 0x1ca442988551506 0x2c32155c3c5125e) (w 0x69c1e38d6708b6 0x1fec1e2892f0e52 0x7643f9813f0556 0x894324413f9746)) (q (w 0x4fe09f87f683b3 0x197437581a30391 0x4fe09f82258fda 0x1bac3f681a314a5) (w 0x340209fc13f0cba 0x4fc0be82138426 0x3fc41c5880a8557 0x40ec448436f90f6)))))) (q (q (q (q (q (w 0x341c3f980091276 0x21ec7d7836f11ca 0x2e8c6e7884b10f2 0x299481d835286e7) (w 0xf14497841b028a 0x5a46208924828b 0x2f6c52d83bf01d2 0xa7c23d87fd1fde)) (q (w 0x24bc39d86e91276 0x130c32d8785078a 0x40ec5538ff486a7 0x28d41a98891078e) (w 0x373c1b981450fe6 0xf1432d892f0f62 0x51609f82ab1746 0x40ec4cf8fd711f5))) (q (q (w 0x2c64683805f0012 0x212c43d8faf06de 0x196c3d8865d0daa 0x14ec078842486a7) (w 0x27a447281db0836 0x34c08d40f18166 0x341c1b9c0e906df 0x27b2212c0b307db)) (q (w 0x3c46e784251ff6 0xaac09f8ba3028a 0x5161e0889081e3 0x21bc57784739516) (w 0x1a66330884b10f6 0x359c4fd83c1127d 0x1a643fd83c5125e 0xf1449783950fe6)))) (q (q (q (w 0x22b446788148d33 0x359c5a081f70d8f 0x24bc3a48d830d46 0x1ec432e86a5078a) (w 0xe7444841f78cb6 0xf144978f1b142a 0xaac5d180f10d32 0x50c2ff40f18fee)) (q (w 0x1f1234cc7e90557 0x1fc46288c0507f2 0x1fcc6e783c50e76 0x14ec2ec80b303b6) (w 0x293c68047118b62 0x1ff62ec80410e5f 0x31442ab84c30e5d 0x1c462ec87110ffa))) (q (q (w 0x143a1b9c0b306e5 0x2e8c55e8373087a 0x153c4ef43738fe6 0x24bc1b98ea90b46) (w 0x28a429d83c501ba 0x1fdc3888dcf0b62 0xdce5d1813f01e2 0x24fa21ecaef1095)) (q (w 0x1fdc1e2892f17f6 0x3c41b987f70e22 0x2cc3f5813f1746 0x4fe3a7834681e3) (w 0xd1e2cb84db0715 0x18021b9cbb70011 0x136c16d89a70dbe 0x273216dc65b0f62))))) (q (q (q (q (w 0x1fd21c5c74b1e56 0x136e40087e70bca 0x1f62287c7890fe1 0x153e3f287cb119e) (w 0x17ea36fcc050fe1 0x8a43028d2f15f2 0x197437581a28e23 0x1e265c482128e5f)) (q (w 0x19d2071c72f01c5 0x301423c852f0986 0x1c7c3f881d7080a 0x1cec22380630fe6) (w 0x2cc32f8765078a 0xf2c4f547898f12 0x22340b28dea8ffb 0x1e263c482129153))) (q (q (w 0x90c29785b90b19 0x1fd22c6ce9f0922 0x330a471c7ed1736 0x13dc4ad85ad06b6) (w 0x1fa44c0866111c6 0x180c059871f01c6 0x1fcc3f6822902fe 0x16340be844703fa)) (q (w 0x1f22071ccc519b6 0xd6e3fd85630e8e 0x215c45885e51125 0x2e34152811c89ef) (w 0x17cc155805f114e 0x1fa43f6830903c2 0x197436a85bb175a 0x352c1da42a58166)))) (q (q (q (w 0xdf45ae83b48b1b 0x16341ee898f15c2 0x2442152c2a50b76 0x24f43f1437d8796) (w 0xd6e1ad88ab1162 0xaac103c2070fd1 0x1fc418481e106b6 0xa9432d87850fda)) (q (w 0xdf43e842a58ff2 0x6d21adc8591096 0x21ec71888950796 0x16e4297437d8fca) (w 0x14ba1eec4911d3e 0x2d8a2c6c4910082 0x2e7a2d6ca75092e 0x14bc298849511ce))) (q (q (w 0x138c35c8f228b73 0x16b41ee85b91566 0x3c0408e43dd96de 0x191c2978b530236) (w 0x28a43e285a3060e 0x2cc0ed85bd1b9e 0xf762d683dd0a76 0x17c56985a117d5)) (q (w 0x215442c88fd0632 0xad446f8a9713c6 0x1e1432e86eb0daa 0x1fa433087730cb6) (w 0x233c40942b58b76 0x50c5088853114e 0x16ec6a587e9056a 0xf143a480b30b5e))))))) (q (q (q (q (q (q (w 0x196c3d8865d0d4a 0x3b1434c42b587ba 0xf2c1d344e38fda 0x1f441b586bb0a82) (w 0x2164427884b06b6 0x3c6c6f8435b90aa 0x22b2101c7e90406 0x2eac505437d86fa)) (q (w 0xaac1014541823a 0xf1439484e306b6 0xad41ee86610ee6 0x229c3db820286b7) (w 0x214c450888d10e6 0x1dcc1ee82b506b6 0xaac3f642b58cc2 0x28f21adc5b50fd2))) (q (q (w 0xf764278deb0eae 0x214a1adc35b0ff1 0xaac45443dd87ba 0x1fa43f9843d07ba) (w 0x16d420f86610e92 0x97c2618dd1078a 0x17641fd8f090b66 0x55e0ab87e887bb)) (q (w 0x20a03ec07d0fd1 0x6ec0cc40838376 0x1e603c87e88333 0x16f203ac0750fd1) (w 0x6ec10c441f8376 0x10f60dd87168433 0x2b420afc1bb02bd 0x6ec50744e38376)))) (q (q (q (w 0x16b60dd8c608b43 0x1c022dac1bb1595 0x295c3f445b98376 0x16f66c087e88b77) (w 0x32022ecce4b0fd1 0x393c3f445f38376 0x1aee0dd8b428d33 0x24da380c1bb1259)) (q (w 0x6ec4ae47178376 0x30e0dd80c28e8f 0x26fa3abc1bb1111 0x1afc3f447b78376) (w 0x92e12587e88d7f 0x1fa23e2cec50fd1 0x6ec81448899dc6 0x233e0dd8b389153))) (q (q (w 0x1fa205cc1bb0171 0x6ec48448df9252 0x23966a887e891c7 0x28ba473c1bb1445) (w 0x1cc43f449098376 0x6be0dd81ae8e63 0x5ea1dac1bb0769 0x368c3f4417b8376)) (q (w 0xc860dd83209223 0x108a131c2630fd1 0x6ec1d144238376 0x248649087e88747) (w 0x5c2355c6ab0fd1 0x1d143f441718376 0x249665187e88e8b 0x1fa2494c9a50fd1))))) (q (q (q (q (w 0x6ec237407380e6 0x6460dd819088df 0x1fa2496cd6f0fd1 0x6ec5a542dd85ba) (w 0x53e0a787e88377 0x1fa2068c0d10fd1 0x15c3f947e99caa 0x373c2128124926f)) (q (w 0x37bc3fb80570f8a 0x130c13a442581e2 0x28343e2889113ba 0x10946f787f7126e) (w 0x2aba13ac0f114a6 0x17c08f80bd161a 0x1fc438f83c70f4a 0x15c529827502fa))) (q (q (w 0x10941e287290fee 0x2cc0788def126e 0x2234145888e84eb 0x1f141be8891149a) (w 0x37bc21287f7141a 0x3c413a8a53126e 0xaac3fc42758406 0x1fc213ac7ed04ea)) (q (w 0xa2e62882218442 0x2342155c1c904e9 0x109616c89ff0436 0xaaa043c089010d) (w 0x82c47d4089966e 0x2242d882128417 0xa4431f47c584ea 0x7940f4856d1792)))) (q (q (q (w 0x2d041b689dd17ae 0x214442b885510b2 0x1f1432d8057080e 0x16dc07889370556) (w 0xfb20f2c2750b62 0x3c42db8dcf00ae 0x206a148c0b304ea 0x35452d89b90206)) (q (w 0x1fec4d9811d03c2 0x240388c510612 0x79415580572076 0x16c43e283530522) (w 0x3c413a85b71b9e 0xa4614880f1024a 0x227c44c84251219 0x16c40f28291113a))) (q (q (w 0x1e1413a80890a7e 0x19843b9865b0f62 0x472044c2ab0f8a 0x79602b811b1176) (w 0x15c3fb80850515 0x22607887c50112 0x9d42d889e702f9 0xaac044865d0dd6)) (q (w 0x21545a08bea81e3 0x1fea145c85110b2 0x1fc43e488011062 0x3c4042828b073a) (w 0x1e1413a85b11e36 0x22615580890cb6 0x1faa078cc511365 0x1e24044c0b30112)))))) (q (w 0xd6c152427586b6 0x160213ac2750112 0x9d2145c3cb00ca 0x1bac0d182918392) (w 0x84c0d1c7ed0cba 0x109c2750b62 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2877773149089082458118),(6,76171477058517706916503607),(9,4868347812305061599175295669592096),(11,337599989490938516192790246282498901917728),(12,139104395567159),(14,13423141001),(20,14161666199),(22,891813340661211182),(24,1121499123834839191),(25,7674746334312771190918),(30,6576889867),(31,9335174024612539981938),(32,995415378846400626),(35,1035928528602734689),(40,120410415972486),(42,4464621029226963460152),(43,1761313),(44,1139534413333717165),(45,99516339609744),(49,1843415),(53,136905573081177),(55,8154442781860782784658),(57,6383339152709354840110),(58,9731956782),(60,9597706286),(62,9597673518),(64,9150666050926625734753),(65,7600707155339020124207),(66,113812407009335),(67,11142198244529133592593),(68,15033966778),(72,968390482211733654),(76,15033958433),(79,6368958884011645846577117779017768),(85,106394770294026694112182304),(89,1581239),(90,38091735721478972322813673483535752210114934816774),(91,66194370657973198062354454),(92,8486430116044812189743),(97,8486520188037359353903),(104,7932937721840172687406),(110,1017933926738837618),(111,1824007880823758854),(113,626472924366146536767973965879),(117,842270998262947987),(118,6899906541816393212043),(120,74962256262186367516942428),(124,7261870192064704909931283600498710),(125,8080637777418975797363),(130,47189460052425859396275059923991371802),(131,66196621656182437750923407),(132,1396198901371297830),(133,120956816359563),(134,15101198425),(137,79172421034033),(138,14698537099),(139,3925274199448751257291472777364877342654390304),(146,85771571437601),(148,1261591),(150,2312447254231563089675803267825711),(151,222104838832168),(158,38218996562124560497616351366899646503),(159,309519467786268800557179781152),(162,8855446079908441464913),(164,284760062758908718442921459744),(165,84672194420870),(166,9298086840439994327101),(167,9187316318854703898670),(168,765704855117422638),(171,100616522227758),(172,127005875298350),(174,76472860102853946772422715),(175,1035920284480225327),(176,60150082125198666234369604512054181920),(177,1612345298024603689),(178,8486484144393913065499),(184,96722920654879799057440800),(186,69520835506133846121111594),(187,34759015656392787813941270),(188,842257801975742578),(189,76473450290566367670067247),(190,1139547611030102130),(191,8486484122404553154610),(193,1072075721242671580855396352014),(196,3800385095994014294027),(199,221207),(200,8855446040868395819055),(201,66499000275189672045895722),(203,1139532214645448737),(204,94569476735023),(206,522480784801194034),(207,8486511185786510819361),(209,1116998822943154231),(211,508960090113040416),(212,1630356945137705005),(215,62870452059533946307805231),(217,747790745615525802459376517167),(218,50033148420166),(220,1139532211491332129),(221,75264192600716640523984943),(224,35737886392352),(226,4169401059854355226653),(227,11142342363015744405542),(228,1892398),(229,1360113478899417102),(230,1360113478899384334),(231,1360112928808026126),(232,118209782366265),(233,911196411547415071451825831983),(234,123155772473377),(235,7261716725888061932480330596040783),(236,492788352769633818275577329617599933530150),(237,8338914727845095194738),(238,1117019163707097185),(239,792727004046802990),(242,100065894088737),(247,76171477202666979987226711),(249,11806461178465904492561),(251,5111761497233135994677616368541728),(253,33851841631294956146851856),(254,139104932864145),(255,479133691218048271657400916156215307010077),(256,856729468851422489244722987090),(257,16711688238),(258,98967925956654),(259,106114751537198),(260,1008924526581522528),(261,747778050529320284139215519791),(262,614085967374930066595136536608),(263,284757040223115862520848039968),(265,1139547058120114231),(267,1139547609016713330),(268,8855234387083904811055),(272,9298140911124588724257),(274,1040437629277855799),(279,36272091640008663909163026),(280,34456525915544702910005266),(282,1121514516997644435),(283,100617462112370),(284,8486470663288825004182),(286,8338910223695779127410),(287,100617327632498),(288,102816350888050),(289,139103322169489),(290,819754100241612915),(291,837768498751094899),(293,968374535534501934),(297,309514329630138468605683433504),(300,34759015656392788417978390),(303,136905372737755),(304,115461137539186),(305,84672462856238),(310,1396146674501828646),(311,134704738541683),(312,1396146674501730326),(313,1396146124410372118),(314,1117019164378611767),(316,75264155635162102235725938),(317,846820508149536170096974290966),(318,824256598410469415),(319,76171477238696330990502002),(325,12322933998028954394641),(328,1116998822942662702),(331,72846267147486191104483442),(333,9298276019114752237646),(335,9150666047630171045977),(336,139103322202320),(345,123709756735633),(346,623997044287575776218175717431),(348,1414163272303001642),(349,1414163272303001626),(350,1414163272302936090),(351,1414162721943142426),(353,9298140883638609731611),(358,50583642456090),(363,563013179299766319),(365,75262421235833074935398429),(366,5030631862445638813233886274527278),(370,37478951172067865624117276),(371,562985691509047338),(372,18136064257743956060880902),(373,34155991687204313848209440),(374,1080977166776893472),(375,1072111691360620170398830813226),(376,463901001343385614),(377,614090803521155609590000640032),(379,981901281160552563),(382,1441187618913452080),(383,1441187618913452064),(384,68457675951880885720917222853313921056),(385,11806425149669825126432),(386,106115020251312),(389,1035946124077326450),(390,1139542662220849297),(391,216059672625224),(400,594278926746589188017246036010),(401,12322888955985366491143),(404,98531328466168114862940166),(405,827042477460455760500823244872),(406,1013428127551529110),(407,569520124632220564321810636822),(408,3383355),(409,968376736503914610),(410,74962256262181963698995232),(411,648554084227735584),(412,15101255872),(415,436899197003243549),(417,37783359595007336291721248),(419,14020088508101597552669),(426,1228827),(427,3800385093794521276433),(428,136352328237113),(430,6494010598407284031622),(431,626465670036393533157133615219),(433,15637487750),(435,1967619063543171546052846694842374),(439,963870386151374982),(441,972895730904744074),(442,1121499123834781831),(443,623994323392716799525843599424),(444,6490995069910590485377454237941792),(446,623994323835492708184163844183),(447,292766414526455825),(448,199018181959757),(449,199018182058061),(452,139102516387954),(453,76473745587089785239273586),(456,8154397743114857177230),(457,9335174024612942643314),(458,58491143595847221928563082456961048608),(459,139102986576077),(462,136902151143569),(465,91280983579209279060885518),(467,1504246261309063238),(468,1504246261309063182),(469,1504246261309030414),(470,11806425149670160793647),(471,1035927973074952206),(472,16980123835),(473,9335174018015067472072),(474,1117024661936406575),(476,120960977576075),(479,12987070831176561827872),(480,14429692049),(482,428),(491,7708108006276379231926934898696224),(492,12987052816778589241376),(493,116562259992721),(494,75264524637605816436211767),(495,7708108006273021775885082789634080),(496,936862531476611143),(498,139104395993307),(499,123709286916241),(500,62266764097633004798017568),(501,8302030246898474532978),(503,11806618804454070616096),(505,9335169517713907490961),(506,139104395993293),(509,136905372737693),(510,916151800548438126795007049778),(511,14429913271),(512,123709823811729),(513,1139547061543108801),(515,9150593984536695742522),(517,299616249703458678612812840966),(518,136904298954897),(519,34457669766817254566592539),(520,56831271426894235342291427456484769871),(521,76473450434699150415782092),(522,109412398879118454166347855),(523,972895731307700371),(524,120410819158130),(525,120410953375858),(526,8486488680436113793171),(527,131956832059439),(528,120410684416114),(529,7896134311184134438959),(531,100615851229329),(532,98410049232918),(533,9335174017465445892210),(535,1017933924591100018),(539,931043344219167655751412285492),(540,5111761489374380279398581630582816),(542,911181902666588675438723858479),(544,65894353303307921782210586),(546,9150593988386933588118),(547,139103322202227),(549,11806461178467179749408),(550,968374537145081902),(551,292764765259038737),(553,113809789468807),(554,62129386946608),(556,1360119526213337102),(557,6774564996098088503714114320130071),(558,118211392782471),(560,1540279456911474758),(561,84672462856327),(562,8276094731445308140653526317793302),(563,1540278906820018198),(565,986406528444670087),(566,4564089396515685431133068344803466),(567,72544035498868365467181078),(569,4868332967001364322089049076228128),(571,8043748798918967836787),(574,1824024375511933004),(577,75264487744113822135902359),(580,4427619445341766123592),(581,14429905050),(582,69521499588894111385903146),(583,1139534415481421978),(585,9298280541962410467443),(588,9187577550176570228920),(590,8855301948774091194429),(592,9298276030114432434290),(594,34759974959144415114158122),(595,1558296054712647754),(596,1558296054712647706),(597,886437612163876186140134916160),(598,1558295504352788506),(599,118209782194321),(601,102816619495563),(602,37480722140570882396266543),(607,990912328102002771),(616,104576695600647841765367834),(617,4868318083307114444611828096360480),(619,68457675951880885720917222854052151328),(621,940939013525975979599879626811),(623,307037240588872627375456190492),(625,1080970025588883503),(628,8264979067332349779982),(629,124258908258418),(631,138542827675707),(633,14020660469653528346684),(634,113259361722383),(635,63145348291008883589319002928257589277),(636,27506014231101416629723153),(638,35738154893360),(639,4126130650080934927385411144789209060890566688),(640,16711688337),(641,1135012671697158205),(642,37783175023969513712836634),(643,12987016787981636993041),(644,83016886444082),(645,72543592885088743304986653),(646,614090802119094909275252056096),(647,9298086840444423774240),(648,8154438276061863305367),(649,5030631855191235327246594361122848),(650,827020116834392988270629715982),(651,100949106403997718168084494),(652,623979815102064580937245974554),(655,2515308503279485165888258095636502),(656,8855364976076176875535),(657,1396198901304148006),(658,1585320401323098144),(659,46848273857044879218393120),(660,562985690770702365),(670,1859699),(672,8043744292572977397902),(676,4611978784842451386415),(679,7708172398804795224882215848992784),(680,139103322177693),(681,139103322177681),(682,1121523315305283751),(683,53332488683552),(684,102816619323506),(685,8486466157489234174016),(696,15053047625036465766440),(697,16711688363),(701,409863304178384925),(702,68727060791356),(704,1504252308690165774),(705,4665414777544866411527301457371158),(706,72544146400066922349740170),(707,108203325476541837037101126),(709,76473745654655874479030445),(710,9187491978484712587378),(711,4103681522166464032654963750690644457295249436),(717,74961665921284479885369376),(719,63228830932999),(720,1035943925054070831),(721,134155586650226),(723,139104597409885),(724,1085495067303846033),(725,134155586912370),(726,569508639874070957905364803631),(727,136904298848413),(730,8486326530504804843567),(732,569508639874070957905968783407),(733,9799065646),(734,833259400894464046),(736,1751943688910684175),(738,37783101264017565820608544),(740,1657386792527921232),(741,1657386792527921200),(742,2434168957718266375670546225823776),(743,1657386792259289136),(747,134154512908402),(748,828762946549137454),(749,842271545871089778),(750,8375790184001348624498),(752,9150449851753615007760),(753,309521281765190434673444421680),(754,940939013525403965817992208413),(755,139104933027954),(758,108203325485551235315195983),(760,1135039062525976672),(761,9187564044321865908271),(762,134704335839346),(763,6490985159134950370192605347315744),(764,1693419988130267224),(765,1693419988130267192),(766,1711436585126035516),(767,106106831888422),(768,1711436585662906428),(771,7626782769406889015699237510258804),(774,76469022639588679740751904),(775,101709188038688),(776,37480943623100255049170982),(777,2535598340524442603861469882122289),(779,921139219441970303187357696050),(780,136905641074802),(781,11806208974139200765984),(782,986406529451376754),(783,1103499570611110003),(784,98410317701146),(786,139104932987061),(787,1017928977057505394),(788,30790016974870),(789,842273746773524594),(790,9298280537012527595635),(794,139103322153074),(796,4132543599405718667321),(797,9187491979034468393074),(798,8043645193032022056987),(799,66528238829624),(800,1139534964968824946),(802,12765664863547799822362),(804,1630362445313171503),(808,1121530463204868153),(811,1139532216457232412),(813,413),(814,432),(815,420),(816,416),(817,424),(822,113652235457531251960594505),(823,13578434003444725203021),(824,34156139261156903793131568),(825,9335174021864163557490),(826,50583642456143),(827,101167351881842),(828,124259646742642),(829,124259109585010),(830,1121520566459342962),(831,563009333223759931),(832,7707625170669437038695704552898632),(833,66499000716595771708375155),(834,9335043412520186945592),(835,1040433780785995891),(836,76473745654661923806494834),(837,8117553798412569755763),(838,213856219643910),(839,103367400792108542871592982),(840,4612122903327518466074),(841,213308745809960),(842,213310893555784),(843,103367622153040725921095702),(844,10067517486),(845,224853617901608),(846,104581381537576550012780570),(847,3449143),(848,74961665921335608249950240),(849,53332488618016),(850,3547451),(851,28724166703),(852,63779392602162),(853,968358592347521070),(854,3186971),(855,3514653),(858,218256548134952),(859,216057524879400),(860,1135044009322422387),(861,8486331036855090610223),(862,3187043),(863,10335903790),(864,71946777627503729082699564317621436448),(865,463918595677175822),(866,9003029041347177382002),(867,7708172398804795323961405503922235),(868,63779392733266),(869,623994323614014674710999457824),(870,4243215057748501389391),(871,124259378307186),(872,4868332967001364479728781003063310),(873,36574175444400187866800160),(874,3547439),(875,9335174029561080512725),(876,1017933926738862194),(877,76473745564587181741637746),(878,139104932954226),(879,12618608887587232473170),(880,3187015),(881,6863013045421294633075),(882,792349332072929274772731658272),(883,131945757810735),(884,53332220182560),(885,3547447),(886,114852565094406981922807837),(887,3350841),(888,126447528566823),(889,14429937710),(890,1059731987518848873676346228762),(891,29319845722916825407553568),(892,74962256266689967145156752),(893,1121520564580032626),(895,3383643),(896,569508639911113083534466506799),(899,3547457),(900,75263971167721363864731762),(901,3099395317538511470598),(902,63228831383590),(903,222656742391880),(904,62481221061005004897964556338986418231),(905,11806479192865622130736),(906,224306009833544),(907,569516196250901509625036562479),(910,269898132273184108093777444874),(911,594280740135354661853543161968),(912,309519165554827403299781992480),(913,1035876298645954582),(914,1657393389933232208),(915,3481935),(916,3514703),(918,986391135013396614),(919,869257953960976431),(920,10537230382),(921,1139543211977154769),(922,3383639),(923,569518312461471699435135221875),(924,75264635318065312367788238),(925,3514711),(926,35738154893344),(927,13577312604388663763017),(928,37783396497502685851615297),(929,3416411),(930,842257801707143214),(931,69520134534365949092315183),(932,3514715),(933,1139547610090455154),(934,7600923335265207566369),(935,563003285842886688),(937,13355960679953819361322),(939,8486470650642897723439),(940,279807093454708262015361998880),(941,12618554794363857715222),(943,8265123215508995792923),(945,8855473062466562695215),(946,3449191),(947,76170812597398444479758378),(948,9150566931048664883227),(949,33853797224871843798065196),(950,4612194978516896579613),(951,846785747288935166056197447731),(952,9298276038360434098290),(953,3416427),(954,837770147146031219),(955,3481963),(956,292766414593589277),(957,124252666609715),(959,1099002568590942322),(960,60150082127673639507872689243977777184),(961,60150082125198666234347086514051571752),(963,517289347822221691217685756747445082325021),(965,13651730146204790308914),(966,123617277250556755811041312),(967,1099002566443196530),(969,9335137989768207024334),(970,72542633564303475236790304),(971,13624361099),(972,47834259308566),(973,544971292731113504),(974,102816686727282),(978,100953792421997814362005518),(980,72542633564357355064721440),(981,74053569468954403721560179),(982,1072111387911702669827462397966),(983,76472896883739457244954738),(985,9335169525958097338483),(986,8782565628357388804040473824280608),(987,126456119320623),(988,14020088512500852293692),(989,127005942538378),(990,1139547610493157490),(991,65894057930196371574030368),(992,13577312604387052888081),(993,11806208973589243494429),(995,32989308665882),(998,1837517581872365639),(1008,8523364151434700570771),(1012,14697979950),(1022,4169428081453596008465),(1025,1035941170838724683),(1035,139102986346675),(1038,1116998823010779309),(1039,1049459124130234482),(1040,463901001410535438),(1041,13651108585133172252722),(1042,1228815),(1043,9298239982621621100591),(1044,100954161302780018669781006),(1045,1139547610023633080),(1046,1139547610359152754),(1047,8265006121920630620221),(1049,563003285842837578),(1053,517946396431958042),(1062,7140002459412134470337658932871200),(1075,916145150349553536621353631794),(1083,960732746783178471124440047654),(1090,986406526230118514),(1091,13893034119),(1092,10335952942),(1096,1080987069696835665),(1101,36574175444396339576037408),(1105,11437373171306787553299),(1108,1035937326977835055),(1111,134152969150578),(1113,409871001766641678),(1114,508960090381549647),(1115,11807033199941621514272),(1116,8080651302515938771098),(1118,9150621011627119288416),(1119,35738154827808),(1120,3383599),(1121,12987052816778052313120),(1122,113643491678320666228826199),(1123,15101296841),(1124,1532058),(1125,4421921855087796122036992874258511),(1126,12282159242),(1127,8486470661088258187311),(1128,32989308665903),(1129,1504253408134668358),(1130,139104932823154),(1131,1139547607271710834),(1132,981902925864427635),(1133,3481959),(1134,1139534962821079154),(1135,13892796462),(1136,7626493056676983223108830841110568),(1137,102816283983919),(1138,986391135013363758),(1139,8855085709465080946720),(1140,85766269542459),(1141,508963937799495697),(1142,11142297321521979711530),(1143,37783101187438229072502798),(1144,11806425149669892284448),(1145,8855419025868775497821),(1146,8338910223695174844530),(1147,4868288392394352407973953504985120),(1148,8043748803866770071667),(1149,1360119526280519694),(1150,1035930176594927674),(1151,11806479223652350337056),(1152,65894058092310014569480218),(1153,63228831416362),(1154,118209782169742),(1155,11437526296992653131814),(1156,8855085709464812511264),(1157,9150512881256066572303),(1159,26391433527334),(1160,118207835856942),(1161,1040450275608158358),(1162,32989308600346),(1163,139104596893867),(1164,2629947),(1165,220455571390504),(1166,563016481593065532),(1167,4243215055548873891887),(1168,842267148361449518),(1169,12987435648586110173216),(1170,12550496302),(1171,12987588805058301231136),(1172,86321730248750),(1173,517946946456313882),(1174,10067435566),(1175,3514721),(1176,279803768576604373966018437152),(1177,1823996883291488266),(1178,111225640025575109828288529),(1179,704545),(1180,508942495779250208),(1181,544988887064903712),(1182,563012081130274833),(1183,106394770266998495117058080),(1184,3416379),(1185,12987070831177367224352),(1186,916151800548483175985420566578),(1187,6577274922),(1188,846849518089030855946956030024),(1189,1139534415481356442),(1190,10537361542),(1191,4169428079254035374094),(1192,3099395317540793450536),(1193,66527433523256),(1194,11142297323721472737327),(1195,139103322177743),(1196,986406525961592946),(1197,139103322218696),(1199,9187519000632232583282),(1200,1017931725567844466),(1201,3481903),(1202,68727060693040),(1203,986407080079573106),(1204,68727262289980),(1205,563003285909995552),(1206,1139547609419292786),(1207,123709286916303),(1208,120406926311558),(1209,14698111110),(1210,7785363769252576936051),(1211,29319845682389375690997777),(1212,950359589014364275),(1213,3449175),(1214,8486511180284925698087),(1215,990912328840626290),(1217,139103053766856),(1218,544997684231733304),(1219,11806425149670160719904),(1220,3416445),(1221,9150593972441799458873),(1222,4427475312559356477480),(1224,13893066891),(1225,68727262290012),(1226,98966583853195),(1227,12986944727088460570656),(1228,139104597319899),(1229,120409073827982),(1230,118209782104198),(1232,517964540790104090),(1233,12550627462),(1235,563003285641101341),(1236,1044962120431878259),(1237,66196584758190690435940467),(1238,842273197957398643),(1239,102816619585650),(1240,7600923335263932358715),(1242,15435980899),(1243,76473745587107379573063794),(1244,32989308641306),(1245,842273747645841542),(1248,3383631),(1249,14698340499),(1250,9335174029561080242357),(1251,34155991687204313848217632),(1252,544997684231667760),(1253,9335174030110500782264),(1254,1139547610090717298),(1255,72540013725840585167134752),(1256,6125540257300004097690147737665578),(1257,41875550155619057885041652700256010272),(1258,1013430877135446130),(1259,871582331471045670604538036256),(1261,76171477238713925323776114),(1264,12349530247),(1265,91282754655808581957632014),(1266,72544035606949261717733408),(1269,463920795237351503),(1271,8486340029205837258813),(1272,12765664862997775507482),(1273,8043645193034236928064),(1274,102816619380850),(1275,3481969),(1276,132503701987442),(1277,1135030266030686301),(1278,454658453142576087487482548917198444503127),(1280,4464621025927757422624),(1281,12987052816778924843040),(1282,3449203),(1283,8855504620655008465011),(1284,986403780940742794),(1285,117660697346182),(1286,614090803521209665983360016471),(1288,8486484158686758821927),(1289,8486484176278274039822),(1290,12987642854850899345440),(1291,102816619053134),(1292,9150512868060048351314),(1293,1139534414810308722),(1294,8265123242996786757658),(1295,916145150349553544317935140914),(1296,1135012669616644157),(1298,508942496047562769),(1299,4868253730073252277711920242802720),(1301,1918659564040838266886),(1302,1918673076490464280582),(1304,5111761500859175565721614462402607),(1305,1859630),(1307,13651153631026661179442),(1308,13355929148158552530991),(1309,2580783),(1310,3800421135786149535758),(1311,19647258443765338347929626),(1312,896319142465953906),(1313,8080637785666051260531),(1314,120960977617083),(1315,31131758528153741401669642),(1316,106389641527147222668673053),(1317,13208332681418425950255),(1319,139102986346610),(1320,13892763783),(1321,1974318),(1322,990912328974418034),(1324,11476877451),(1325,563012082338488368),(1326,8486204898674880069660),(1327,14161232019),(1328,1116992767508480032),(1329,32438948847642),(1330,120960977617035),(1331,37783138013372382483701792),(1332,123323420671523352985853984),(1333,517963990832963606),(1334,34456525915544702910005271),(1335,343044507239979073989135416893476788502544),(1336,91282754655765151248334862),(1339,1017931725836279922),(1340,12765709902292852490266),(1341,1080943079768596527),(1342,1711436585461579836),(1343,67707889516590669651984416),(1344,102816485294194),(1346,8486470663288824971407),(1347,8486470663288824971398),(1348,132506252378321),(1349,563003285842821152),(1350,1657393389933035568),(1351,9335151502766045298844),(1352,63229167198250),(1353,7748434218219788238904),(1354,118211594215559),(1355,8486340006663701348390),(1356,12987016787981637378080),(1357,91282754682830180527235086),(1358,6863013036624194723886),(1359,123709622509772),(1360,85771571175457),(1361,4612194960923368480800),(1362,13577312604387119996975),(1363,120407060529290),(1364,136352328261805),(1365,864793387331870763),(1366,837769589873303595),(1367,569518312129340214870402351126),(1368,100616455217266),(1370,1035933475129811008),(1372,13577366650332568363025),(1373,136903694032953),(1375,61481845719324408449308839558192717922),(1376,623979815102064579838136934432),(1377,1139540460647653546),(1378,6774938895399978805198602399047727),(1379,7343089025934010177375479330586650),(1380,7018253522754801555037999665250330),(1382,7342856270845740213205288124047456),(1383,8338914727844826472562),(1385,1630371792168960074),(1386,17833685210871661313736710),(1387,120410617782426),(1388,562999986502213658),(1390,11142189240628413808657),(1391,10335953035),(1392,136354543091917),(1393,463920795237343246),(1394,8080642291464701821042),(1395,11806479192865622130720),(1396,856722213894133364870433161242),(1397,1134942844185083936),(1398,136904298438801),(1400,1630356946479964171),(1401,36271648864110448331882540),(1402,436884901942657053),(1403,4464621008333423632416),(1405,51509653781110971594074648733632790567),(1406,1360178899908419598),(1407,1974499),(1408,1121520016703504534),(1409,9150593986729276547159),(1410,990912328639299788),(1411,14161502355),(1412,14698373298),(1413,916185041101049062167285293083),(1415,2535583470432674313464720629514272),(1416,113809789468811),(1417,86322065784966),(1419,508942496047685664),(1420,14698127502),(1421,109417121718467188446683183),(1422,64681995970408587127611424),(1423,123323420671536547729367072),(1424,2454448891441507397899174631841836),(1425,5111761487558334903534617322971168),(1426,14429593735),(1427,5111781310922340059822702851465271),(1428,824257699399393415),(1429,856722215075089790352942096410),(1430,1630371791162007597),(1431,118761685926023),(1432,846820508149126327687409426454),(1433,12953452601),(1434,13208413755560453529638),(1437,111225344855148633803726895),(1438,75264635363109005894017224),(1439,1121520017039089872),(1440,8855364999164914704442),(1442,93696215650149293718151206),(1443,7464223873909382567510261274902572),(1444,6490987632594705109199165717962784),(1446,13208413754460270772294),(1447,61479310120983582144144381721146966065),(1448,562985691509030944),(1450,1139547609688015048),(1451,1666466566462398562),(1452,9187577558973266985127),(1453,886434588225968631786351575087),(1454,123708951314577),(1455,626472924403049032116258603184),(1456,886434588447329560670866243631),(1458,277330306866150151540777033775),(1459,990463861641951598581708652594),(1460,134697892593714),(1461,963870386151342219),(1462,126449676312647),(1463,136904298946705),(1464,132503232192657),(1465,15101239504),(1466,12550815901),(1467,1139544861982859464),(1468,1044962118283976775),(1469,100949475365906288218857546),(1470,98416425255046),(1471,856720401243413320762238025787),(1472,120960977551547),(1474,8855450586256848289936),(1475,777502514082242013876017578031),(1477,517946396431999002),(1479,517249969341432040698140380590894528208968),(1480,1842040971433844776),(1482,8486475169637500330190),(1483,26297235985448724523532298),(1484,1022417731935420554),(1486,7140032174808780615930571496308768),(1487,8117553800061971415155),(1488,8117522270465593417882),(1490,15200626076826045120544),(1491,279803768724178326555694850080),(1492,8043645193034236903457),(1493,981886983818403975),(1494,15101288605),(1496,100615380738099),(1502,11806997106822568337440),(1504,1040449725516931207),(1505,1581105),(1509,123158188392481),(1511,9799082127),(1514,1558330689396105295),(1516,8855486620552029077654),(1517,13577366650333038387279),(1518,1837521980254511180),(1527,139103053611165),(1528,136354476007629),(1530,14020088512500852465756),(1534,103375480398456633684475911),(1538,12618608822715979284559),(1541,9150593985088197378198),(1543,198465338834984),(1546,134702188298408),(1547,37783396483980339681173563),(1549,12953485483),(1551,101167351947411),(1552,132506252443860),(1556,96718677764131256539545629),(1557,132506252443863),(1563,842273747176341672),(1564,136904768422005),(1566,1121528812863414441),(1567,12322933991431280402446),(1570,1139544862318362829),(1573,1080969473349263407),(1574,136903762043084),(1575,1040450275608289415),(1576,136354475982937),(1579,986401580642394259),(1580,1139547610493149365),(1585,1121523865061089449),(1586,1121496924475957398),(1589,4612194960923368357905),(1590,12765664862997775466522),(1593,6936809416135599331503817682403334),(1594,120408805351558),(1599,13892796561),(1603,100615649837190),(1604,29319735037954830299922472),(1605,1558330689396105298),(1606,1842034374364004401),(1607,13208413748962376736809),(1609,121510599155912),(1610,827020117424715826828330106894),(1616,205064556347464),(1621,139104395952333),(1629,12282183827),(1630,1035951067315855456),(1634,139104932864208),(1640,1121530461929758904),(1641,139104597442737),(1642,13577366650331427512367),(1643,13892763793),(1645,139104932864207),(1646,7626800101776549316084055187292256),(1647,972895730300936330),(1648,139103322087597),(1651,1747432393037717551),(1652,123709890822301),(1653,13429788193594314203180),(1654,1819489987075645487),(1655,120410617757883),(1658,34457448261756137867935784),(1660,123709823770769),(1661,12953428113),(1663,5756032738067560767504),(1664,16644579508),(1667,14698127495),(1669,896344759624724147112873033802),(1670,6899906535768877908119),(1680,14429937811),(1684,1121499123901980838),(1687,11437499272096421175334),(1688,6774919088359793276237139554197518),(1691,96718677547955175890878481),(1693,120410684416142),(1694,139102919409821),(1695,117659959222411),(1696,101167352037514),(1699,11585118260682304167978),(1701,9298172442926432616593),(1707,102814673166478),(1711,12550643862),(1714,911196411547415071451892940847),(1715,12987016787981905813536),(1718,120409074057386),(1720,139104395944141),(1721,123709756645515),(1723,100615717052444),(1724,995415378779332754),(1726,12282282131),(1729,1135026963334570077),(1731,139103322112157),(1732,91281500277175285891588110),(1737,4206317070397085155368),(1741,123708816728212),(1742,916145147618989501822013947920),(1744,79169199677487),(1746,8264789916149141086255),(1751,1499200),(1752,118210855911559),(1754,806229005225246854),(1755,14630379595),(1756,139104597442732),(1759,5111736710019457214804648511569964),(1760,13577312602188029632529),(1761,1035927977571672118),(1764,53199082445646305766228104),(1767,14698528915),(1768,1135028616763613340),(1769,1135030815786868892),(1770,9150666030035837517881),(1771,15100256345),(1773,13355884112162278826031),(1774,13577348635934797389872),(1776,1085466478122467473),(1777,9298140911124588765262),(1778,9297667955645594591264),(1779,12618036865563303231567),(1780,1085491220020134100),(1781,1558296054712623130),(1783,1695790),(1785,8855365002463449587776),(1786,1121523865665241272),(1788,1080981022584717456),(1789,8597218685024632193230),(1790,136905573990457),(1794,9298167934925336166493),(1795,8855364996965891448886),(1802,1581110),(1805,508942495980429329),(1808,9298086833846011830353),(1810,130873009199294454394388527),(1812,13208337187767973437478),(1816,9298194954321929101383),(1820,12282208403),(1823,12349530259),(1824,10537255051),(1825,1117016417009008840),(1828,114358941212808),(1833,100615649910926),(1837,846818694760842776950768074774),(1839,1630356947285434410),(1843,12550594707),(1847,139104395952301),(1855,1040432131317530791),(1861,136903225057464),(1866,11437499272096421175318),(1871,136904298914000),(1875,1008926177123631179),(1877,9150620988537844391975),(1889,13356005721448120803375),(1895,1837537373954220104),(1897,6863017558368784269427),(1902,1532061),(1907,106390084321065885076029457),(1908,10537279627),(1914,14698340497),(1918,37782510950181812616658984),(1919,123709555376273),(1927,65894353213230434428870807),(1930,136189122091238943172161781766),(1935,1414163272303001647),(1937,136904298856652),(1938,136904298856605),(1939,13355951670003637805101),(1943,626465670110194018049816928398),(1944,132506252443793),(1945,195612359892300956744911486991),(1948,309514329703889416103032922159),(1959,299616854461565931802300153900),(1964,8486150848334338334799),(1968,108202661326189092844003375),(1979,7600923328665922953231),(1982,9298140877039728304144),(1984,1837521980522823709),(1987,15089999668772650590265),(1990,8043708243427744768027),(1996,37782510950181813489213480),(2000,911161652310523858267926855728),(2005,113643491624268673533354039),(2006,13208332681419566997542),(2007,1080977168656080974),(2009,139104060399773),(2017,13208386727914703872047),(2020,1116994970222714923),(2021,139104597442741),(2024,1080966172666880043),(2029,9335174031759701098680),(2030,9335174020763913486517),(2033,79171347423311),(2034,113259362132049),(2040,9298086840441269624910),(2045,131955220553809),(2051,12550750365),(2058,69521167673662056447795350),(2064,1135009369000632363),(2077,14698029195),(2078,1040432681274458250),(2079,12282110087),(2081,100615851221126),(2082,12282208401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40ec02f852b08d9 0x138c0e582b313aa 0x62c1848d0103c2 0x197436a8bad0392) (w 0x68c3f6808904ea 0x397c2ce8d92854b 0x20046a387f51472 0x1dcc32e86a50fe2)) (q (w 0x17fc09d818b0cc2 0x1fb40d182a50522 0x84c13a853f010a 0x84e0208c2a8347) (w 0x68e13a85b10345 0x224071822502f9 0x82c10c40e38346 0x1b5418481e102fb))) (q (q (w 0x72418382a70cba 0x38c15a808516de 0x82e3f680890346 0x197436a8bc311f5) (w 0x1cbc2c6854100be 0xad40428aed0392 0x1fb404481a301c6 0xa9c0be40e38416)) (q (w 0x80c184830703c2 0x1fb4071865d0daa 0xf72042c1a3010a 0x68c04480850b62) (w 0x2263f780859c2a 0x2382071c0bd023d 0x1e9c0fa81f1059e 0xa3c32d879b0e7a)))) (q (q (q (w 0x11bc03b80e282fb 0xa3c1328af71212 0x185421989488347 0x246c35b879f0e32) (w 0x15bc1d682d1059e 0x15624080550ada 0x101a101c0850131 0x17c178420b8782)) (q (w 0x46606a82b70232 0x2f4060821985d2 0x1bac0a1890704e2 0xa3c27e81e70cba) (w 0x3040f38218844b 0x9c427e826d017a 0x1a1210cc65d0dd6 0x1f8a13ac55109f6))) (q (q (w 0x7e46c3838907ce 0x1bf43e181c11032 0x130c46a42918cb6 0xa1c46b8a8e854b) (w 0x1fea153c5e71272 0xaae04287ef1bca 0xce2159c3f9096d 0x1bc413942b5810a)) (q (w 0x37cc545885e856f 0xb6c07042e990d6 0xf7c3a742db9116 0x196c3d886fd0992) (w 0xb6e16d87f706a7 0xd6e4298f611095 0x224a107c481041d 0x280442d436d89a6))))) (q (q (q (q (w 0xe26434886110ca 0x34bc16882cf15f5 0x1974375873d0382 0x24b458943dd8452) (w 0xfb606a888887bf 0x2a8434c8f0f1111 0x24bc49f442580ae 0x2f41ef811a88db)) (q (w 0x70c0c143df8e62 0x3543e3883b05f2 0x2f405f8d2f0236 0x24dc32e86290dd6) (w 0x50413941838452 0xb3c59041c38182 0x1e6c39e829f03c6 0x254a139c28f1272))) (q (q (w 0x226414f893b069e 0xa3c3f9893904e6 0xa1c61c86c884e7 0x21544278939080a) (w 0x2d040f685cc896f 0x134e42488551096 0x22174c2e910c1 0x4e45bc44e38e62)) (q (w 0x5de06a81768a57 0xeca269c08509a5 0x1cfc77e43138626 0x3a4474892a8767) (w 0x130c3c5454181aa 0x21846f98ab50d46 0x12ea2b7c65f140a 0x28142f783f90a82)))) (q (q (q (w 0x22922a0c2290cbe 0xbb42fb459d8026 0x14dc2a084c309e2 0x196c37e82650b3a) (w 0x1fb41148def0ade 0x95474a45f7810a 0x1e843f9861708ae 0xd3423c870f0e72)) (q (w 0x130c35185570702 0x15041fc84330c06 0x197437585ef0bd6 0x281411486610ee6) (w 0x26d431886550cbe 0x1de41448b4e84ab 0x150427886570dca 0x18c412a8899197a))) (q (q (w 0x1bf4042856f0bee 0x197c50282290cb6 0x9563f68def0caa 0x2740f882cf1455) (w 0x3a540e0873d028e 0xc0c32e86eb1a5e 0x6d204ec65b0dfa 0x224c18ec489063a)) (q (w 0xf1c578809d0c6e 0x196c3a880171532 0x28142f585ef0866 0x1dcc1c182290cbe) (w 0x9942ce85370cc2 0x5c3698a0c802f 0x230c0d48950802f 0x52443a8c8f0c12)))))) (q (q (q (q (q (w 0xbb41c180171156 0x1dcc3b2865b0ea2 0x17ac2f784330cc2 0x2814132859d0a6e) (w 0x27200bc2290cbe 0x2264438838195e2 0x14dc2f780171316 0x197c50282650b3a)) (q (w 0x5e11486610ee6 0x11e440581450dd1 0x287c4378739038a 0x32820a2c65f140a) (w 0xa243f9861708fe 0x11e41c1809d0e72 0x51454c8d6715e2 0x17ac1fc84330c06))) (q (q (w 0x196c3a885370bde 0x281411486610ee6 0x1f320a2c6310cbe 0x32344cb81b5098a) (w 0x223414483c71ace 0xf744f2887309ae 0x18c432d8751028a 0x1d9427f88a0828b)) (q (w 0x197c50286610ee6 0x6d40a287f6836b 0x9543f780170c62 0x1fb404286551bde) (w 0x3540748518802f 0x130c25f4145810a 0x359c0dac5ef06ca 0x219442d8ab515a6)))) (q (q (q (w 0x196c3a8886110d6 0x19843b9865f140a 0x1674388800c838b 0x2144a28b271002) (w 0x1bac32d87a704ca 0x8a432f8a050cba 0x11e46fe809c84ab 0x196c3a88a9915e2)) (q (w 0x180c2f786610ee6 0x197c50285370bd6 0x182c1d943838452 0x21ec59685970b8a) (w 0x1e1429b85eb0706 0x281411486610ee6 0x196c37e83030cbe 0x2f6c0f88af28707))) (q (q (w 0x21cc45384d70512 0x1e141c183dd13ca 0xc8a1c1c6310cb6 0x7ec3468a69069a) (w 0x1a6c21980a112a2 0x24ac144828d0d26 0xefc2f785eb15e2 0x14dc16a8ae70352)) (q (w 0x2284456814910ea 0x1d4437e82550706 0x1dcc1e287290cb6 0x71432f8a050cc2) (w 0x21411481451bde 0x19fa0a4c7ed002e 0x227c65e8d0b036a 0x37bc0e281490be2))))) (q (q (q (q (w 0x197c5028085028a 0x1fb411486610ee6 0xfb44954149802e 0x2ae416a85c51efa) (w 0xba432d87851002 0x5c04281491bde 0x11cc0fb41a98fda 0x1c7c4568875111e)) (q (w 0x5246f782650352 0x5246f78acd002e 0x5e3308773002e 0x47c08e80bd02ed) (w 0x21404c80168293 0x5de29b88a0802f 0x281427289b50f15 0x1fb411480170cbe))) (q (q (w 0x229c63587dc8353 0xff45938380836b 0x19843b98265010a 0x197c50285370bde) (w 0x44c5a841c58452 0x51444487ef1002 0x1fec3f681a9010a 0x6a624887388227)) (q (w 0x51c1a48af1064d 0x2cd45a68985013a 0x1b843cf8617051e 0x1dcc3b286931236) (w 0x196c37e83030cc2 0x197c50285370bde 0x27616882cf0452 0x196c37e844b0ffd)))) (q (q (q (w 0x208c0eb8a1e828f 0x16740a3809d08a2 0x197c502876504ca 0x208c3fa409d8452) (w 0xfe430181a90fe6 0x281429b85ef0bd6 0x1fe40d4c2290cbe 0x37bc3f78655013a)) (q (w 0x21400b81130fda 0x105442f409d8ff6 0x218c435886510b6 0x9940e2859c83af) (w 0x6d41f68504838b 0x6a43f988a7111a 0x75c00b81c5056a 0x19843b981131bde))) (q (q (w 0x2763f6809d010a 0x44c04e82b50e3d 0x219a04ec01704ca 0x44e04288490452) (w 0xc7c411826b152d 0x214c4278aaf1096 0x34c41e58d9c8353 0x52402f80750f4a)) (q (w 0x6a411481c5943e 0x111c38f81131bde 0x28141e2872904ca 0x24dc02b80170cbe) (w 0x5140944017813a 0x1bac1328b271d2a 0x5c3f687ef0cba 0x253c3f24113810a))))))) (q (q (q (q (q (q (w 0xa242f188a710f6 0x2f43fd8e9505f6 0x524444811b00be 0x1bac0898631028a) (w 0x1fb46f787ef0cba 0x21404e8937002e 0x5c0e2871e802f 0x1fb41148def0fde)) (q (w 0x21404e8057126e 0x28141e2872904ca 0x8ac5b340178cbe 0x167c04eca2d1236) (w 0xa2453881c70342 0x50c2b18567130e 0x2d6c42488550f2a 0x994042885311fa))) (q (q (w 0x197436a865b0dfa 0x5c32f8a050eca 0x25542e186488227 0x218c4328ab516c2) (w 0xbd4697414584ca 0x8a4468814312aa 0x37c7d98a108293 0x2d1c09781410b2a)) (q (w 0x7b449c8303038e 0x524450801313de 0x2e2c46882cf05a2 0x44c11481450316) (w 0x1e1437e8265010a 0x197437586d50cb6 0x19843b9865f0eca 0x2122009c655002e)))) (q (q (q (w 0x197436a8085028a 0x19843b9865f0eca 0x93c3644113802e 0x71c22f8a2d0bde) (w 0x292c2b380c1017e 0x2d6c42a85830286 0x1b54132885311fa 0x197c50287650cba)) (q (w 0x9620a2c113002e 0x62c0c7cb8b031e 0x5c0098937028a 0xeec42540138226) (w 0xd941d283bd00be 0x2b4c66a8a710632 0x215442c81431496 0x196c3c2885311fa))) (q (q (w 0x197c3b2865d0daa 0x44c00b86610ee6 0x5243b341458026 0x5140d4c2290316) (w 0x1bac00b81130026 0x1102009c65d0daa 0x72400940178c7a 0x5166e087c88227)) (q (w 0x64a0e2c0751795 0xb845a341938c06 0x64c4cc41d78b2e 0x7b445b419389ca) (w 0x9940fbc65b0dfa 0x9cc1e08a7a83f7 0x7ec40a88ab0f36 0x14fc132850d05a6))))) (q (q (q (q (w 0x2845b4866683f7 0x50401c85950d1a 0x71c47d8693168e 0x1bf40f6830311e2) (w 0x197436a865b0f0a 0xb441678b8b0316 0x1fec050c22911a2 0x7ee29f81fb0c62)) (q (w 0x1e6a050caf70141 0x2054455830d1896 0x99428682d30142 0xef4290882884ab) (w 0x361c2d7830d111e 0x28416988150326 0x7ec12a818b11a2 0x4c29f80850112))) (q (q (w 0x8a408983c50e52 0xf546b240138fda 0x3222050c8650fa6 0x274c1df8a9903d2) (w 0xf043f98c7f10b6 0x1e143a888610142 0x19743528b870cb6 0x234416c80d505ae)) (q (w 0x2194009886b0452 0x44c3f680851716 0xfe425c885e8327 0x2fd451b84c30946) (w 0x216a0f4c36501aa 0x21a42d78aed03a6 0x165c2c8819303d2 0x21ac5c3818b1716)))) (q (q (q (w 0x1ec43c2808510ca 0x281432e86a50cb6 0x44c33087730cbe 0x64e00987ed0452) (w 0x62c173882715d5 0x4c0c980850452 0x3c52009c1130fda 0x71c16782d1017e)) (q (w 0x2e2c468803904b2 0x70c36a88fb0316 0x24dc32e86eb0452 0x3f440c7419383da) (w 0x44c04487ed0326 0x18941c540138026 0x63e00982650227 0x1b7426185950eb1))) (q (q (w 0x1a044b5419391aa 0xf3414687b11f32 0x24e458b865b07a2 0x165c57b81ed12ca) (w 0xf2c2c483a88387 0x7a656e87c100ca 0x1f740fdc56302f9 0x1f9a114c79b03f2)) (q (w 0xa3c3e182290782 0xc72114c65b0dfa 0xbb41e38997098a 0x227419a889310f2) (w 0x76c6f78229114a 0x22432d87510fe6 0x1fb432a82650a76 0x22f40be42298026)))))) (q (q (q (q (q (w 0xacc3cc417d8da6 0x2dec261845b06ca 0x27f417683c7063e 0x229444e833510f2) (w 0x8a42288def02fa 0x4c32a87ed0112 0x25420bec3c50e52 0x13143ef88c303e6)) (q (w 0xf044478875098e 0x4c0ed8def05da 0x1ea444c87510a76 0x1e6c0d282651baa) (w 0x1bf4455844b059e 0x5f443287ed0cb6 0x3d3c31f4229810a 0xa7c50183d91f56))) (q (q (w 0x69416782290fe6 0x22ac6ea879b0896 0x5f445088651132 0x1d4437e87ed04ca) (w 0x5f6042865b0f4e 0x1fbc57b81ed0365 0x2140be865d0daa 0x22ac0d182f2834b)) (q (w 0x9940be81a510ca 0x2f434b417d810a 0x7146f7811f10b6 0x214431886110d2) (w 0x231466e41a3926e 0x168c58c8603033e 0xa3c314821b11ea 0x196c3d3853b0026)))) (q (q (q (w 0x1cec0d1893700ae 0x47c05380bd078a 0x21413281c5023a 0x68e3fd817d0ffe) (w 0x2cec45a85950b4d 0xa3c31f860300aa 0x12340d98fab0902 0x4c13287ef03da)) (q (w 0x1e9c3c286fd0caa 0x1cec32e86d50cb6 0x62c49b8085078a 0x1560be87ed0346) (w 0x22ac11282f912a9 0x68c02a88a110ca 0x197436a817d126e 0x1f2202ac0850fda))) (q (q (w 0x72402a417d8782 0xf406f871c8347 0x99c29c8a63128e 0x2d1c09787610282) (w 0xb4434d84d7038e 0xc0c44e8fc90512 0x7b457b8939162e 0x1bf43c286d50112)) (q (w 0x4c0d1865b0cba 0x1fec02a853f0fda 0x1ad429c8f2681bf 0x69635886b30d7a) (w 0x62c51c84df0b21 0x2fe05f85c08453 0x170c28f869511f6 0x15b421d82290b32))))) (q (q (q (q (w 0x197436a89530c7e 0x1c72114c6610ee6 0x166401d847d18e6 0x19242c9856d0652) (w 0x1c6c3d18539086e 0x1e9c34d812f0ec2 0x19843b983c50e76 0x50409d81ed11f6)) (q (w 0x197436a818b038e 0xa3c1d682d1059e 0x22d201dc65b0dfa 0x4aa097c4810452) (w 0xec0f4812f034a 0xeb409d82d3059e 0x19543f7828f038e 0x1e1437e89370a7e))) (q (q (w 0x1ca432e86d50cb6 0x62c3308773078a 0x2143f681a30ffe 0xee06f801300aa) (w 0x1dac1fc831b08c1 0x3c7c10d821d1526 0x254c49b82f903c6 0x18a202ac65d0d4a)) (q (w 0x2fe56a8693017e 0x63a01dc03b0ff5 0x4ae01d80df9466 0x1dcc32485950db9) (w 0x63c29a812b0cc2 0xee3f680130076 0x140c44f817d1639 0x70439e8ae703f2)))) (q (q (q (w 0x1bf43f78b27001a 0x1fb4132865b0ff6 0x21404c80850076 0xee01d88008257) (w 0x4c3fd86310685 0x2243f6803b0256 0xa44455403b8406 0x1ea40fd89ee8257)) (q (w 0xd6439e812b04ea 0x2243f680850392 0xec13280130caa 0x13bc39e412b81be) (w 0x4ac0428265164e 0x1fea097c7ed0112 0x18c440081418686 0x1fb4044812b025e))) (q (q (w 0xfcc40a412b8026 0xd6445b893914f6 0x1bf4044850d05a6 0x99404286350cb6) (w 0x4ac01d87ed0026 0x22457b800c825f 0x4bc32d86fd06f2 0x4be0958265010a)) (q (w 0x125c5bb85950c91 0x179c29a853b0726 0xec00987ed031e 0x4ac09786610ee6) (w 0x18406c870a82fb 0x23ec2e5834f079e 0x26e42fe822709ba 0x20246258d650fa6)))))))) (q (q (q (q (q (q (q (w 0x16bc5ae8503170e 0x196c3d887850076 0xd9432e86a50daa 0x165c3f6818b0b22) (w 0x214432817d10d6 0x4ac09786610ee6 0x2e1c3bd896880c3 0x216c0e98aed0a06)) (q (w 0x21ac761853500c2 0xec3f6808510ca 0x1a9432d87850026 0x4bc33087730cba) (w 0x1fb2030c17d0256 0x1840be812b1bca 0x3640a088ac81b3 0x4bc00986310fda))) (q (q (w 0x1f92030c06102fa 0xa8421240d983d2 0x231a095c3f307ce 0x15c55086f909f6) (w 0x22431a812b025f 0x4c01d8def01be 0x100206fc26500c2 0x19ec27588f50962)) (q (w 0x29c314821b1466 0x4c34c8889017a 0x29e03080570076 0x2e141a284c3182d) (w 0x37bc4008ae10df2 0x2c9c02b803b014e 0x343f6808504ca 0x1fec06f80610112)))) (q (q (q (w 0xa242f18800801b 0x3431880a705f6 0x37c03087ed0112 0x165c10e8612814f) (w 0x196c37e87130c52 0x4ac17d8a8c8257 0x20041ef8f25077a 0xec3f680a71542)) (q (w 0x224009800d0c62 0x37c030865b0f0a 0x4042be400d8ff6 0x21ac28188091372) (w 0x334c04940a7810a 0x23ec31f805f0c06 0x126c3ff847906c2 0x9941f3855306b2))) (q (q (w 0x7b432e86d500ae 0xe5c5c240df8c6a 0x26c2080c4fb1b0e 0xb4c08087cb03d2) (w 0x23ec485828f075a 0x361c550410183da 0x1fb406f81011436 0x21435387290026)) (q (w 0x1b5432d87850dfa 0x224030803b0cba 0x16545bb4061801a 0xef41c98aa5092e) (w 0x63c2f38cc50a76 0x1e14044801300c2 0x1fec006803b0cb6 0x7b42a488008027))))) (q (q (q (q (w 0x22400680130fda 0x104c582400d8ff6 0x32009c4e51ae2 0x50c5a2403b94a6) (w 0x20ea030c85305ca 0x34bc05e81bd06aa 0x1cf432a80611d2a 0x78c32e86eb051e)) (q (w 0x22401d879b03ce 0x18600685b101fe 0x3e0451687811521 0x87c34d8569002a) (w 0x201c5ad8a970136 0x34bc138890711fa 0x16fc13289ef0286 0x1bac147873d001a))) (q (q (w 0x1dcc32f87650cba 0x1e6c0f381e30cc2 0x37e0ff8806802b 0x18437285b10029) (w 0x1bf4042828f0caa 0x22401d800d0cb6 0x1f44105860c802b 0x16cc006406190a2)) (q (w 0x1f5458d87d881ff 0x9941e081db0082 0x120430641018076 0x116445185c08257) (w 0x4ac4be887119ce 0x14ec07f81010fe6 0x1bac36a879b04ca 0xb3c33087730cba)))) (q (q (q (w 0xec227801500c2 0x16c4044828f0e7a 0x170422c4015801a 0x26c1268ce700c3) (w 0xfa4138890701be 0x1cf44f780ff0286 0x1bac36a86a7125e 0x1e6c0f381e30cba)) (q (w 0x183424384850076 0x1bf404280150dca 0x16c4044828f0cb6 0x18200ac7ff001a) (w 0x2344673822704ce 0xa2432e86d5117e 0x23f42d9835a80c3 0x37e49b800d0306))) (q (q (w 0x8c451681e3121d 0x9c4127809b0182 0x50c31f856b120e 0x214442984071f56) (w 0x1bac32d87a7051e 0x154439409b8cba 0xa3c27e8937044a 0x1204112889680ab)) (q (w 0x2fa080c93700aa 0x21cc00780670276 0xb3c4aa88fb121e 0x24dc08082f905a2) (w 0x62c32e86d5051e 0xbe44aa89ee801f 0x26c07f800e817f 0x197c39d876501be)))))) (q (q (q (q (q (w 0x342df80850d4e 0xec00a893700ae 0x342d88089051e 0x3ccc3f8400f8ffe) (w 0x50c2d982f1120e 0x1fb413a89ef0316 0x1974375828f0e7a 0x3c3cd81e703c6)) (q (w 0x16c4044803b001a 0x3cbc2a94015801a 0x1f8c02f8f3107e2 0x3aac0f081eb08b2) (w 0x1b5442b80890366 0x994007803b0cba 0x3400a85b1001a 0x26e2e98664802b))) (q (q (w 0x154423c863f0c06 0x37e14784fb1b0e 0x5940a181090231 0x37c05f88d11372) (w 0x541f2803b0fda 0x1bac36a8089051e 0x16c4006800f0cba 0x15d2007c7ff001a)) (q (w 0x78c4764015981e 0x1a2421540bf830a 0x62c0a181d881bf 0x1dcc3b28863156a) (w 0x52207fc65f0cc2 0x1fe432e86eb0daa 0x1fb432a808501fe 0x17443de40ff8076)))) (q (q (q (w 0x1d2c1c5825b0dba 0x34132853b01fe 0x3e00685b1001e 0x51a07fc8170715) (w 0x2143f687ef09de 0x6a43f74101801e 0x1bac36a80850fda 0x42601d800f0cba)) (q (w 0x9c416f81e714d9 0x1bf417f81c104da 0x46632e86eb0cb6 0x4ee281863d1371) (w 0x170456a887704d9 0x228c43d818900d2 0x9940ed87f30b66 0x3437581090a76))) (q (q (w 0x25540f380bf0286 0x22432e86d50fda 0x3c81088a705e2 0x1df467540698076) (w 0x228c51c89eb0b82 0xf042d987f310f6 0x1a444a857b1036 0x2fc17881eb0fca)) (q (w 0x408445389550286 0x197437586d50b7e 0x1fb400786610ee6 0x1a600680890076) (w 0x21c430184650c01 0x9a434d80610b46 0x1fcc2d988d10436 0x1d4429d826503b6))))) (q (q (q (q (w 0x42400683c50e76 0x79c0f187b105aa 0x2b9c144803b16a2 0x1fb432d86fd00d2) (w 0xe416d41418112 0x99c67384590d5a 0x1b544dc88d1044e 0xa1c5a882d50cba)) (q (w 0x196c37e8ae70512 0x21c41a9886e8073 0x1a40a08038828f 0x22401d87ed0202) (w 0x50612f800c8073 0xfec2a78d4b1f19 0x34dc0a089b900c2 0x40403482d515ce))) (q (q (w 0x1fb401d80890072 0x196c3d886fd001a 0xf143a4865d0d4a 0x50c10c4039801e) (w 0xbec10c4061926e 0x25540a182f900d3 0x382080c937114e 0x16cc01e89471006)) (q (w 0x1ab444b8539024e 0x89c67380610d7a 0xb9c6a389b905f6 0x62c08082d50a92) (w 0x3404487ed0076 0x197435286d50212 0x1a201ec039001e 0x50c080895505aa)))) (q (q (q (w 0x43402a4069926e 0x7ac3ee85b307e2 0x229c452854905aa 0x197436a85bf00d2) (w 0x2243f683c50e76 0xe4084800f001a 0x4ea02ac03b007a 0x21442483fb04be)) (q (w 0x182034c00f001a 0x26e42a4816505f6 0x97c28187ed0202 0x1b54006808507f6) (w 0x154034800f0cba 0x3e01c803d0076 0x3201ccb910ae1 0x1fac006c00f0b62))) (q (q (w 0xee04087f6801f 0xf143a48b0b18d9 0x19843b9865f140a 0x1cfc5c7403d880a) (w 0x165c2648a8b0e9e 0x214c42c8851109e 0x196c3d8878510aa 0x18655c87d880ab)) (q (w 0x10e2034c3150625 0x210c04287cf07aa 0x105c18b40e1801a 0x16b2080c493189a) (w 0x33c48285b5015a 0x43604b8a468213 0x62c48183bd07c1 0x32f40f689c9169a))))))) (q (q (q (q (q (q (w 0x214444c889d112e 0x197c3b2808510c2 0xef421e41279bde 0xd9418c8b5d0776) (w 0x2ad40c589030956 0x2124432886310d2 0x1d9432d8785010a 0x200209dcdef0cbe)) (q (w 0xb3c16882950b1e 0x2c5c49c8aa30ef2 0x196c3c2808503da 0x4ec3f681418ff6) (w 0x37bc0078081024e 0x20644a6811c8293 0x215c45581ed0ef2 0x37bc093813b0292))) (q (q (w 0x2aaa093c00f0102 0x434004413b810a 0x68447d818d10a6 0x4ec48488e704a2) (w 0x1ec4f18c4b0396 0x214093805f00ee 0x4366f7865d0daa 0x49e49c827d038d)) (q (w 0x4360868887001d 0x16d406a821b14c5 0x1dc54d41498242 0x5043fb417d80be) (w 0x37bc04480810fda 0x361c40c4141801e 0x7b445887791436 0x5044558343113a)))) (q (q (q (w 0x3c040810d0fda 0xab20a0c0891bde 0xa04591815311ba 0x298c10d8127050a) (w 0x197436a87ed0316 0x32c29d800d010a 0x504065845301aa 0x3c6f7810d0112)) (q (w 0x26e41698d76821b 0x47406a87ed0283 0x3c6f78089023e 0x48c71c88068307) (w 0x1ec0be87d10012 0x197436a818300ee 0x2146f7800f021a 0x1ee00788870112))) (q (q (w 0x36c19f81050a49 0xb4c57a87c30996 0x1bf41e2892f0d5e 0x16cc03d41058cb6) (w 0x4366d284e880f7 0x3f243f181eb0395 0x1ee2db807a8247 0x27341438cd1054d)) (q (w 0x215402a89390bce 0x14ec03d86311bde 0x60e36786d680ab 0x23520c4c25103ad) (w 0x108410b418f9af2 0x221c08a8009047e 0xa41968b3c8347 0x18d429d89cd0d8a))))) (q (q (q (q (w 0x68c2db81a58bce 0x68c0c189b68353 0x68e16a8b0e8307 0x17ac28380a30001) (w 0x11e40c680110bd2 0x71c538854d0c06 0x4e40b98b5918c6 0xe844e28ed30e02)) (q (w 0x197436a83c5125e 0x1ec32f8a050eca 0x31fc3e840019bde 0x21642818ab9129a) (w 0x22fc3c288fd0002 0x221c0f682870cb6 0x215442988510f2a 0x3404288351092))) (q (q (w 0x34f441e40019bde 0x251c402813d06ca 0x2ab40f68779121e 0x20dc4218dc31462) (w 0x466f7800d010a 0x28e00480c50f55 0x4e45ac8a7100be 0x1fec49c82871da6)) (q (w 0x444e28887022a 0x1ec6f7865d0daa 0x5fc08487f2827b 0x29c430182b100be) (w 0x3b4c09c8b59038e 0x221c49c8b17050e 0x197436a8011138a 0x42609e807b1bde)))) (q (q (q (w 0xa1c3c184b505dd 0x5840b18385094a 0x3f440bb8a91128e 0x4f408488a1111e) (w 0x19843b287730112 0x37bc318865d0cbe 0x195403d80010022 0x41558dee82c7)) (q (w 0x4114404400182c6 0x2a8c089884682c7 0x21441b88351086 0x403d8def001a) (w 0x30c4ce41138a76 0x1ec4438def0306 0xd1c0b180a08187 0x214424886510d6))) (q (q (w 0x14402a40a19bde 0x1e143d880a1110e 0x2146f786cb0cb6 0x44c000853b0186) (w 0x2840068b231bca 0x1b2c32d87850f62 0x14ec08980c31bde 0xa1c33b80850002)) (q (w 0x1ec40508b231272 0x21432d86cb0f0a 0x44c0618def001a 0x394a000c0010a76) (w 0x1eb4143805f183e 0x16dc00040519272 0x1564f989a08003 0x7b406280510cb9)))))) (q (q (q (q (q (w 0x62d9800080a3 0x2b02050c1eb0f59 0x21442a80c38b5e 0x4441a411380f6) (w 0x12dc3f94011801a 0x16b408a8173019e 0x1440048ed30e02 0x21543ca88fd050e)) (q (w 0x221c0448def010a 0x20520b1c07b0022 0x223c7e885af0af6 0x2246f78109027a) (w 0x444e281630002 0x44c6f7410980f6 0x44e08480010112 0x16bc2818d4b02e1))) (q (q (w 0x5240628009022a 0x197437e86d502fa 0x2246f780850662 0x1ec00888870002) (w 0x8ba008c1130212 0x26e4468843b01ae 0x202428189690afa 0x2124432886b0b5e)) (q (w 0x18c46f7800d010a 0x30c59140d780f6 0x37bc006808501ae 0x3c03d80010352) (w 0x62db85b30022 0x21942d78cdb014d 0x1ec00080990fda 0x502000cdef010a)))) (q (q (q (w 0x5f408f811d01aa 0x1fb432e86d50002 0x37bc042800d0fd6 0x14ac1d540018b66) (w 0x15e40dd4011839a 0x29e0e482dc80f7 0x166c061c0010fe1 0x29e3fd800f014e)) (q (w 0x211c07083c111ed 0x1a2a06bc001001a 0x2c647f840e186ca 0x21ec2e280751bc6) (w 0x41e38b411122 0x12bc46987d48213 0x7e46468a5d0e2a 0x2a5c1a2822305a6))) (q (q (w 0xd04354873d0382 0x11d430182870632 0x11e421a864b0ca6 0xf1437486a30e52) (w 0x33c0008a8707f2 0x10744b986aa8227 0x2244089413d819e 0x1cdc057890500ea)) (q (w 0x2f644ba8139027a 0x29c0a78089150e 0x3c06780d10002 0x3843fa41138392) (w 0x1b5c3fc89eb16f6 0x1fcc1e287290392 0x1e32070c479078e 0x200452d8ecf03ea))))) (q (q (q (q (w 0x359c23f84c301c2 0x196c3a880c3034e 0x29c04481130fe6 0x56409e8736814f) (w 0x406880cf0dc6 0x1fdc05387fa81a3 0x24e455d8454814f 0x2cd44f240e183da)) (q (w 0x22a423a8479066a 0xa0c09c865f0eca 0x44e0678939050e 0x1a1c4b9855d08ed) (w 0x307c12381330226 0x1eb4141805f120a 0x24e432e828703a2 0x7b400780cf0002))) (q (q (w 0x1c5a089c0a70112 0x11d423889751226 0x33c42d81a708f2 0x40538085001e) (w 0x11dc0748502827b 0x33c04288a9138a 0x3944d841418266 0x14fc81e84d30602)) (q (w 0x71c12381a10282 0xa044828139015a 0x1eb4143805f0506 0x4f40f68939162e) (w 0x21432d865d0daa 0x3c0678001014e 0x212a089c1130c62 0x28fa09ec0010316)))) (q (q (q (w 0x212c7c6813d1362 0x212a0a0c001010a 0x11c46b383f916fe 0x1c1423c86ff125e) (w 0x140c4c386f70dfa 0x7b4000808513f6 0x101c168898c8293 0x226c22a816b04a2)) (q (w 0xf1c49c8b17034e 0x44c0acc00d0186 0x58e053808903da 0xf1c0f6889b0b99) (w 0x159c377829882e3 0x69c22a85cd17ba 0x2c5c1288ba5078e 0x5ce0f6865b1272))) (q (q (w 0x2240b186310186 0x29c00681130fe6 0x13544a840a78ff6 0x29c3fb411389b2) (w 0xab40cd85bc814f 0x176411b81639552 0x204001807d089a 0x5de0e480850616)) (q (w 0x2a1c38485dd0899 0x92a0bec41b202a 0x2a1c00483f91916 0x3545744183819e) (w 0x1d4437f81831222 0x216442784c91ace 0x66e18580011096 0x24bc0c18d6710dd))))))))) (q (q (q (q (q (q (q (q (w 0x3544fd86f50e92 0x2412589291442 0x60e0678001010a 0xa1c15d891905fd) (w 0x176406a821b05aa 0xc488844d1002 0x10446a819b0306 0x224000830b02fa)) (q (w 0x29c0078177019e 0x435081778392 0x2354258811a8307 0x68624c88d48337) (w 0x2c40c7819b04ee 0x179c416853b0b46 0x20045a487ec8163 0x42437e86e908f2))) (q (q (w 0x60c05880890cb6 0x7240538177001e 0x42649887f08163 0x2c40bbc001083d) (w 0x5ce00681728307 0x106c4428bc112e5 0x26c429388848337 0x226c44884af0282)) (q (w 0x2144258879027a 0x3c06781ed0002 0x5c405380b10112 0x60c29f80b10112) (w 0x66e067819a8283 0x3441c819301ad 0x2c404481410002 0x235443d40d7814e)))) (q (q (q (w 0x6a6000884b1546 0x32545ce825300c1 0x1eb4395875d0f22 0x5242578a6f00ca) (w 0x1040d483c70326 0x7b406b80cf0336 0x2c404281410112 0x18605381830002)) (q (w 0x2c404481ed02b2 0x30c3188172814f 0x1843f98089014e 0x1863fb87fb0162) (w 0x29e000841d01a1 0x21a433188db0bd9 0x4042885b10c6 0x158c0a240b18fe6))) (q (q (w 0x20640fc877881a3 0x3ebc3a040d78fc6 0x158c2f6829b10f6 0x22c20a0c66311b6) (w 0x6d40a087e318d6 0x18405887ed088e 0x3c05387f30002 0x222406589728283)) (q (w 0x3c0a081458d32 0x52615a80608283 0x212c42989350fa1 0x2d20acc00110ae) (w 0x6ac1e98371064a 0x173c01e8b4d0cde 0x14dc59a8ddd117e 0x1f5443781f903e6))))) (q (q (q (q (w 0x27dc3308001001a 0x158c32e87070eee 0x236c2f6866311b6 0x20944a7403d8cc6) (w 0x401e88790fc6 0x1a640ac87f90d32 0x1fc201ec66313ee 0x5663ad80b596da)) (q (w 0x2c401e8173817a 0xf1439d81490fe6 0xf63fd80010282 0x1ae45ca8b570cd1) (w 0x28142488abf0a5a 0xf5c42340b18cbe 0x1bf43d884c309ca 0x20d46e183310162))) (q (q (w 0x21424880a7106e 0x18401e8001001a 0x2d44223887a814f 0x2c600087d503f2) (w 0x231c29883151741 0x50627380e9170a 0x17c323802d0145 0x1b0c296833d006a)) (q (w 0xd941c783111ae6 0x19a4034868b06be 0x43f9814f09ca 0x15942e18786805b) (w 0x7e42a387cb0fca 0x22fc29b81f503e2 0xc7c0a0802d0a06 0x3c04481450162)))) (q (q (q (w 0x1fcc03080850fda 0x1ec4331877711b6 0x401e80a70cb6 0x7e44f788be805b) (w 0x5143ee8141006b 0x214016884110c6 0xb60308001001a 0x21442d868f10bd)) (q (w 0x271440040a38002 0xd740f0820516a2 0x2abc0518009008a 0x32c06280cf0fe6) (w 0x1a644448075017a 0x53c00083c50e76 0x4e438640a3807a 0x2c0423a89750632))) (q (q (w 0x702053c491019e 0x7e46e084791576 0x212c42787d10d9a 0x1e1400080851092) (w 0x1ff43e940b18cb6 0x4042885b10be 0x53e0658a9c8283 0x28920c1ce3909c5)) (q (w 0x404287d51362 0x1f0c5d887c68327 0x1f643e582d301b6 0xa1c3d5864c8337) (w 0x37040e0805f0ac2 0x1bf40cd81f9129e 0x2c40c9865b0f0a 0x203c70d87d88337)))))) (q (q (q (q (q (w 0x64c0cd80bd0d1e 0x2c40a0814f0306 0x3c05180a70fe6 0x18401e83c50e76) (w 0xb63fd87f9005a 0x3746fd82771be9 0x12440be841b0c76 0x139446a403d9466)) (q (w 0x29e31a89b68147 0x2a144ac826102c5 0x1fac20d80cf202a 0x2c6000800d010a) (w 0x236c2e48587074d 0xf2c33189f70e4e 0x156c2b181450fa6 0x21442d886310d2))) (q (q (w 0x25c2058c0b10002 0x50634c88890196 0x64c4fb80d101ad 0x1fa455340d18cc6) (w 0x2c406887ec81af 0x14ec21780d70282 0x1f720a7c02d001e 0x50406b814f006a)) (q (w 0x3c29d842f0162 0x3fa01ac7fb005a 0x289c423874b09ca 0x184318800d010a) (w 0x1c9403584108163 0x15f41e586030876 0x51443587d312d2 0x1fcc24f885b10c6)))) (q (q (q (w 0x28c2818001007a 0x1f9201ec085175a 0x3d444487d10686 0x1cf40fc82870bb2) (w 0x28c281803d117e 0x10bc3188085175a 0x198c39389f71466 0x2c43fd83c50e76)) (q (w 0xb403080351466 0x24065811e806b 0x38e401ec7310b76 0x2c6065892c80d7) (w 0x814049c3610125 0x23742a983e7062e 0x23d206bc0750c6a 0x140c3e380f58436))) (q (q (w 0x33c06a8ae101ae 0x21434c8889018a 0x1f1a07fc06100d6 0x34410d89ef02ca) (w 0x1fb429d814911ea 0x34601a802d0112 0x140c30d81f90a9d 0x19743528707010a)) (q (w 0xf143a4865b0f62 0x5160b787ae8283 0x34433b8ab1047e 0x14ec04280ff0282) (w 0xb404487ed00d6 0x33d2068c00f006a 0xa4c25687c7030e 0x59c1b580db0af6))))) (q (q (q (q (w 0x21d444788ab0c36 0x127440a87a910aa 0x34042806b01a2 0xf143a4865d0e0e) (w 0xd400780010112 0x258403740d1805a 0x20b431a88d5014e 0x740ef40db8a76)) (q (w 0x1140278dd30116 0x1f4200ec0791112 0x223a027c1f90282 0x7402788550d8e) (w 0x78414386770bb2 0xddc28188bf0e7a 0x184042806b01b6 0x1a940078035005a))) (q (q (w 0x1d2432d87b10cba 0x760688001078a 0xb61d18545187d 0x341c25e804d0105) (w 0xd627380e91632 0x1f4c7bb802d11d5 0x13e4748b16805b 0x11dc39b802b0dc5)) (q (w 0x1e600080cf119e 0x218a00ec1770039 0x214432885b005a 0x15140e6402d8002) (w 0x1f446e08065187e 0x22e000884b10a6 0x24f2068c1c90039 0x212c3e8885903f2)))) (q (q (q (w 0x90c22040db8002 0x217c37680ff90d6 0x411477a88090c7a 0x21443488490002) (w 0x362427d80d88283 0x10c774805f021e 0x38e481e8e410092 0x258c3f68aa3009e)) (q (w 0x198c394828713ee 0x18404286a71272 0x7b4007801d0002 0x763fd80d10112) (w 0x18f442f85e501fd 0x45768ef51012 0xea021c0851092 0x2145e5404fa07e))) (q (q (w 0x1fac0278061803a 0x11e413d404f801a 0x34649b8553088e 0x262406884db0fd9) (w 0x198439d87491282 0x1ac05e8001078a 0x743f586991dea 0x35a068c04f001a)) (q (w 0x3d415d40d795c2 0x1fb44a080d70a06 0x1ac77a80d10cc2 0x222406280d50a76) (w 0x13c02b80850d32 0x107c006801d0fd6 0x1ac550404f8002 0x1ac550808881a3))))))) (q (q (q (q (q (q (w 0x13c00e800d0fd6 0x1fc42b188ea81af 0x1c9c56287f90f92 0x7400089370cc6) (w 0x72027c0d7009e 0x62c2bd40d78406 0x5043f687f50fce 0x40fc82186611312)) (q (w 0x13c06b8ef50392 0x39fa07fc00d0fd6 0x32ec0578aa904c2 0x392400487bb1afa) (w 0x18d41f3849b06c2 0x3892057d03f0aa6 0x50632e84fd050e 0x7b43f680af0a06))) (q (q (w 0x35c0e480ff0112 0x15c042903f2086 0x3400e87eb009e 0x36ba030c061009f) (w 0xb540a040af81a2 0x224097880101b6 0x13c03080af1896 0x743f58001010a)) (q (w 0x2682027c7fb001a 0x1fd4030ca6b1bae 0x2b7c08f80d5017a 0x24dc71f800900da) (w 0x13c81f820316de 0x2be00e800d0fd6 0x1fd44d8868f13dd 0x2241d680bd0fda)))) (q (q (q (w 0x404287b70b5a 0x1cec00687eb207e 0x24dc32d86fd078a 0x114102835c81a3) (w 0x222403a80c501fa 0xa8c14e80d10d32 0x2bb45b780af050e 0x1fac027903f0406)) (q (w 0x232057c01d001a 0x193c1b1849507ce 0x374c019408d8c9a 0x23430c85e707ce) (w 0x240368adf008a 0x40fc5768b6f1c7e 0x18643238efe8067 0x120c13b85d6808b))) (q (q (w 0x1243db80fc811b 0x23434c811b023e 0x15c0578033008a 0x343f587fb16de) (w 0x74027820315da 0x35405e80608093 0x1eec0368adf023e 0x10c1d687f5050e)) (q (w 0x1d244a089890dfa 0x24dc1e286610cb6 0x343f581c916de 0x80c57681fd0a06) (w 0x7b40964043810a 0xcc1bb82870fda 0x7240fe85030086 0x2bb43fd80490a7e))))) (q (q (q (q (w 0x1fac000808516de 0x740278203001a 0x3944f080088087 0xfdc6748399021e) (w 0x1267928e391d16 0x186006806b0fd5 0x366c40081971709 0xb417e808b05aa)) (q (w 0x2ec14380851896 0x1fac71c8049053a 0x80c7928df9001a 0x1c9c4b189f70086) (w 0x7432d86fd0cc6 0xb60308001009e 0x200416a85970ce1 0x14ec33980890fda))) (q (q (w 0xa1c79283bd00ae 0xb40358c4b0092 0x13c10180010ff6 0x10c006801d0fd6) (w 0x23bc400402d810a 0x3904085805f09f6 0x23ec51d82be80c3 0xa1406a805f0436)) (q (w 0x32c0ad811b023e 0x312c0c580610012 0xa7405d802d007a 0x3c941de8df90092) (w 0x2143fd80011c72 0x1fac02782030fda 0xb600e8043001a 0xb401ecaa10fdd)))) (q (q (q (w 0x7600e80850086 0x23fc16a8f390f71 0x38a4429402d96a2 0x72021c0011096) (w 0x26843fa404994a6 0x18609480b6809f 0x1d44055408b81d2 0x2ae32d808d8002)) (q (w 0x2bd4057c2930969 0x20f469e88050f86 0x164c3a9838506ca 0x211c6e18aad0c92) (w 0x1ec43bb88c3005a 0xcc433186fd0ea2 0x20fc41c8841108a 0x340428837106a))) (q (q (w 0x16e4090402d8002 0x1ffc81f80468177 0x1b94057877881a3 0x214432a8d3d1022) (w 0x1c3a057c08510c2 0x17a43368ced0862 0x18145a882d50c02 0xda4057889f05ae)) (q (w 0x19240c5859306ca 0x21c444e8897197a 0x1bf4042885110c2 0x236c32d87b10f4e) (w 0x197c50286630eee 0xdfc40540af8002 0x2ec415c40d78faa 0x2b743e582d30f86)))))) (q (q (q (q (q (w 0x196c37e818b01ae 0x432e86a50daa 0x48a07ec7ed01b7 0x404288691216) (w 0x36c07480ba81ff 0x1406580890fda 0x2bc06880ff008e 0x124016865d0daa)) (q (w 0x2ee068802c815f 0x21c44458cbd1bb5 0x4331877710a2 0x1fc44658f58821f) (w 0x2ec07f84811276 0x1fcc32e86d5021e 0x12401680af00f2 0xb600e85b10002))) (q (q (w 0x2452057c5b10039 0x21409e8f8d1362 0x19408640bb8002 0x101433a410d8fb6) (w 0x3cc426182430fe6 0x1ee442c410f803a 0x212c427810f0a06 0x3cc42618001010a)) (q (w 0x40ae410f803a 0x43c1f885330b7e 0x43e00e865b0f62 0x214087850309e5) (w 0x196c82287b10986 0x743f58f311dea 0x1fca087c02d001a 0x206432284f70486)))) (q (q (q (w 0x43c42b88930ed2 0x1ec43528749208a 0x130c32d865d078a 0x3cc400687eb1dea) (w 0x22e2087c02d003a 0x14bc6838009009a 0x38e458c85311842 0x43c9412381d2)) (q (w 0x139c091412d803a 0x110c4cc4123803a 0x139409680130d06 0x4016801d1ae2) (w 0x140c6d088be8027 0x22408780850026 0xb400780490246 0x200469b87c88027))) (q (q (w 0x38a096c65b0dfa 0x11e45098b3100be 0x4b46c38551077a 0x404487f10fda) (w 0x1fcc1e2873b021e 0x124016800f00f2 0x19457140e38026 0x212c3e8884f10a6)) (q (w 0x2b743e441498002 0x52406b814f8316 0x1e43f980e30112 0x3c024810f0002) (w 0x38e009865d0daa 0x154461084490215 0x1fb409684fb0217 0x21471c80090fde))))) (q (q (q (q (w 0x1a1c024810f003a 0xb6016800f01c6 0x217c31e813b158d 0x4042884910b6) (w 0x1f642bd87ca81c7 0x62c32e86d515ba 0x38c3f680d702bb 0x1a943bb8749005a)) (q (w 0x432e8663078a 0x4e0098049021e 0x16e408f402d8406 0x1a9c39d8159017a) (w 0x471c8937010a 0x4c3f5802d0246 0x1fc206bc049001a 0x8b426784cd172e))) (q (q (w 0xb543fa819d0c02 0x38e3ad80010c0a 0x7404281970215 0x1cec3d880e28217) (w 0x200404286a70cb6 0x39408d80bd0216 0x1a1c00487ed006e 0x22471c893701ae)) (q (w 0x4c3f5802d0246 0xde3ff8049001a 0x6e47218c751ba5 0x1fac02b8f3107e2) (w 0x21401e801d001a 0xb601680370026 0x1fac042903f0079 0xdc01680d7801a)))) (q (q (q (w 0x145c3fc40138026 0x17c016c7f10f92 0xf1439d827a806f 0x33c2d885ac81c7) (w 0xb2072ce39003a 0x3ba406187c900ca 0x433187270012 0x3ba4086410b8fe6)) (q (w 0x42c43088710012 0x3940008e39010a 0x4c00e83fb0b62 0x282072c049001e) (w 0x30c050c7c900ca 0x32c81f865d0112 0x80c024800f01ca 0x396009801d07f6))) (q (q (w 0x404280171091 0x202c082886e802f 0x416000884b10e2 0x193c35d825d0e01) (w 0x290a085c01d187a 0x1eaa086c4c10b42 0x23f42f7410f84de 0xa1c140821b0f8e)) (q (w 0x43c62285030e7a 0x11d41fc84b1189a 0x24140158a9501aa 0x233c2dc85ad0dc6) (w 0x39400e8085019e 0x4c32f8a05001e 0x12d2015c0010092 0x234448183850446)))))))) (q (q (w 0x4f457a85370c92 0x21c4439880b1362 0x198c3bb80851096 0x6f4481410f8002) (w 0x43414383650382 0x1dd462c89731da6 0x2a5c2a381390ac2 0x236c42988fd063e)) (q (w 0x3b4a086c7f30cc6 0x58440941239fba 0x1ddc32d86fd0f86 0x19c385413d8cc6) (w 0x379c36184090862 0xcf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(6,1523767),(7,1523894),(8,55501394686194538435812637581943103502),(9,16644522099),(10,36271907132028932963270696),(11,8043744288722673098816),(12,139104395567159),(14,1966266),(20,14161666199),(21,69521315270121644513304608),(22,100953792367916137067503630),(24,1121499123834839191),(25,9187491959790866931826),(26,8302021234747927298095),(27,100953792367916140154593367),(28,309518863618569940569451634728),(29,9150666050929377599622),(30,105563586428961),(31,9335174024612539981938),(32,995415378846400626),(33,108207347195509928664449062),(34,9187582054323536928882),(35,1035928528602734689),(36,1523758),(39,981847946860093466),(40,6752170422249688784928),(42,4422040709723499891452750527463450),(43,1761313),(44,1139534413333717165),(45,99516339609744),(48,8080367511959618904096),(49,1843415),(51,3813583975953217116623476411659655897726443526),(52,139104932815061),(53,12282208302),(55,8154442781860782784658),(57,6383339152709354840110),(58,9731956782),(60,69521278376633501658013743),(61,9187519004480523280431),(62,9597673518),(64,9150666050926625734753),(65,7600707155339020124207),(66,1581242),(67,11142198244529133592593),(68,1523776),(69,8080381022758501015584),(70,124528657588246130390597664),(72,968390482211733654),(73,8006823787225169404046),(76,15033958433),(77,1139544862318362833),(78,4125806661722910723193016098528404945544478726),(79,6368958884011645846577117779017768),(80,1072111387912058471241662980128),(81,1139547610023682162),(83,76473745587111228132212850),(85,9298167939325395861536),(87,1892538),(88,12282028078),(89,1581239),(90,126457662332999),(91,66194370657973198062354454),(92,8486430116044812189743),(93,8043618171435197358127),(95,11142297327020007612461),(97,1523790),(104,1117019163707187297),(107,102265051471905),(108,61151262878705701179722932541756809263),(109,3772981319487230784781536926752800),(110,1017933926738837618),(111,9335174030109829611634),(112,75263601773401251372195872),(113,69521278336062065973321750),(114,12483534963),(117,842270998262947987),(118,6899906541816393212043),(120,74962256262186367516942428),(122,8338910223693027098675),(124,7261870192064704909931283600498710),(125,8080637777418975797363),(126,460569008726468601657902358560),(127,11142950415492403101743),(128,623997044324401698825640763507),(130,67707889516590668980953120),(131,66196621656182437750923407),(132,510065451919045489337372631072),(133,616563660768578428617878298671),(134,23112771396168288981221110261247537038139628838944),(135,4665508862198290602611857554939951),(137,29319882544340230889340957),(138,14698537099),(139,3925274199448751257291472777364877342654390304),(140,20771499789783863402317223239897890848),(145,5132066191571178679289033853812851),(146,85771571437601),(147,6125740840159916422228289282981920),(148,1261591),(149,76469022639588129984938016),(150,9297807567234043076640),(151,626472622134669104663893647393),(157,102258876735531),(158,38218469241759902767188911654034669600),(159,309519467786268800557179781152),(160,6751801097942783623215),(162,76472896883739457244946546),(163,5050874654340923576474517471977504),(164,69521278246006016277168175),(165,84672194420870),(166,9298086840439994327101),(167,11142481982301982384175),(168,765704855117422638),(171,100616522227758),(172,103371644061222677013782550),(174,65892213201710068814798895),(175,1035920284480225327),(184,34155917976796909860675616),(185,103371644061222679429931095),(186,69520835506133846121111594),(188,842257801975742578),(189,76473450290566367670067247),(191,8486484122404553154610),(196,7464236255425580073083747067961392),(199,76473745551076383328977010),(200,8855446040868395819055),(204,94569476735023),(207,8486511185786510819361),(208,76473745668175471400386674),(209,309519466605546557306485162016),(210,626472924366146536769651859570),(211,508960090113040416),(215,62870452059533946307805231),(224,35737886392352),(225,309519468376605131216293060640),(226,1008911879244202017),(228,1892398),(229,1360113478899417102),(230,1360113478899384334),(231,1360112928808026126),(232,118209782366265),(234,123155772473377),(238,1117019163707097185),(242,100065894088737),(244,911224825362320074575377195025),(247,76171477202666979987226711),(251,9150404777818888462368),(254,139104932864145),(256,856729468851422489244722987090),(257,15033909281),(259,106114751537198),(260,1008924526581522528),(262,614085967374930066595136536608),(263,299616249887948637348582506528),(265,8892344073305359761522),(272,9298140911124588724257),(282,1121514516997644435),(284,8486470663288825004182),(286,8338910223695779127410),(288,102816350888050),(289,139103322169489),(290,819754100241612915),(303,136905372737755),(305,84672462856238),(310,1396146674501828646),(312,1396146674501730326),(316,75264155635162102235725938),(319,76171477238696330990502002),(325,12322933998028954394641),(331,72846267147486191104483442),(338,139104931954781),(339,42041886241352305625470781328904806432),(347,11438017183854142808086),(350,1414163272302936090),(353,9298140883638609731611),(358,50583642456090),(372,623994323614131779302869958688),(373,34155991687204313848209440),(374,1080977166776893472),(376,463901001343385614),(377,614090803521155609590000640032),(379,981901281160552563),(386,106115020251312),(391,216059672625224),(400,594278926746589188017246036010),(405,827042477460455760500823244872),(407,569520124632220564321810636822),(409,968376736503914610),(411,648554084227735584),(412,15101255872),(425,75260244393928289509924896),(427,3800385093794521276433),(428,136352328237113),(431,626465670036393533157133615219),(435,1967619063543171546052846694842374),(438,5030631858814507490390259154739232),(439,963870386151374982),(441,972895730904744074),(442,1121499123834781831),(446,623994323835492708184163844183),(452,614090803299794686204520693792),(456,8154397743114857177230),(457,9335174024612942643314),(458,58491143595847221928563082456961048608),(462,136902151143569),(465,91280983579209279060885518),(470,11806425149670160793647),(471,1035927973074952206),(472,16980123835),(474,1117024661936406575),(476,120960977576075),(479,12987070831176561827872),(480,14429692049),(482,428),(493,116562259992721),(499,123709286916241),(501,8302030246898474532978),(503,11806618804454070616096),(506,139104395993293),(509,136905372737693),(511,14429913271),(513,1139547061543108801),(517,299616249703458678612812840966),(518,136904298954897),(519,34457669766817254566592539),(524,120410819158130),(525,120410953375858),(527,131956832059439),(529,7896134311184134438959),(531,100615851229329),(532,98410049232918),(546,9150593988386933588118),(551,292764765259038737),(553,113809789468807),(558,118211392782471),(561,84672462856327),(563,1540278906820018198),(565,986406528444670087),(566,129666592294580106730151968),(567,72544035498868365467181078),(571,8043748798918967836787),(581,14429905050),(583,1139534415481421978),(592,9298276030114432434290),(595,1558296054712647754),(596,1558296054712647706),(601,102816619495563),(616,104576695600647841765367834),(629,124258908258418),(634,113259361722383),(636,27506014231101416629723153),(640,16711688337),(641,1135012671697158205),(644,83016886444082),(645,72543592885088743304986653),(647,9298086840444423774240),(648,8154438276061863305367),(649,5030631855191235327246594361122848),(650,827020116834392988270629715982),(656,8855364976076176875535),(657,1396198901304148006),(658,1585320401323098144),(660,562985690770702365),(670,1859699),(680,139103322177693),(681,139103322177681),(682,1121523315305283751),(683,53332488683552),(684,102816619323506),(697,16711688363),(704,1504252308690165774),(706,72544146400066922349740170),(709,76473745654655874479030445),(710,9187491978484712587378),(719,63228830932999),(724,1085495067303846033),(725,134155586912370),(726,569508639874070957905364803631),(727,136904298848413),(730,8486326530504804843567),(733,9799065646),(741,1657386792527921200),(742,2434168957718266375670546225823776),(749,842271545871089778),(752,9150449851753615007760),(755,139104933027954),(761,9187564044321865908271),(762,134704335839346),(764,1693419988130267224),(765,1693419988130267192),(771,7626782769406889015699237510258804),(775,101709188038688),(776,37480943623100255049170982),(780,136905641074802),(782,986406529451376754),(783,1103499570611110003),(784,98410317701146),(786,139104932987061),(787,1017928977057505394),(788,30790016974870),(789,842273746773524594),(790,9298280537012527595635),(794,139103322153074),(796,4132543599405718667321),(799,66528238829624),(800,1139534964968824946),(804,1630362445313171503),(808,1121530463204868153),(813,413),(814,432),(815,420),(816,416),(817,424),(826,50583642456143),(828,124259646742642),(829,124259109585010),(830,1121520566459342962),(840,4612122903327518466074),(844,10067517486),(845,224853617901608),(846,104581381537576550012780570),(847,3449143),(849,53332488618016),(850,3547451),(851,28724166703),(863,10335903790),(864,71946777627503729082699564317621436448),(866,9003029041347177382002),(868,63779392733266),(870,4243215057748501389391),(872,4868332967001364479728781003063310),(873,36574175444400187866800160),(874,3547439),(875,9335174029561080512725),(876,1017933926738862194),(877,76473745564587181741637746),(879,12618608887587232473170),(882,792349332072929274772731658272),(883,131945757810735),(884,53332220182560),(885,3547447),(888,126447528566823),(889,14429937710),(892,74962256266689967145156752),(893,1121520564580032626),(899,3547457),(900,75263971167721363864731762),(902,63228831383590),(912,309519165554827403299781992480),(913,1035876298645954582),(915,3481935),(916,3514703),(918,986391135013396614),(921,1139543211977154769),(922,3383639),(923,569518312461471699435135221875),(925,3514711),(926,35738154893344),(929,3416411),(930,842257801707143214),(931,69520134534365949092315183),(932,3514715),(934,7600923335265207566369),(939,8486470650642897723439),(941,12618554794363857715222),(943,8265123215508995792923),(945,8855473062466562695215),(946,3449191),(950,4612194978516896579613),(951,846785747288935166056197447731),(952,9298276038360434098290),(955,3481963),(956,292766414593589277),(959,1099002568590942322),(967,1099002566443196530),(971,13624361099),(972,47834259308566),(973,544971292731113504),(974,102816686727282),(978,100953792421997814362005518),(982,1072111387911702669827462397966),(985,9335169525958097338483),(986,8782565628357388804040473824280608),(987,126456119320623),(991,65894057930196371574030368),(1008,8523364151434700570771),(1022,4169428081453596008465),(1038,1116998823010779309),(1039,1049459124130234482),(1040,463901001410535438),(1041,13651108585133172252722),(1045,1139547610023633080),(1047,8265006121920630620221),(1049,563003285842837578),(1062,7140002459412134470337658932871200),(1075,916145150349553536621353631794),(1090,986406526230118514),(1091,13893034119),(1092,10335952942),(1096,1080987069696835665),(1111,134152969150578),(1113,409871001766641678),(1119,35738154827808),(1120,3383599),(1121,12987052816778052313120),(1124,1532058),(1126,12282159242),(1128,32989308665903),(1130,139104932823154),(1132,981902925864427635),(1133,3481959),(1134,1139534962821079154),(1135,13892796462),(1137,102816283983919),(1138,986391135013363758),(1139,8855085709465080946720),(1144,11806425149669892284448),(1145,8855419025868775497821),(1146,8338910223695174844530),(1148,8043748803866770071667),(1151,11806479223652350337056),(1152,65894058092310014569480218),(1154,118209782169742),(1155,11437526296992653131814),(1156,8855085709464812511264),(1159,26391433527334),(1163,139104596893867),(1166,563016481593065532),(1167,4243215055548873891887),(1168,842267148361449518),(1169,12987435648586110173216),(1170,12550496302),(1171,12987588805058301231136),(1174,10067435566),(1175,3514721),(1177,1823996883291488266),(1179,704545),(1180,508942495779250208),(1181,544988887064903712),(1182,563012081130274833),(1185,12987070831177367224352),(1189,1139534415481356442),(1193,66527433523256),(1195,139103322177743),(1197,139103322218696),(1199,9187519000632232583282),(1201,3481903),(1203,986407080079573106),(1206,1139547609419292786),(1207,123709286916303),(1211,29319845682389375690997777),(1212,950359589014364275),(1213,3449175),(1214,8486511180284925698087),(1215,990912328840626290),(1217,139103053766856),(1224,13893066891),(1225,68727262290012),(1226,98966583853195),(1229,120409073827982),(1232,517964540790104090),(1233,12550627462),(1235,563003285641101341),(1236,1044962120431878259),(1237,66196584758190690435940467),(1238,842273197957398643),(1239,102816619585650),(1243,76473745587107379573063794),(1245,842273747645841542),(1248,3383631),(1249,14698340499),(1251,34155991687204313848217632),(1253,9335174030110500782264),(1254,1139547610090717298),(1255,72540013725840585167134752),(1256,6125540257300004097690147737665578),(1259,871582331471045670604538036256),(1261,76171477238713925323776114),(1266,72544035606949261717733408),(1271,8486340029205837258813),(1272,12765664862997775507482),(1273,8043645193034236928064),(1274,102816619380850),(1275,3481969),(1276,132503701987442),(1277,1135030266030686301),(1281,12987052816778924843040),(1282,3449203),(1283,8855504620655008465011),(1284,986403780940742794),(1285,117660697346182),(1286,614090803521209665983360016471),(1288,8486484158686758821927),(1290,12987642854850899345440),(1291,102816619053134),(1292,9150512868060048351314),(1294,8265123242996786757658),(1295,916145150349553544317935140914),(1310,3800421135786149535758),(1312,896319142465953906),(1313,8080637785666051260531),(1314,120960977617083),(1316,106389641527147222668673053),(1319,139102986346610),(1320,13892763783),(1321,1974318),(1322,990912328974418034),(1324,11476877451),(1326,8486204898674880069660),(1327,14161232019),(1328,1116992767508480032),(1330,120960977617035),(1331,37783138013372382483701792),(1339,1017931725836279922),(1340,12765709902292852490266),(1342,1711436585461579836),(1343,67707889516590669651984416),(1344,102816485294194),(1348,132506252378321),(1349,563003285842821152),(1351,9335151502766045298844),(1356,12987016787981637378080),(1359,123709622509772),(1360,85771571175457),(1364,136352328261805),(1377,1139540460647653546),(1380,7018253522754801555037999665250330),(1383,8338914727844826472562),(1387,120410617782426),(1388,562999986502213658),(1390,11142189240628413808657),(1391,10335953035),(1392,136354543091917),(1394,8080642291464701821042),(1398,136904298438801),(1402,436884901942657053),(1406,1360178899908419598),(1407,1974499),(1409,9150593986729276547159),(1410,990912328639299788),(1411,14161502355),(1412,14698373298),(1416,113809789468811),(1419,508942496047685664),(1423,123323420671536547729367072),(1426,14429593735),(1428,824257699399393415),(1429,856722215075089790352942096410),(1431,118761685926023),(1433,12953452601),(1437,111225344855148633803726895),(1439,1121520017039089872),(1450,1139547609688015048),(1455,626472924403049032116258603184),(1458,277330306866150151540777033775),(1461,963870386151342219),(1463,136904298946705),(1464,132503232192657),(1465,15101239504),(1466,12550815901),(1470,98416425255046),(1472,120960977551547),(1475,777502514082242013876017578031),(1484,1022417731935420554),(1487,8117553800061971415155),(1491,279803768724178326555694850080),(1492,8043645193034236903457),(1493,981886983818403975),(1494,15101288605),(1502,11806997106822568337440),(1511,9799082127),(1514,1558330689396105295),(1527,139103053611165),(1528,136354476007629),(1534,103375480398456633684475911),(1538,12618608822715979284559),(1541,9150593985088197378198),(1546,134702188298408),(1549,12953485483),(1556,96718677764131256539545629),(1563,842273747176341672),(1566,1121528812863414441),(1573,1080969473349263407),(1575,1040450275608289415),(1576,136354475982937),(1579,986401580642394259),(1586,1121496924475957398),(1599,13892796561),(1603,100615649837190),(1609,121510599155912),(1621,139104395952333),(1629,12282183827),(1630,1035951067315855456),(1641,139104597442737),(1643,13892763793),(1645,139104932864207),(1647,972895730300936330),(1648,139103322087597),(1654,1819489987075645487),(1655,120410617757883),(1660,123709823770769),(1661,12953428113),(1663,5756032738067560767504),(1664,16644579508),(1670,6899906535768877908119),(1680,14429937811),(1684,1121499123901980838),(1693,120410684416142),(1695,117659959222411),(1696,101167352037514),(1701,9298172442926432616593),(1707,102814673166478),(1711,12550643862),(1715,12987016787981905813536),(1718,120409074057386),(1729,1135026963334570077),(1731,139103322112157),(1744,79169199677487),(1751,1499200),(1752,118210855911559),(1754,806229005225246854),(1755,14630379595),(1756,139104597442732),(1759,5111736710019457214804648511569964),(1764,53199082445646305766228104),(1767,14698528915),(1768,1135028616763613340),(1769,1135030815786868892),(1770,9150666030035837517881),(1776,1085466478122467473),(1780,1085491220020134100),(1781,1558296054712623130),(1783,1695790),(1785,8855365002463449587776),(1794,9298167934925336166493),(1795,8855364996965891448886),(1808,9298086833846011830353),(1816,9298194954321929101383),(1820,12282208403),(1825,1117016417009008840),(1837,846818694760842776950768074774),(1843,12550594707),(1847,139104395952301),(1871,136904298914000),(1875,1008926177123631179),(1902,1532061),(1907,106390084321065885076029457),(1914,14698340497),(1935,1414163272303001647),(1937,136904298856652),(1944,132506252443793),(1948,309514329703889416103032922159),(1979,7600923328665922953231),(1984,1837521980522823709),(1987,15089999668772650590265),(2000,911161652310523858267926855728),(2006,13208332681419566997542),(2017,13208386727914703872047),(2021,139104597442741),(2029,9335174031759701098680),(2033,79171347423311),(2034,113259362132049),(2045,131955220553809),(2051,12550750365),(2058,69521167673662056447795350),(2064,1135009369000632363),(2078,1040432681274458250),(2079,12282110087),(2082,12282208401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546963 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c0f182230d35 0x204c7c088bf11a2 0xd945fe806713de 0x130c1c383c3173e) (w 0x1cec39385570dd2 0x11e43f98663078a 0x225c65e8fac80cf 0x48c09c806702c3)) (q (w 0x43409e82870216 0x18c42df8655021e 0x74044866311b6 0x269c43d40678fe6) (w 0x1c8a086c8711016 0x43e1438283017a 0x48e4538e310e19 0x58e409831f14b9))) (q (q (w 0x48c0b189a702c1 0x11e4086810f0272 0x140c39e82870216 0x21401587f300ce) (w 0x224000866311b6 0x4c0728049001e 0x11e405e80e28057 0x19e000810b0506)) (q (w 0x436143813d0fd9 0x43e318801d0b7e 0xb4c140821b1e3d 0x29fc0718163017a) (w 0x42c03384790272 0x48e000865d0d4a 0x43c39e86550a05 0x1fcc0828123050e)))) (q (q (q (w 0x214044802b00f2 0x3c009804901ca 0x4c12f801c8057 0x2ec42541058056) (w 0x3cc407e40bb8002 0x125c071895b017a 0x5c3f9802b08f2 0x41400e800f00f2)) (q (w 0x4c07280490002 0xac086810a8057 0x18c400e85bf0caa 0x4140078079002e) (w 0xae00980e50092 0x17cc021903f01b5 0x5fc301864d0ac2 0x38c05e82810436))) (q (q (w 0x42c03384790272 0xac281873d050e 0x41403c87f3002e 0x74042866311b6) (w 0x4c000804901ca 0x1cec0b94017801e 0x1edc06b83c50b5a 0x5c49b820304be)) (q (w 0x740098001001e 0x742d8804901ca 0x78c14981128027 0x2bd439e855703ce) (w 0x33c442401785a6 0x10e04587f68057 0x1fca030c0610fe5 0x4c0158c510086))))) (q (q (q (q (w 0x2c12015c00f01d2 0x259c20d844517e2 0x4c000800f019e 0x1fb400b87e68087) (w 0x1ba43f883c30ffe 0x74529808918a2 0x5e000802b0086 0xb4c0c586c10ef1)) (q (w 0x22400b88511022 0xac00e800d14a6 0x19a200bc0130cba 0x54c60582850bea) (w 0x3fc3208047026e 0x293c5298e6f15fe 0x10432e86d5003a 0x33c0008013002e))) (q (q (w 0x2aa015c3c1001e 0x62c56e40438782 0x294c42888710fb6 0x741e080430056) (w 0x432e86d5002e 0x2eac6d8402b8112 0x11d41fc8201008e 0x3443df847908e2)) (q (w 0x33c1e287490002 0xb4c31081d08087 0x214440886e50ebe 0x214044802b0086) (w 0x3c32d86fd002e 0x19a40a98c148057 0x130c1438e6f1a82 0x11c501812b0006)))) (q (q (q (w 0x2243f9865b0ea2 0x7471c8aff11ea 0xac009800f002e 0x10c06880fe8087) (w 0x197436a801d14a6 0x40fc0464043801e 0x196c00b804303ba 0x3fc5294043801e)) (q (w 0x10c06887bf0902 0x197436a8017003a 0xac3f98001001e 0x150c32440178fee) (w 0x181c23c85f90b2a 0x19a45448de90c06 0x4c00084e512fe 0x86c13f402b803a))) (q (q (w 0x4e40f0802b170e 0x3ddc09d81cf0396 0x4042884910c6 0x196c3d38aff175a) (w 0x3fc33187770d4a 0x294c77a865d0daa 0x30a015c013003a 0x1b5401587ed029e)) (q (w 0x3c5298ef50cba 0x1542015c01d002e 0x4b4021cd870e66 0x1ac82280890fda) (w 0x11e007801d002e 0x256c0368b710125 0x3cc41f885530012 0x4c46e801d207e)))))) (q (q (q (q (q (w 0x2ec0ae87ec80cf 0x19c6e8849a80f3 0x1043db853316e6 0x12403c8f3107e2) (w 0x401580470112 0x4c00780170a76 0x7ac27c4017803a 0x5e05780168057)) (q (w 0x1f441b584c912ed 0xaa023c84f10b2 0xae44a87e51c42 0x140c16190210579) (w 0x80c00b4079810a 0x2eb477a803c8117 0x5c3f580850116 0x21c2c0408d801a))) (q (q (w 0x1a9c32e87290daa 0x216c42f87d31eee 0x502043c001010a 0xb5400687eb1b42) (w 0x21c02187ed1002 0x23403590450fda 0x3400b87eb0116 0x19c5504043803a)) (q (w 0x2242d88aff0f6e 0x1fac04580430092 0x19e00e800d002e 0x15c035c3f11c85) (w 0x5c02180671ba6 0x2a8400e808b011a 0x5e00b80430112 0x4052021c2a50a49)))) (q (q (q (w 0x19e067841b0e12 0x2002043c4f111a9 0x294c101800d14ce 0x7404380890fda) (w 0xfba043c013002e 0x235427686db050e 0x2bfc03380890406 0x196c37e80010b62)) (q (w 0x5c00e8013001e 0x1ed2033c7ed010e 0x80c009800d2042 0x22fc0f18a670112) (w 0x21c3f680670a06 0x80c00680850cba 0x740098a530112 0x21e0a3887a80cf))) (q (q (w 0x80c06f83c1008d 0x4c00e801700ce 0x11e000884b10a2 0x11c3f984270291) (w 0x11e0078e3900ce 0x1f643ed83530fc9 0xf04043818b15ba 0x19c044820301be)) (q (w 0x74024865d0daa 0x22e00b80130002 0xaa046c18f1399 0x38e40338089084e) (w 0x68c44f800f0002 0x22c04680870316 0x80c006853b008e 0x4c00b80670112))))) (q (q (q (q (w 0x3c00080491c72 0x26da015c01d0b62 0x179c3348aff0cf2 0x5c009800101be) (w 0x299c03c4001803a 0x197435287ed0002 0x4c006802b0092 0xae03380890406)) (q (w 0x78c352818b013d 0x1cf445f865d02ce 0x5c12f802a808f 0x1143624067803a) (w 0x2a841f8803316e6 0x14ec3f6804700ae 0x1240078089001a 0x19c00085030026))) (q (q (w 0x7400b802b07f6 0x600e85b1010a 0xb24000400d855e 0x4e1198000801f) (w 0x200bc5db0001 0x3cc000401d81ee 0xce16080008057 0x2022c0e70001)) (q (w 0xb14000404781de 0x19e16580008093 0x203cc2c70001 0x9040004085935e) (w 0x22611d8000810f 0x2045c1950001 0x189c00040939346 0x2ae3158000813f)))) (q (q (q (w 0x2057cb750001 0x1bec00040bb960e 0x34646480008187 0x206bcd210001) (w 0x1e3c00040db9cce 0x39e075800081cb 0x2074c8af0001 0x3ec00040eb81da)) (q (w 0x3be3a3800081db 0x2079c7570001 0x5e400040f79dba 0x3f64d6800081f7) (w 0x207fca450001 0x2e04000410598ae 0x43625980008217 0x2087cac30001))) (q (q (w 0x238c0004113a00e 0x4b64fa80008247 0x209dc9f90001 0x33bc000413d940e) (w 0x51e50b80008283 0x20a4c81d0001 0x34a4000414f91ca 0xc6018800082a7)) (q (w 0x20aecd570001 0x156400041619612 0x596520800082c7 0x202cc0590001) (w 0x2a04000416794ee 0x5de11e800082df 0x20bcc3b10001 0xccc000417b82f6))))))) (q (q (q (q (q (q (w 0x60e6b6800082fb 0x20c3c72d0001 0x1d14000418b9242 0x64e3798000831f) (w 0x20cac9250001 0x357c00041979322 0x6764dd80008337 0x20d1c3750001)) (q (w 0x11ac00041a99a1a 0x6ce4cd80008357 0x20dacc370001 0x82400041b98f3a) (w 0x3600681188003 0x226445686911029 0x276c004411990ca 0x29920ddc41b159e))) (q (q (w 0x106c0dd862f0cf2 0x227a0ddc6d90efe 0x29843f741bd905e 0x20f45458846838f) (w 0x69c40541cf9c0e 0x1b5c17b41d18a16 0x373c4d541d388e2 0x64c00e819511be)) (q (w 0x76626589a083af 0xdb44f286cd10e9 0x1fac1c484810da6 0x1fcc0bc8a53141a) (w 0x294c1ca41db8326 0x1d443f981db03bf 0x1dba0edc1930cb6 0x21c418f8823080a)))) (q (q (q (w 0x20fc0f8c8971116 0x197c4bd8a0503b6 0x64c0eb87f31bde 0x2ea424086cc83b7) (w 0x3dc506819f0e9a 0x8820cfc17914a6 0x101450c41f39bde 0x7cc58184810a3a)) (q (w 0x76c6f787f3033e 0x28140f881d70326 0x1fac6f7865f12f6 0x67e0c987f303ae) (w 0x237c08e8dcf0b75 0x86c03c41d7803a 0x4841ac850903b7 0x5e40cf818f00fa))) (q (q (w 0x294c4e741f18fd6 0x196c3a88a0313e6 0x7d62658dea83e7 0x7cc44988791032) (w 0x1fac0f880d5008a 0x64c3f983c50e92 0x1fdc0bc8def03ae 0x1d440ef87f283e3)) (q (w 0x37bc0c981f10cb6 0x2620efc7f703ae 0x2bc09241f182f2 0x47435f807d002e) (w 0x67e0ef819f1112 0x27ec0c98a5301e1 0x75c0cf8def008a 0x3c63fb81df03e2))))) (q (q (q (q (w 0x3c40a78a530075 0x32c03e81208077 0x7d4406414f83ba 0x202a0cfc87d10da) (w 0x1fea0ecc86f03b2 0x8340ec83c714a6 0x2ac1e28749033e 0x11c00480cb02ae)) (q (w 0x53c06a80450056 0x1b220a7cdef0326 0x101436685470c66 0x198c0bb853711b6) (w 0x225c18f888b0a76 0x2274438815790fe 0xec6f7814f03bf 0x47201dc0f10326))) (q (q (w 0xec0e280b10126 0xda01dc0f10166 0x28240828d3b04c6 0x1fcc00781950316) (w 0x64c1e28729003a 0x2d43cc40379bde 0x6cc1fc80bd0fe6 0xdc001807d1412)) (q (w 0x1fdc00e81931bde 0x17c03a802c806f 0x37bc1e287290242 0x1cec0b981930fe6) (w 0x1fcc01b8def078a 0x2852016c18f0326 0x294c04680b59ff6 0x1f409080bd02b2)))) (q (q (q (w 0xb43a8873b000a 0x37bc29d865b078a 0xdc0c987f30076 0x1f62948800805b) (w 0x1fec3f38a490fe9 0x294c32d8751008a 0x1fcc02280d503b2 0xdc0168def0326)) (q (w 0x4164fd804e81e3 0x294c04689fb05d9 0x64c01d853b01e2 0xb40238045006e) (w 0x46a016c7f71bde 0xf1439d87f302e6 0x24b2078cdef0326 0x1cec078809302e6))) (q (q (w 0x37bc0c987f3078a 0x9c039813681e3 0x23d4019801702a2 0x1d408f853b0186) (w 0xdc0788193024a 0xac022803b005a 0x21c201dc0d1008e 0x2044445889f15b2)) (q (w 0x34406a80450076 0xb40f880371bde 0x138420c84ba805b 0xee1828244806f) (w 0x282a078c181001d 0x33ec1038dc90036 0x374c37c80750d32 0x142203ac19302f2)))))) (q (q (q (q (q (w 0xb403a835901ea 0x2f40ac853b008a 0x1cec3f58009125a 0x37bc0158047078a) (w 0x64c3f980d1003a 0x1ff43e4407594a6 0x1fd43f887fb0ff2 0x22246f781d701eb)) (q (w 0x49652981930fe6 0x1d243f889f10fe9 0x53e06a87f3078a 0x64c092801d1bde) (w 0x4dc0a880f48317 0x294c0618def0fe6 0x64c47a80170066 0x11c00e853b00ea))) (q (q (w 0x546092802b0316 0x9e013807301e9 0x205440987fd0f95 0x9c34c837d15b2) (w 0x1fcc3f887f502a2 0x11c47a80170066 0x62c52980a70056 0x1d429d8def005a)) (q (w 0x49406a801d008a 0x24f43e940278326 0x4940588092805b 0x21aa013c1c9004e) (w 0xb6432885b005a 0x1ce508811712f9 0x200203ac2870851 0x1bc413640a794fa)))) (q (q (q (w 0x87c144826c8163 0x45e308870c81eb 0xbc40b481850029 0x15842e540159042) (w 0x48c12e8fca824b 0x50c4874151826a 0x198c4b181ca82d3 0x3e607c84668317)) (q (w 0x43a0c7c05f0315 0xcc122803b0baa 0x272019c17b015a 0x6fc3cd81c102d6) (w 0x1d947e18a050b3e 0x3d408b81850cbe 0xee32e86eb0286 0x241c138822b1265))) (q (q (w 0x7b46768015051e 0x1b5407a803b039a 0x45c0c6865d0dd6 0x197c3b28fc30696) (w 0x4200ac1430e1a 0x1bf42b088c11382 0x460f688f105d6 0xee151815502a5)) (q (w 0x11e4143855502a5 0x2761e38a990022 0x2b606480bb0fc1 0x24e458b87850311) (w 0xcec4d440c98cb6 0x2bf40a940f582b6 0x443ae82870daa 0x2472008c1ed013a))))) (q (q (q (q (w 0x2d942fd82f51e72 0x1e9c1e2892f1186 0x197438388ff0cb6 0x3e1c0e0409d8c0a) (w 0x24bc58f809d117e 0x4cc316409d878a 0x43e0a985f302be 0x49a099c115190d)) (q (w 0x1240c0800901b6 0x1eca06dc19d004e 0x4e02c81230026 0x227444989431161) (w 0x46c010808280b3 0x24c0a54127823a 0x1fda0a5c0d7164a 0x11c423c815583a2))) (q (q (w 0x56e03c8b7d12f2 0x216c43089f31acd 0x5ae122807882bf 0x56e312815b000e) (w 0x220a5c14b0fe5 0x744e189ab0356 0x61619d847682f7 0x1fea0c4ca5f0471)) (q (w 0x3340e9847902aa 0x11e407041558126 0xee418b40e1834e 0x373c03489830012) (w 0x1a40ad87fa80d3 0x1fcc013853d00f6 0x56e002816a80d3 0x11da034c62500d2)))) (q (q (q (w 0x11c049833b019a 0xe7c335418d803a 0x914052811116aa 0x63403480af17de) (w 0x14f401387f300f6 0x49c01340698c4a 0x4203dc03b021a 0x217443f87d700ca)) (q (w 0x46448886d1106 0x2407a8585189d 0xec0868011015a 0x460a5802700d2) (w 0x44c007801d02a9 0x312c3f981750302 0x2174070887e80d3 0x47a052c86d1106))) (q (q (w 0xac00e800911b2 0x294067848b015b 0x224400880690172 0x2daa008c0270296) (w 0x3f2034c00900da 0x57c0f6818b0302 0x1e45be812100be 0x1a400387fb1b9e)) (q (w 0x3dc1e2892f004e 0x7d43fb406982b6 0x743fa87f10fce 0x114407b806901aa) (w 0x36d2034c3c50e92 0x1e400280270106 0x762052c16b000e 0x62c19085210b9a)))))))) (q (q (q (q (q (q (q (w 0x11448080fd0302 0x224405280d5003a 0x1a601380691896 0x1e4004803108c5) (w 0xa1c5de40a59976 0x3540238901207a 0x434013817b014a 0x183c81e40a58076)) (q (w 0x35400e80471202 0x4340528c4b00f6 0x197438380690076 0x18c4013853f0c4a) (w 0x6040c740118022 0x5d2034c00f02ba 0x4420f407b8302 0x1db44304011804e))) (q (q (w 0x1f2052c85b10d6 0x1f9a03ec0a503da 0x9c3fd807d01ee 0x4d40cc40118022) (w 0x1f603c800f048a 0x7b403440a5800a 0x1c408e40af8fde 0x2d649780b48173)) (q (w 0x2c5c0a68d670379 0xba41e28119125e 0x1eb2070c04513f6 0x3d602f80cf0dce) (w 0x17c07a86d110c9 0x44632e80cf120a 0x227a09acd3f1621 0x65c008414b8192)))) (q (q (q (w 0x30a43f341558012 0x220adc8010ff6 0x2bc013415d832e 0x56a057c1550ff6) (w 0x4720aac65d0e0e 0x2be00880af00fe 0x217a0afc0cd11f1 0xe4202ac86100aa)) (q (w 0xf6c33581af003e 0x48c07e86230362 0x1fec49c82871fb6 0x57c03f802b004e) (w 0x11c3128245003a 0x5fc13389d6803f 0x19ac301890f0986 0x3f40d889170302))) (q (q (w 0x7c62589090246 0x9141e2892f00aa 0x11406a86250b6e 0x24c0af87f3008e) (w 0x44057801d004e 0x2254171880e803f 0x46402a89a1162e 0x57c3f9801f13f6)) (q (w 0x7402280d50022 0x7e01380af0126 0x7c4438093015d 0x1fea008c0990022) (w 0x7e01387ef03ee 0x1fe6d780558022 0x197436a818701b5 0x2be3fd805500fe))))) (q (q (q (q (w 0x21e4437820f10d9 0x1fdc040853f02e2 0x15400880270222 0x2be3fd80af00fe) (w 0x2206dc0f51209 0x202028c02700a2 0x2f46288e5b0b6e 0x1cec06d80511622)) (q (w 0x4401383c50cba 0x15403f80af0266 0x20429f820e80a3 0x2264455888f1106) (w 0x4cc32e805101b6 0x9c03f80af0742 0x1972028c0550022 0x118c625805f0f5a))) (q (q (w 0x14406581210fde 0x1a8a028c055004e 0x1fe4308df313e6 0x742040c60f07fd) (w 0x2cac43f40af98a2 0xf143a480af01b7 0x35401381ed0102 0x74022807f00aa)) (q (w 0x102a03fc01100a2 0x2264455888f11e6 0x7406a807f10ea 0x11c004800b008a) (w 0x221c00880510056 0x14401580470012 0x22005c09900aa 0xf12008c00f14b2)))) (q (q (q (w 0x16c40c4405188da 0x373c0084055818e 0x13241b384a680ff 0x3041e186cd080a) (w 0x1fc43fc87f51002 0x1cec0ac8a150fd6 0x2061e2892f0e92 0x2be3f5891f0ff1)) (q (w 0x1fcc32f8a05143e 0x15403f85b103b6 0x15600580270022 0x3fa03fc5b10015) (w 0x30626186df07f2 0x31e3f98c5103dd 0x14001807d004d 0x1fca02ac05501eb))) (q (q (w 0xc462887f7016e 0x14c0908183017a 0x122c4d58a4301da 0x1cda029c0551b9e) (w 0x45c44040b7819e 0x2f40d480e30302 0x1efc43f40e38272 0x12c10d811302fe)) (q (w 0x38c0908c6500da 0x11e40a9864d0c06 0x19542bf8c3d0546 0x2272071c5b1021a) (w 0x7740ef40fd82ae 0x2405b80e30223 0x2de2d880271976 0x54c00781ad0b15)))))) (q (q (q (q (q (w 0x208c3eb40e38346 0x287c1e487dd0fb2 0x38c07e865f140a 0x281450f87a5077a) (w 0x11dc1e2865f0e52 0x86c02f80250046 0x32c23180790242 0x2de65d85b1016e)) (q (w 0x38e06785b10e6d 0x31942bb85a9026d 0x3cc11a81010106 0x9c07180070112) (w 0x38e48280cf0016 0x7ac3f1809d0fa9 0x197439487ad0a2a 0x3a9c459409d878a))) (q (q (w 0x14fc04e88711116 0x11dc39b8bcf0632 0x27602f8daf019e 0x38c04e85b101e5) (w 0x2dc2df8027120a 0x276005805500a6 0x233409b808b00cd 0x28450f408b8062)) (q (w 0x86c0ce806d10ce 0x281404585b50242 0xa74151865d0cbe 0x2dc01385b1021e) (w 0x274005805500a6 0x1b42d8811080db 0x2c02a8053013a 0x1fbc143833680db)))) (q (q (q (w 0x1440ef408b82a6 0x8c23b808b0b62 0x32c2318121004a 0x14c05b806d000a) (w 0x16005802700aa 0x14011c5b30015 0x965be8078800b 0xc7c07c4051822a)) (q (w 0x11c00e818480a7 0x1b6348880e80ab 0x217a02ac0cd00a9 0x22e430885b1592) (w 0x19543fc85370029 0x20140fa883c802b 0x22a04ec83f1072 0xf143a4809d002a))) (q (q (w 0x5606a801d008a 0x2cba036c2cd00d9 0x155c23c806d07f2 0x544fd869d143a) (w 0xf143a4808b0126 0x5606a801d008a 0x1fcc59580af03b1 0x1fc00a83c50e92)) (q (w 0x7402280d5004e 0x11c0564015800a 0x1b600a8005019e 0x1d2450e804f033d) (w 0x854047407f878a 0x146c3df8071005e 0x1d240cf820d077a 0x6d4655805d078a))))) (q (q (q (q (w 0x360c73781a30332 0x24c03f84c301b6 0x5403683c50e92 0xac06a800b004e) (w 0x8c002801d008a 0x3b44d540058132 0x12c007400b9b9e 0x565e7811c801f)) (q (w 0x3812011c0d70021 0x101433a80f70176 0x5e43f988711116 0x202017cdcf000a) (w 0x373c01780b50b62 0x1fcc1e28011012e 0x14059802302f2 0x4400180a48023))) (q (q (w 0x4600280b3004e 0xcc20f40238126 0x248c50e402f8166 0x24bc592802f13f6) (w 0x140138055078a 0x4400e804501aa 0x4143f940238046 0x74022802302f2)) (q (w 0x46002801101aa 0x14400481070241 0x3f0a011c45d022a 0x6443b186a30b8e) (w 0x1fec4268073039a 0x197436a83c5125e 0x16cc4fd865f0eca 0x24a017c12100be)))) (q (q (q (w 0x44068801d02be 0x15605981348067 0x1400880330012 0x4841db814080bb) (w 0x17400880510176 0x1762db801080a3 0x3dc03c8b7d005d 0x4402a8c7f02f2)) (q (w 0x2cc019802700a2 0x154052805d000a 0x4400280b3004e 0x11408240118066) (w 0x1fcc00880d5003a 0x46002803302f2 0x34fc0638501024d 0x46c02b81790166))) (q (q (w 0xce007807c805f 0x15c013800b005d 0xbe0088005023a 0x75402d8c1b01cd) (w 0x31fc5be80b303ca 0x474010802f032e 0xbe00880050236 0x27ec06a804f126d)) (q (w 0xbc0bc801d008a 0x1f92002c0050022 0x46227873d19fe 0xeba017c3390009) (w 0x13e3f787c903d6 0xbc06980330241 0x2a403c402f804e 0xbc028c11b0067))))))) (q (q (q (q (q (q (w 0x5b45448b5e80ab 0x54c41589cb0afe 0x9c01d82a3083e 0x10fc04d852c8077) (w 0x123c272835f0c3e 0x2f4007812080b7 0x16c402d87f302b2 0xf1439d801307ea)) (q (w 0x14013810d0076 0x4e0188066801f 0x27444ca818101d5 0x99429482e10fce) (w 0x364456403b84a2 0x5cc0cd405b90f6 0x14a401d87e70a7e 0x7043f9818700b6))) (q (q (w 0x2b7c625802d11ce 0x1b541e2873b0e52 0xce432d87850cba 0x1f9c6d08528805b) (w 0x1760cd803b9002 0x17201ac0350075 0x16c401a8159017a 0x1cec01687ef0fe6)) (q (w 0x2456f800f078a 0x9c00280550672 0x1a2007c0551976 0x9c63f85b31896) (w 0x243a016c02f001e 0x312c03381390302 0xa8c2d9803102a6 0x32ec004810d1622)))) (q (q (q (w 0x3a017cc7f004e 0x664033403182ba 0x22406282811552 0xb40178031000e) (w 0x49a003c027001e 0x1a001c0b90006 0x114c001400f81ea 0x9c003800f0196)) (q (w 0x1e0f48dd48007 0x34a007c0630009 0x84059800f0066 0x792007c11b023a) (w 0x2334007800300a2 0x34fa016c11b15be 0x20c02580570026 0xb4013811b0042))) (q (q (w 0x4e0078003023a 0x4e42cb81250abd 0x1fbc1d1812f00b6 0x16c402f87fb1896) (w 0x4c0ac875b0632 0x2c29e80bd000a 0x474016811b00ae 0x1b54353873b0e52)) (q (w 0x9c32d87850cba 0xe0078003126e 0x46c08e80210049 0x24c001c003032e) (w 0x3cc409e866a8017 0x1fcc3fa89a10986 0x1c2f0400f95c2 0x1ca462585130382))))) (q (q (q (q (w 0x1e1432e86d50d4e 0x134440040078cb6 0x740a740138fea 0x9600280630006) (w 0x92016c00519b6 0x90c007402f8b66 0x14001801d01aa 0xf462581c6800b)) (q (w 0xb40228027000a 0x221c00540058006 0x5e4012802f000a 0x3e49c87fa800b) (w 0x1d2406680130fe5 0x1f9c00583c514a2 0x7402280d5000a 0x1fe2001c0250006))) (q (q (w 0x25ec34f802700a6 0x179c0d040058eca 0x4e001803e8017 0x33840558b2901dd) (w 0x2cfc54f84690ee2 0x19ec0378a89052e 0x2bfc09d809f01ba 0x21401381630b62)) (q (w 0x106c24740258006 0x74096402d803a 0x382018c003005f 0x8408e403381aa) (w 0x740018161002e 0x7408d40359a7e 0x143aa4035806a 0x2641e381cf142a)))) (q (q (q (w 0x163fd81290fee 0x1fdc04c81090ff5 0x104334403b98a2 0x4e00185e70026) (w 0x324c30c8651174d 0x207c56b83170986 0x106c30e895f14aa 0x15c0018027003a)) (q (w 0x200439087f4807f 0x1fec02b8027007e 0x1fc43f787f70026 0x18743cb8ae48027) (w 0x4c20f403f803a 0x4c46dc4013804e 0x179c312800b0552 0x1732025c0130006))) (q (q (w 0x52a028c1ed078e 0x32443d405383da 0x1460f6805300a2 0x14fc01a80330009) (w 0x26402587fb00a2 0x1fcc01387ef0c62 0x70c43d40058026 0x1fec3f5800510e2)) (q (w 0x1fbc00180990096 0x42c6db4005804e 0xc3c38c832b06ca 0x130c1c6843506a2) (w 0x2e9c59d8a99138e 0x27040f68451078e 0x27dc382892f0dfa 0x1fc402b88f10e06)))))) (q (q (q (q (q (w 0x9c3f7853f0fee 0xbcc3fd800506b2 0x1401387ef00ae 0x9c00283590076) (w 0xf0c20740058fde 0x2a2c4a1883314f2 0x20043fa83bf06d6 0x196c1e287510e92)) (q (w 0x4e02b84510006 0x1fc400180df007e 0x1d4402140338fee 0x25b423c8c050e6a) (w 0x2c4e682a907f2 0x18e4006400b8fe6 0x152c1df80bf08f6 0x24bc36a8765027e))) (q (q (w 0x197432f831f0286 0xc40087f9078a 0x16fc00587eb004e 0x2643f9813b15fe) (w 0xc2d887ef0066 0x2e3fb87f1000a 0x1fe417081430019 0x12006c73d1002)) (q (w 0x2f404840338b62 0x169410d85f50c52 0x190433586690246 0xd600180270032) (w 0x14ec01a80130fe1 0x1fac001803f0082 0xd6400280330fee 0x30429240138016)))) (q (q (q (w 0x31443f987f70132 0xf1439d865b0ea2 0x1400580130b62 0x196412b8dbe8067) (w 0x280c0f183870876 0x1fdc49d863f12a6 0x1d4402c873d0382 0x25f201dc0270cb6)) (q (w 0x86c13687ff0256 0x6432e86eb0246 0xe2021c0270b62 0x1fdc3f888011186) (w 0x79c29f805912a6 0x1cf40e0803b0ea2 0x9c2df80430cb6 0x314404c80330fd6))) (q (q (w 0x2c1ac80130fe6 0xce4002c7ef000a 0x4e05c836e8017 0x1fbc0aa80030145) (w 0x740138dcf03ca 0xd5a019c005175a 0x1fc43e487f903d6 0x9c3f780330b62)) (q (w 0xce3f5800516de 0x7943f78013000d 0xcc00e80271b9e 0x6ca003c0050672) (w 0xc441bd8d3f009a 0x13944a58de90936 0xc00e8037005a 0x6ec0098010805b))))) (q (q (q (q (w 0x16c45d6853b005a 0x7940198359000e 0x1fbc001801d1b9e 0x2352003c027000a) (w 0x107c1c9849712b6 0x49a009c003004e 0x66c576802d9a7e 0x196c37e815b008a)) (q (w 0x143f780130016 0x3dc01e400b804e 0x2f54068401383fa 0x130c0538033829a) (w 0x2bb43fa87fb081a 0x1d2432d87b10fde 0x1c0028013078a 0xb40cd40138016))) (q (q (w 0x15c009803d008a 0x3782005c0270016 0xe6c32185df0b52 0x19e479185330d8a) (w 0x2bfc79883f10426 0x13a009c0030276 0x2c2d8801309ea 0x2e0038005004e)) (q (w 0x7a009c00f004d 0x6dc04a401f8016 0x180c6dc866719a6 0xc5c23c83610c7e) (w 0x2b841f385530ffe 0x1fbc0018635025e 0x7c02b8359000a 0x40c019402d8016)))) (q (q (q (w 0xeb407b87f50fce 0xf1437e87490ff6 0x1fbc00f802d0cb6 0x2c1ac8007004e) (w 0x48c10d80b0803f 0x197437580270032 0x16c41ac87eb0033 0xca016c00b003e)) (q (w 0x1fd40088f310986 0xf1439e874901ee 0x1c01387ef005a 0x2c002801f06b2) (w 0x2a846e9806a8023 0x4401680f700ae 0x14003800b003e 0xc01780058fde))) (q (q (w 0x11c5cc8144800f 0x33c03c80ab0502 0xc002808502fa 0x3c14381b88017) (w 0xc00287ef004e 0x5da008c099001f 0x16c4005853b0062 0x337a005c003000a)) (q (w 0x59407284a10c8e 0xa0402380091732 0x5f406780790156 0x5da00fc003010a) (w 0x2c00f800715fe 0x1e00180050022 0x5da005c0030259 0x2140128aff02c2))))))))) (q (q (q (q (q (q (w 0x1e0038003000a 0x114049903f1541 0x14003800f0016 0x1e2db80058fde) (w 0x7408a84530011 0x1fec33e82a68013 0xa4004808d034a 0x9c2f389cd01d2)) (q (w 0x2600185b30a76 0xadc42389931085 0x180c261865d0dd6 0x2f401485ab01fe) (w 0x3ec03c84530436 0xe840a3801d022a 0xc2d9853b004e 0x1400387ef0012))) (q (q (w 0x312c078890e8017 0x11463f85af00e6 0x16cc1d0814702b6 0x196c3a886fd0006) (w 0x143f780090016 0x51c3f58007004e 0x2600280030742 0x51c00483590025)) (q (w 0x1fbc00180050742 0x51c00483590032 0x1c00180050742 0x141d081470fd6) (w 0x34013400b8006 0x51c003800906b2 0x1fbc00180050742 0xe840a387eb0016)))) (q (q (q (w 0x47a003c003000a 0x31fc67c83e30a22 0x3dc4ab8aa100ee 0x1400380990fde) (w 0x58404381e48013 0xe840a3800b803a 0x360038003000a 0x1fbc07b8d4b1541)) (q (w 0x2400280070132 0x5240914005801a 0x9e2003c005004e 0xc4af841b15ae) (w 0x3600e80608013 0x1fdc00689fb0aad 0x22006c17918a2 0x14042874009803a))) (q (q (w 0x16dc07b87f702f2 0x1dfc547400f800a 0xfa008c67d0bce 0x4e001801d0046) (w 0x59c35180151fc9 0x14ec008801313f6 0x66007800301ee 0xfe47f184a910dd)) (q (w 0x1d0c23c8b25165e 0x198435185570126 0x27ec00c801f81aa 0x3c29d80110026) (w 0xcba00cc00301ee 0x8e427580bd0436 0x287433a80d507f2 0x2cc00c88711116))))) (q (q (q (q (w 0x4400989fb004e 0x1407b800f0a76 0xf543f240198006 0x16ac30186a31326) (w 0x31fc07d8b110052 0x3dc4fd853b08ba 0xdca011c0030ff6 0xc0b3855708f2)) (q (w 0x27ec29d80230056 0x16cc011c7f701ee 0x3dc00880130032 0x46007853b0006) (w 0x225c43880651479 0x9c1ce850f0fb6 0xc29d80c301ee 0x1400887f302f2))) (q (q (w 0x2f415b4011801e 0x3ec03c84530436 0x197c34f801d022a 0xc0088027001e) (w 0x1fd477387c8801f 0x1fec28088010fee 0x1d4400885b3001e 0x3e00281790cb6)) (q (w 0x21c4000828b0fb5 0x3402000c7f5124e 0xfc00089fb02a2 0x1c9c32d875101ee) (w 0x1fec01380050cc6 0x16c42db80018006 0x4e001803e8023 0x19ac01a85d51665)))) (q (q (q (w 0x143c00f80148033 0x10400c89fb0fee 0x1407b80010026 0x3c008853b02ce) (w 0x50c29140018006 0x1fe410d85f51816 0x1a7c00384030c82 0x4429d80270cbe)) (q (w 0x1400085b3001e 0x6ec01140078006 0x14ec00085b3000e 0x3c05980030022) (w 0x3dc007800d000a 0x242c64001800a 0x108a003c0030b6e 0x16dc013801d16de))) (q (q (w 0x3ea004c005000e 0x46c08e8d3f0042 0x3600280b30006 0x3e18380750091) (w 0x20043f38ad90fe9 0x3406a80118fe2 0x16dc00381790012 0xfaa003c00501ee)) (q (w 0x3a7c33e852f12de 0x42004c0030922 0x5c00780bd14a2 0x74023857311ea) (w 0x5e400680d50056 0x3dc003853b0012 0x3722003c0050006 0x5bc00d81370422)))))) (q (q (q (q (w 0x1c40cc811f0013 0x24c6e986f919f6 0x16dc006802b003a 0xc07b80270b62) (w 0x229a007c00502f2 0x5a423788a51f42 0x5bc1838181050e 0x78410881370492)) (q (w 0x47c05e801b1b92 0x3dc37c8cfb00e2 0xef405981790006 0x2b8418b842d1c86) (w 0x9c32d8785000a 0x460038063001e 0xc240b781e100f5 0x2cc00180271a02))) (q (q (w 0x24c00883f1000a 0x374c721802b001e 0x5e407b800d003a 0x3e003800500c6) (w 0x3c2d98d4b0769 0x5e4006801d001f 0x9c000800700c6 0x2cc3f5800501ee)) (q (w 0xc0054001800a 0x2e00080050166 0x31fc0cc80090125 0x9c0cb8cd700ee) (w 0x1400180f703aa 0x31443fb82210002 0x15c0bc8cfb0a02 0x1407b81d50016)))) (q (w 0x1c00740018002 0x5e407b800b0002 0x9c00280b30fd6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h55 h59 h61 h76 h79 h80 h94 h95 h111 h117 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have good : Claims4 f s2546963 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3939 u12 12) u76 76),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1212,Z2070,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u79 Z346 79),Z4118,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1390 u95 95) u123 123),Z2229,(R u63 Z3269 63)⟩,⟨Z675,Z1630,Z2376,Z3616⟩,⟨Z1023,(R u34 Z1906 34),(R Z2696 u114 114),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1241,Z2109,Z2998⟩,⟨⟨(R u1 Z424 1),Z4154,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1427,Z2281,Z3335⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1764,Z2453,Z3680⟩,⟨(R u18 Z1081 18),Z1958,Z2768,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1280,(R u98 Z2148 98),(R Z3096 u59 59)⟩,⟨Z532,Z1490,(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨Z934,(R Z1795 u97 97),Z2597,Z3733⟩,⟨Z1140,Z2014,Z2871,Z3883⟩⟩,⟨⟨⟨Z306,Z4070,Z306,Z306⟩,(R u82 Z1329 82),(R Z2191 u59 59),(R Z3201 u61 61)⟩,⟨(R Z640 u15 15),Z1515,Z2356,Z3564⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),Z2647,Z3774⟩,⟨Z1182,Z2045,Z2912,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3946,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1217,Z2080,Z2969⟩,⟨⟨Z373,Z4123,Z373,Z373⟩,Z1395,(R Z2247 u12 12),(R u63 Z3273 63)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2380,Z3620⟩,⟨Z1037,(R u34 Z1917 34),(R u53 Z2710 53),Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,(R Z2115 u97 97),(R Z3013 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1441 u76 76),(R Z2299 u61 61),Z3385⟩,⟨Z797,(R Z1769 u33 33),Z2460,Z3686⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),Z2795,Z3860⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1288,(R u98 Z2158 98),Z3117⟩,⟨Z554,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2332,Z3517⟩,⟨(R Z938 u17 17),(R u34 Z1801 34),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨(R Z1152 u55 55),Z2020,(R Z2880 u55 55),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z319,Z4077,Z319,Z319⟩,Z1344,Z2200,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u79 Z648 79),(R u63 Z1560 63),Z2361,Z3577⟩,⟨(R u18 Z983 18),(R u53 Z1855 53),Z2655,Z3791⟩,⟨Z1189,Z2053,(R (R Z2933 u59 59) u61 61),(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3952,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1225,(R Z2089 u33 33),Z2981⟩,⟨⟨(R Z403 u80 80),Z4130,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1403,Z2255,Z3319⟩,⟨(R Z722 u94 94),(R u98 Z1735 98),(R u63 Z2390 63),Z3637⟩,⟨(R Z1044 u17 17),(R u98 Z1936 98),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4032,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R Z1260 u17 17),(R u34 Z2122 34),Z3071⟩,⟨⟨(R u65 Z452 65),Z4167,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1452,Z2309,Z3469⟩,⟨(R u82 Z906 82),Z1780,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3706⟩,⟨(R u82 Z1109 82),(R u119 Z1990 119),(R u127 (R u119 Z2837 119) 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4056,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),Z2170,(R Z3121 u123 123)⟩,⟨Z558,Z1502,Z2339,Z3540⟩,⟨Z949,(R u34 Z1813 34),Z2623,Z3758⟩,⟨Z1156,Z2028,(R u119 Z2886 119),Z3902⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4105,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1366 u59 59),(R (R Z2219 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨(R u79 Z657 79),(R u63 Z1571 63),Z2365,Z3589⟩,⟨(R u82 Z999 82),(R u53 Z1872 53),(R Z2670 u50 50),Z3801⟩,⟨Z1197,Z2057,Z2946,(R (R Z3928 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1231,Z2096,Z2992⟩,⟨⟨(R u1 Z417 1),Z4137,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1418 u12 12),(R Z2271 u76 76),Z3327⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1746,Z2435,Z3644⟩,⟨(R (R Z1072 u81 81) u117 117),(R u98 Z1944 98),(R u53 Z2756 53),Z3839⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4038,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1268,(R u34 Z2132 34),Z3091⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1469 u61 61),(R Z2324 u111 111),Z3491⟩,⟨Z917,Z1790,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3721⟩,⟨(R Z1126 u94 94),(R u119 Z2003 119),(R u127 (R u119 Z2850 119) 127),Z3879⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4064,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1311,Z2177,Z3196⟩,⟨Z626,Z1509,Z2344,Z3553⟩,⟨Z961,(R u98 Z1836 98),(R u119 Z2633 119),Z3762⟩,⟨(R u119 Z1165 119),Z2039,Z2898,Z3908⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4112,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1375,Z2223,(R u63 Z3265 63)⟩,⟨Z663,Z1620,Z2370,Z3602⟩,⟨(R u82 Z1009 82),Z1893,Z2681,Z3808⟩,⟨Z1202,Z2064,(R (R Z2959 u123 123) u125 125),(R (R Z3934 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3943,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1213,Z2074,Z2965⟩,⟨⟨Z349,Z4120,Z349,Z349⟩,(R (R Z1392 u95 95) u123 123),Z2231,(R u63 Z3270 63)⟩,⟨Z687,Z1631,Z2377,Z3617⟩,⟨Z1025,(R u34 Z1910 34),(R Z2697 u114 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,(R Z2111 u97 97),Z3003⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1429,Z2285,Z3337⟩,⟨Z791,Z1765,Z2456,Z3682⟩,⟨(R u18 Z1083 18),Z1962,(R Z2779 u50 50),Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1282 u81 81),(R u98 Z2151 98),Z3111⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1494 u94 94) u95 95),Z2329,Z3500⟩,⟨Z935,(R Z1796 u97 97),Z2598,Z3735⟩,⟨Z1141,Z2016,Z2872,Z3884⟩⟩,⟨⟨⟨Z307,Z4073,Z307,Z307⟩,(R Z1337 u94 94),(R Z2193 u59 59),Z3220⟩,⟨(R u79 Z645 79),Z1516,Z2357,Z3572⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),Z2652,Z3784⟩,⟨Z1184,Z2046,Z2921,Z3916⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,Z1222,Z2083,Z2972⟩,⟨⟨(R Z400 u80 80),Z4124,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1398,Z2250,(R u63 Z3274 63)⟩,⟨(R Z719 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2381,Z3632⟩,⟨(R u53 Z1038 53),(R u34 Z1918 34),(R u53 Z2719 53),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R Z2116 u97 97),(R Z3015 u114 114)⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1444 u76 76),(R Z2300 u61 61),Z3422⟩,⟨(R (R Z799 u12 12) u15 15),(R Z1770 u33 33),Z2472,Z3688⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),Z2799,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1290 18),(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z555 79),(R (R Z1498 u94 94) u125 125),Z2333,Z3536⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨(R Z1153 u55 55),Z2021,(R Z2881 u55 55),Z3896⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4078,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1355,Z2205,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z650,(R u63 Z1562 63),Z2362,Z3579⟩,⟨(R u18 Z985 18),(R u53 Z1866 53),Z2656,Z3794⟩,⟨Z1190,Z2054,(R (R Z2934 u59 59) u61 61),(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3955,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1226,Z2091,(R Z2989 u50 50)⟩,⟨⟨(R Z404 u80 80),Z4131,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1407,Z2257,Z3321⟩,⟨(R (R Z723 u80 80) u94 94),(R u98 Z1736 98),(R u63 Z2394 63),Z3639⟩,⟨Z1051,(R u98 Z1937 98),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4033,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1262,(R u34 Z2125 34),Z3085⟩,⟨Z466,Z1453,Z2311,Z3471⟩,⟨(R u82 Z907 82),Z1781,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3710⟩,⟨(R u82 Z1114 82),(R u119 Z1994 119),(R u127 (R u119 Z2840 119) 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4059,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1302 18),Z2171,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z562 u76 76),Z1503,Z2341,Z3542⟩,⟨Z951,(R u98 Z1826 98),(R u119 Z2626 119),Z3759⟩,⟨(R u119 Z1159 119),Z2030,(R u119 Z2888 119),Z3903⟩⟩,⟨⟨⟨Z332,Z4108,Z332,Z332⟩,(R Z1367 u59 59),(R Z2220 u123 123),(R u63 Z3236 63)⟩,⟨(R u79 Z658 79),Z1606,Z2367,Z3591⟩,⟨(R u82 Z1000 82),(R Z1874 u33 33),(R Z2671 u50 50),Z3803⟩,⟨Z1199,Z2058,Z2947,(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,Z2102,Z2994⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1421,(R Z2273 u76 76),Z3328⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1751,Z2446,Z3651⟩,⟨(R (R Z1074 u81 81) u117 117),(R u98 Z1948 98),(R u53 Z2757 53),Z3840⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1273,(R u34 Z2134 34),(R Z3092 u59 59)⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1470 u61 61),(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨Z922,Z1792,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3722⟩,⟨Z1129,(R Z2006 u111 111),(R u127 (R u119 Z2852 119) 127),Z3880⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4067,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1316 82),Z2179,(R Z3198 u61 61)⟩,⟨Z628,Z1510,Z2345,Z3559⟩,⟨Z963,(R u98 Z1837 98),Z2636,Z3763⟩,⟨(R u119 Z1168 119),Z2041,Z2901,Z3909⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4113,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1381,Z2224,(R u63 Z3266 63)⟩,⟨Z664,Z1623,Z2371,Z3613⟩,⟨(R u82 Z1011 82),(R (R Z1901 u97 97) u117 117),Z2682,Z3809⟩,⟨Z1205,Z2065,(R (R Z2960 u123 123) u125 125),(R (R Z3936 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,Z2076,Z2966⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R (R Z1393 u95 95) u123 123),Z2235,(R u63 Z3271 63)⟩,⟨Z694,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2378,Z3618⟩,⟨(R u53 Z1027 53),(R u34 Z1911 34),(R Z2699 u114 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1245,(R Z2112 u97 97),Z3004⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1433,Z2294,Z3339⟩,⟨Z792,Z1766,Z2458,Z3683⟩,⟨(R u18 Z1087 18),Z1971,Z2793,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4048,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1285 u81 81),(R u98 Z2154 98),Z3112⟩,⟨(R u79 Z550 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2330,Z3505⟩,⟨Z936,Z1799,Z2604,Z3737⟩,⟨Z1146,Z2017,Z2875,Z3885⟩⟩,⟨⟨⟨Z310,Z4075,Z310,Z310⟩,Z1341,(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u79 Z646 79),Z1525,Z2358,Z3574⟩,⟨(R u18 Z974 18),Z1852,Z2653,Z3787⟩,⟨Z1186,Z2051,Z2922,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1223,(R Z2086 u33 33),Z2977⟩,⟨⟨(R Z401 u80 80),Z4127,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1399,Z2252,Z3317⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 Z1719 34),(R u63 Z2385 63),Z3633⟩,⟨(R u53 Z1039 53),(R u34 Z1922 34),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,Z1254,Z2117,(R Z3016 u114 114)⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1446 u76 76),(R Z2302 u61 61),Z3441⟩,⟨(R u18 Z891 18),Z1777,(R (R Z2482 u111 111) u128 128),Z3690⟩,⟨(R u82 Z1103 82),(R Z1984 u55 55),(R (R Z2802 u114 114) u117 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1293 18),(R u98 Z2161 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 Z556 79),(R (R Z1499 u95 95) u125 125),Z2335,Z3538⟩,⟨(R Z941 u17 17),(R u34 Z1810 34),(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R Z1154 u55 55),Z2025,(R Z2883 u55 55),Z3900⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4103,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1363 u59 59),Z2211,(R (R Z3228 u94 94) u125 125)⟩,⟨Z652,(R u63 Z1566 63),Z2363,Z3582⟩,⟨(R u82 Z997 82),Z1867,Z2664,Z3799⟩,⟨Z1191,Z2055,(R (R Z2935 u59 59) u61 61),(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1227,Z2093,(R Z2990 u50 50)⟩,⟨⟨(R Z405 u80 80),Z4132,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1412,Z2261,Z3324⟩,⟨(R u79 Z761 79),(R u98 Z1739 98),(R u63 Z2396 63),Z3641⟩,⟨Z1057,(R u98 Z1942 98),Z2753,Z3835⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4034,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1264,(R u34 Z2128 34),Z3086⟩,⟨Z469,Z1455,Z2320,Z3488⟩,⟨(R u82 Z910 82),Z1782,Z2488,Z3716⟩,⟨(R u82 Z1115 82),Z1997,(R u127 (R u119 Z2841 119) 127),Z3875⟩⟩,⟨⟨⟨Z287,Z4061,Z287,Z287⟩,(R u18 Z1303 18),Z2172,Z3177⟩,⟨Z618,Z1504,Z2342,Z3543⟩,⟨Z952,(R u98 Z1827 98),(R u119 Z2627 119),Z3760⟩,⟨Z1161,Z2031,(R u119 Z2889 119),Z3906⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4110,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1369,(R (R Z2221 u111 111) u123 123),(R u63 Z3246 63)⟩,⟨(R u79 Z659 79),Z1617,Z2368,Z3595⟩,⟨(R u82 Z1007 82),Z1880,(R Z2673 u50 50),Z3805⟩,⟨Z1200,Z2059,Z2948,(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,Z2103,Z2995⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1424,(R Z2275 u76 76),Z3331⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1752,Z2448,Z3665⟩,⟨(R (R Z1075 u81 81) u117 117),(R u98 Z1949 98),(R u53 Z2762 53),Z3841⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,Z2140,(R Z3093 u59 59)⟩,⟨Z512,(R Z1471 u61 61),(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨Z924,(R Z1793 u97 97),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3724⟩,⟨Z1130,Z2011,(R u119 (R Z2855 u117 117) 119),Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4068,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1323 82),Z2183,(R Z3199 u61 61)⟩,⟨Z637,Z1512,Z2348,Z3560⟩,⟨(R Z964 u81 81),(R u98 Z1838 98),(R u119 Z2639 119),Z3764⟩,⟨(R u119 Z1174 119),Z2042,Z2904,Z3912⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4114,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1388 u95 95),Z2226,(R u63 Z3267 63)⟩,⟨Z669,Z1628,Z2374,Z3614⟩,⟨(R u82 Z1012 82),(R (R Z1903 u97 97) u117 117),Z2690,Z3810⟩,⟨Z1210,Z2067,(R (R Z2961 u123 123) u125 125),(R (R Z3937 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1216,Z2077,Z2968⟩,⟨⟨Z362,Z4122,Z362,Z362⟩,Z1394,Z2240,(R u63 Z3272 63)⟩,⟨Z695,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2379,Z3619⟩,⟨(R u53 Z1032 53),(R u34 Z1916 34),(R u53 Z2706 53),Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R Z2114 u97 97),Z3010⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1438,(R Z2297 u61 61),Z3341⟩,⟨Z793,(R Z1768 u33 33),Z2459,Z3684⟩,⟨(R u18 Z1088 18),(R Z1979 u55 55),Z2794,Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4049,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1286 u81 81),(R u98 Z2157 98),Z3113⟩,⟨(R u79 Z551 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2331,Z3506⟩,⟨Z937,(R u34 Z1800 34),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨(R Z1151 u55 55),Z2019,Z2878,Z3886⟩⟩,⟨⟨⟨Z316,Z4076,Z316,Z316⟩,Z1343,(R Z2196 u59 59),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u79 Z647 79),(R u63 Z1557 63),Z2359,Z3575⟩,⟨(R u18 Z981 18),Z1854,Z2654,Z3789⟩,⟨Z1187,Z2052,Z2932,(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1224,(R Z2088 u33 33),Z2978⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,Z1401,Z2254,Z3318⟩,⟨(R (R Z721 u80 80) u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2388 63),Z3635⟩,⟨(R u53 Z1043 53),(R u98 Z1932 98),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3831⟩⟩,⟨⟨⟨Z173,Z4031,Z173,Z173⟩,(R Z1259 u17 17),(R u34 Z2119 34),(R Z3017 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1447,Z2307,Z3456⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1779,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3697⟩,⟨(R u82 Z1108 82),(R u119 Z1987 119),(R (R Z2804 u114 114) u117 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),(R u98 Z2163 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z557 79),Z1501,Z2337,Z3539⟩,⟨Z948,(R u34 Z1811 34),(R u119 Z2621 119),Z3756⟩,⟨(R Z1155 u55 55),Z2027,(R Z2884 u55 55),Z3901⟩⟩,⟨⟨⟨Z330,Z4104,Z330,Z330⟩,(R Z1364 u59 59),(R (R Z2217 u111 111) u123 123),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u79 Z656 79),(R u63 Z1568 63),Z2364,Z3587⟩,⟨(R u82 Z998 82),(R u53 Z1868 53),Z2665,Z3800⟩,⟨Z1192,Z2056,(R (R Z2938 u59 59) u61 61),(R (R Z3925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1228,Z2094,(R Z2991 u50 50)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R Z1415 u12 12),Z2266,Z3325⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2399 63),Z3642⟩,⟨Z1063,(R u98 Z1943 98),(R u53 Z2755 53),Z3837⟩⟩,⟨⟨⟨Z194,Z4035,Z194,Z194⟩,Z1265,(R u34 Z2131 34),Z3087⟩,⟨Z491,Z1464,(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,(R u53 Z2499 53),Z3719⟩,⟨(R u82 Z1121 82),(R u119 Z2000 119),(R u127 (R u119 Z2849 119) 127),Z3878⟩⟩,⟨⟨⟨Z293,Z4063,Z293,Z293⟩,(R u18 Z1306 18),Z2174,Z3194⟩,⟨Z624,Z1507,Z2343,Z3546⟩,⟨Z960,(R u98 Z1828 98),(R u119 Z2632 119),Z3761⟩,⟨(R u119 Z1162 119),Z2034,(R u119 Z2891 119),Z3907⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4111,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1370,(R (R Z2222 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z660 79),Z1618,Z2369,Z3596⟩,⟨(R u82 Z1008 82),Z1887,Z2678,Z3806⟩,⟨Z1201,Z2060,Z2958,(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1239,Z2106,Z2997⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1425,Z2276,Z3333⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1763,Z2450,Z3670⟩,⟨Z1076,(R u98 Z1950 98),Z2767,Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4041,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,(R u98 Z2145 98),(R Z3094 u59 59)⟩,⟨Z528,(R Z1473 u61 61),(R Z2327 u125 125),Z3496⟩,⟨Z926,(R Z1794 u97 97),Z2594,Z3726⟩,⟨Z1132,Z2013,Z2859,Z3882⟩⟩,⟨⟨⟨Z300,Z4069,Z300,Z300⟩,(R u82 Z1328 82),Z2185,(R Z3200 u61 61)⟩,⟨Z638,Z1513,Z2354,Z3561⟩,⟨(R Z966 u81 81),(R u98 Z1839 98),(R Z2644 u123 123),Z3765⟩,⟨(R Z1176 u95 95),Z2044,(R Z2911 u128 128),Z3914⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4115,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1389 u95 95) u123 123),Z2228,(R u63 Z3268 63)⟩,⟨Z671,Z1629,Z2375,Z3615⟩,⟨Z1021,Z1905,Z2691,Z3813⟩,⟨Z1211,Z2068,(R Z2962 u123 123),(R (R Z3938 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
