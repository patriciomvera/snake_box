import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1314553 : Store4 := (node (node (node (node (node (lf 155655) (lf 16980091053) (lf 68727597867093) (lf 155655)) (node (lf 14161240211) (lf 132506252353737) (lf 3359007) (lf 14161240211)) (node (lf 1417385) (lf 123709890978005) (lf 3219847) (lf 1417385)) (node (lf 11879702701) (lf 131407546245291) (lf 2031736) (lf 11879702701))) (node (node (lf 22541666230281) (lf 5973286983) (lf 70926621024313) (lf 22541666230281)) (node (lf 10330573028832560988180) (lf 5973385299) (lf 3457327) (lf 10330573028832560988180)) (node (lf 15637815465) (lf 12987084341976316444752) (lf 119856431841296) (lf 15637815465)) (node (lf 12148170899) (lf 139104396091627) (lf 138553901154406) (lf 12148170899))) (node (node (lf 15944059559947) (lf 12175328519691929477130) (lf 139104664527037) (lf 15944059559947)) (node (lf 3959644171) (lf 66526963769369) (lf 3244363) (lf 3959644171)) (node (lf 837765199746654346) (lf 1892455) (lf 133051108442136) (lf 837765199746654346)) (node (lf 1458326) (lf 16040943791) (lf 1458326) (lf 1458326))) (node (node (lf 1187857) (lf 15906480269) (lf 3162371) (lf 1187857)) (node (lf 14832345243) (lf 122610245001371) (lf 3514795) (lf 14832345243)) (node (lf 97318524510375) (lf 132506789404841) (lf 128654538260526) (lf 97318524510375)) (node (lf 103366643761306) (lf 1085498367650955440) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1204363) (lf 1540272) (lf 136905641320661) (lf 1204363)) (node (lf 46731190542357) (lf 1080987069898653840) (lf 3490079) (lf 46731190542357)) (node (lf 1368103) (lf 139103053766869) (lf 3359103) (lf 1368103)) (node (lf 11879702673) (lf 131407411962027) (lf 131956025983066) (lf 11879702673))) (node (node (lf 1006739467) (lf 15638012103) (lf 13872528070709319761976) (lf 1006739467)) (node (lf 14563877015) (lf 14564368595) (lf 3359035) (lf 14563877015)) (node (lf 32438747488267) (lf 15101321437) (lf 131951059927056) (lf 32438747488267)) (node (lf 16308920467) (lf 139104127639725) (lf 133057014022256) (lf 16308920467))) (node (node (lf 1171471) (lf 128656552321162) (lf 139104597409980) (lf 1171471)) (node (lf 102814874558603) (lf 136904298930377) (lf 3490127) (lf 102814874558603)) (node (lf 12684992683) (lf 131407143526567) (lf 1277980) (lf 12684992683)) (node (lf 66524279021593) (lf 13577380161132188991568) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 10035389090457605750792) (lf 1712209) (lf 3293443) (lf 10035389090457605750792)) (node (lf 19193348118) (lf 990912328639266970) (lf 3375473) (lf 19193348118)) (node (lf 96218744414351) (lf 136905372803241) (lf 123157785346106) (lf 96218744414351)) (node (lf 68723570810909) (lf 1666395641519685682) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 2617434119) (lf 1745101) (lf 139104933028021) (lf 2617434119)) (node (lf 1677910035) (lf 1522266157712302098) (lf 3309861) (lf 1677910035)) (node (lf 15503532199) (lf 139103322218701) (lf 3473791) (lf 15503532199)) (node (lf 11879653521) (lf 1071986469458493610) (lf 128657893703776) (lf 11879653521))) (node (node (lf 13624254603) (lf 15638143177) (lf 16712106200) (lf 13624254603)) (node (lf 1269787) (lf 16443449557) (lf 3350935) (lf 1269787)) (node (lf 96218878664843) (lf 15101305041) (lf 85772107743256) (lf 96218878664843)) (node (lf 7852204085) (lf 139104127393965) (lf 138554706460786) (lf 7852204085))) (node (node (lf 3154239499) (lf 5436448781) (lf 1958111) (lf 3154239499)) (node (lf 837755303000948874) (lf 1117012018828214424) (lf 3391835) (lf 837755303000948874)) (node (lf 15906349229) (lf 1071984270166769830) (lf 128653330300956) (lf 15906349229)) (node (lf 1414163272302936090) (lf 132507192107217) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 1812127763) (lf 6510223377) (lf 3514795) (lf 1812127763)) (node (lf 1286297) (lf 53332555816989) (lf 3539313) (lf 1286297)) (node (lf 1071953480082866318) (lf 1080992019110232232) (lf 136351925076026) (lf 1071953480082866318)) (node (lf 16980091067) (lf 133605898215603) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 11208351879) (lf 1468229558448218118) (lf 1135041812513849524) (lf 11208351879)) (node (lf 83573018345606) (lf 133055538430163) (lf 3244331) (lf 83573018345606)) (node (lf 1035923583082487942) (lf 9298154428528259072156) (lf 85771570872336) (lf 1035923583082487942)) (node (lf 1466419) (lf 68727060930667) (lf 138553498501216) (lf 1466419))) (node (node (lf 11476885643) (lf 1663051) (lf 14020102025498824900668) (lf 11476885643)) (node (lf 6107144219) (lf 1777753) (lf 3293509) (lf 6107144219)) (node (lf 102816082649227) (lf 133606435250403) (lf 123155503644696) (lf 102816082649227)) (node (lf 16443220149) (lf 16175194347) (lf 16443220149) (lf 16443220149))) (node (node (lf 783705509597364358) (lf 13758980237) (lf 8658067553) (lf 783705509597364358)) (node (lf 1286173) (lf 1558295504352788506) (lf 3408225) (lf 1286173)) (node (lf 1360113478899417126) (lf 66528037642313) (lf 138548935098396) (lf 1360113478899417126)) (node (lf 102816351084699) (lf 132506789224625) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403111059) (lf 62127843385361) (lf 3490065) (lf 10403111059)) (node (lf 1843353) (lf 68725987057749) (lf 3375481) (lf 1843353)) (node (lf 26941189365777) (lf 58830516477995) (lf 1884262) (lf 26941189365777)) (node (lf 139100906021037) (lf 133605831098546) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 141838208024582) (lf 16980091037) (lf 68727597867061) (lf 141838208024582)) (node (lf 14161436819) (lf 132505178546321) (lf 3408159) (lf 14161436819)) (node (lf 1482921) (lf 123709890977997) (lf 3375485) (lf 1482921)) (node (lf 132503030849709) (lf 130307900334251) (lf 2064508) (lf 132503030849709))) (node (node (lf 40133852274697) (lf 4899528713) (lf 13872528070710125199448) (lf 40133852274697)) (node (lf 10330573028832560988168) (lf 6241853525) (lf 3506479) (lf 10330573028832560988168)) (node (lf 15637749897) (lf 1585337444088905816) (lf 123154966773776) (lf 15637749897)) (node (lf 16308936883) (lf 132507057873101) (lf 131957099724906) (lf 16308936883))) (node (node (lf 24740957921293) (lf 120410282221707) (lf 139104664395965) (lf 24740957921293)) (node (lf 6107389979) (lf 66526426767385) (lf 3359055) (lf 6107389979)) (node (lf 1053937981860438154) (lf 1612345848116297766) (lf 136349643374616) (lf 1053937981860438154)) (node (lf 1360022) (lf 16040911023) (lf 1360022) (lf 1360022))) (node (node (lf 44533509398543) (lf 183623811153934) (lf 3187075) (lf 44533509398543)) (node (lf 14832345237) (lf 999920078253867210) (lf 3539297) (lf 14832345237)) (node (lf 97318524510351) (lf 136904835915977) (lf 136351119769646) (lf 97318524510351)) (node (lf 102816283967642) (lf 1085497268139327664) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 9799024774) (lf 178126521466952) (lf 136905641320629) (lf 9799024774)) (node (lf 954862087250813074) (lf 1080987069898621072) (lf 3522847) (lf 954862087250813074)) (node (lf 1324114368224616454) (lf 139103053766861) (lf 3383707) (lf 1324114368224616454)) (node (lf 16174686383) (lf 129207851638955) (lf 136354072559706) (lf 16174686383))) (node (node (lf 5033517067) (lf 14564335817) (lf 136905641238745) (lf 5033517067)) (node (lf 14563877013) (lf 14832804051) (lf 3391803) (lf 14563877013)) (node (lf 58827831894059) (lf 15101321433) (lf 133050571571216) (lf 58827831894059)) (node (lf 133603213598867) (lf 139104396091597) (lf 136355548954736) (lf 133603213598867))) (node (node (lf 3154255887) (lf 5436448843) (lf 139104597278908) (lf 3154255887)) (node (lf 120407060603019) (lf 136904298930329) (lf 3539279) (lf 120407060603019)) (node (lf 15906218155) (lf 1071984270166999238) (lf 119857237147676) (lf 15906218155)) (node (lf 1531963) (lf 13577380161132188991536) (lf 1531963) (lf 1531963))) (node (node (lf 14026940559) (lf 6510223433) (lf 3326211) (lf 14026940559)) (node (lf 19193348110) (lf 999919527894007962) (lf 3457393) (lf 19193348110)) (node (lf 131403384971431) (lf 132506789159081) (lf 126456320278586) (lf 131403384971431)) (node (lf 12685107381) (lf 134706483716307) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 10134560903) (lf 14228750536) (lf 139104664330421) (lf 10134560903)) (node (lf 1677910023) (lf 1522279351851835410) (lf 3326245) (lf 1677910023)) (node (lf 11745419399) (lf 139103053717661) (lf 3506559) (lf 11745419399)) (node (lf 16174686377) (lf 1062978719843958954) (lf 131956428636256) (lf 16174686377))) (node (node (lf 10403045515) (lf 14564270217) (lf 16712007896) (lf 10403045515)) (node (lf 1946378259) (lf 14564368533) (lf 3547567) (lf 1946378259)) (node (lf 102815948431499) (lf 15101272273) (lf 102264782405656) (lf 102815948431499)) (node (lf 12685058227) (lf 1080994218401956012) (lf 138555109113976) (lf 12685058227))) (node (node (lf 3154239495) (lf 14027432139) (lf 1949918) (lf 3154239495)) (node (lf 981870491076804746) (lf 1794139) (lf 3490139) (lf 981870491076804746)) (node (lf 8707709976289488486540) (lf 1071983720075411622) (lf 131951865233436) (lf 8707709976289488486540)) (node (lf 1414162721943142426) (lf 132507192074449) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 5570453523) (lf 7583965201) (lf 3547567) (lf 5570453523)) (node (lf 1286289) (lf 51133398294557) (lf 3424627) (lf 1286289)) (node (lf 1071953480082833550) (lf 1117020816129196200) (lf 138550948364346) (lf 1071953480082833550)) (node (lf 103916399665309) (lf 134156727894226) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 11208417415) (lf 13423403142) (lf 1135043461982617780) (lf 11208417415)) (node (lf 1253401) (lf 119860996235410) (lf 3359023) (lf 1253401)) (node (lf 3288670247) (lf 15101321435) (lf 95667175669776) (lf 3288670247)) (node (lf 32439150206995) (lf 62129722712109) (lf 128658296356966) (lf 32439150206995))) (node (node (lf 13624369291) (lf 7181279307) (lf 14020102025498824769596) (lf 13624369291)) (node (lf 32437539397643) (lf 53332287332377) (lf 3342661) (lf 32437539397643)) (node (lf 129205167055019) (lf 15705358563) (lf 126454038577176) (lf 129205167055019)) (node (lf 1098981675319574676) (lf 16175194343) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 79174434898054) (lf 14832771277) (lf 8658034801) (lf 79174434898054)) (node (lf 10478164998020038606868) (lf 122610379350219) (lf 3440993) (lf 10478164998020038606868)) (node (lf 1360113478899417102) (lf 66528037642281) (lf 1425454) (lf 1360113478899417102)) (node (lf 846779546229620890) (lf 1085498367919587536) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 12013723795) (lf 62128917192721) (lf 3522833) (lf 12013723795)) (node (lf 1843345) (lf 68725987057693) (lf 3424633) (lf 1843345)) (node (lf 62125695688721) (lf 1630362445917470762) (lf 1917034) (lf 62125695688721)) (node (lf 12685058205) (lf 2007157) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 1138823) (lf 9298010295745849426076) (lf 13724936101522781667380) (lf 1138823)) (node (lf 7748434236364146507923) (lf 1008921229187940496) (lf 3440927) (lf 7748434236364146507923)) (node (lf 1482925) (lf 139103322218715) (lf 3391869) (lf 1482925)) (node (lf 11879702697) (lf 130307900137643) (lf 123159932829786) (lf 11879702697))) (node (node (lf 900812294652502150) (lf 5973352521) (lf 13872528070710125199416) (lf 900812294652502150)) (node (lf 10268893333) (lf 7852499029) (lf 3522863) (lf 10268893333)) (node (lf 1044931881915957384) (lf 1585337444088905808) (lf 126453501706256) (lf 1044931881915957384)) (node (lf 12550824083) (lf 132507057873069) (lf 136355146301546) (lf 12550824083))) (node (node (lf 95117487743115) (lf 129207314768011) (lf 139104127525053) (lf 95117487743115)) (node (lf 102814874558611) (lf 136904298930389) (lf 3408207) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 128108608643239) (lf 138548666662936) (lf 1053944578930204810)) (node (lf 11946737814) (lf 1080995317913796782) (lf 11946737814) (lf 11946737814))) (node (node (lf 10035244958226898321416) (lf 183623811121166) (lf 3195139) (lf 10035244958226898321416)) (node (lf 14832607389) (lf 999920078253867162) (lf 3424615) (lf 14832607389)) (node (lf 131403519221931) (lf 136904835915945) (lf 1523770) (lf 131403519221931)) (node (lf 1548349) (lf 1990771) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4764803079) (lf 1679561) (lf 139104664576181) (lf 4764803079)) (node (lf 954862087519248530) (lf 1728595) (lf 3178789) (lf 954862087519248530)) (node (lf 11745435815) (lf 139103053766813) (lf 3408255) (lf 11745435815)) (node (lf 11879686289) (lf 1071986469458690250) (lf 138553095848026) (lf 11879686289))) (node (node (lf 10403029131) (lf 15638077641) (lf 136905574121688) (lf 10403029131)) (node (lf 14563877001) (lf 16443416787) (lf 3506491) (lf 14563877001)) (node (lf 10994736874783114616842) (lf 15101321425) (lf 136349106503696) (lf 10994736874783114616842)) (node (lf 1089973376486105234) (lf 139104396091565) (lf 138554572243056) (lf 1089973376486105234))) (node (node (lf 139279) (lf 6241755211) (lf 139104060407996) (lf 139279)) (node (lf 120409073868947) (lf 136903761928345) (lf 3162451) (lf 120409073868947)) (node (lf 12685025453) (lf 1071984270166999206) (lf 123155772080156) (lf 12685025453)) (node (lf 1414163272303001642) (lf 13577380161132188794928) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 7674638247921714299016) (lf 5436416017) (lf 3350935) (lf 7674638247921714299016)) (node (lf 19193315342) (lf 1810525) (lf 3482023) (lf 19193315342)) (node (lf 792729753094504590) (lf 136904835670185) (lf 128655343566906) (lf 792729753094504590)) (node (lf 12685107373) (lf 134706483716275) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 11208302727) (lf 1630279) (lf 1135043461982863540) (lf 11208302727)) (node (lf 10268893331) (lf 133605361361107) (lf 3211559) (lf 10268893331)) (node (lf 15503581351) (lf 139103053652125) (lf 3539327) (lf 15503581351)) (node (lf 16174686353) (lf 1071985919098699946) (lf 133055940280416) (lf 16174686353))) (node (node (lf 11476787339) (lf 15638012041) (lf 70926889492541) (lf 11476787339)) (node (lf 1946378251) (lf 16443482325) (lf 3178821) (lf 1946378251)) (node (lf 129205167038635) (lf 1013431976714764496) (lf 1245208) (lf 129205167038635)) (node (lf 12148170901) (lf 1135037413930401964) (lf 12148170901) (lf 12148170901))) (node (node (lf 385039) (lf 14832738507) (lf 8658067577) (lf 385039)) (node (lf 981886983818403986) (lf 1558296054712647706) (lf 3318163) (lf 981886983818403986)) (node (lf 1433647) (lf 1908841) (lf 133051376877596) (lf 1433647)) (node (lf 103916399648939) (lf 132507192074417) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10134659219) (lf 62127843418129) (lf 3383707) (lf 10134659219)) (node (lf 1843357) (lf 51133398229021) (lf 3309941) (lf 1843357)) (node (lf 1071952929991475342) (lf 1117024664621220008) (lf 1785946) (lf 1071952929991475342)) (node (lf 139100906021045) (lf 134156727894194) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13355901063) (lf 15436669062) (lf 2039929) (lf 13355901063)) (node (lf 31337759301641) (lf 133055135768722) (lf 3408175) (lf 31337759301641)) (node (lf 11879653543) (lf 15034212570) (lf 102264245534736) (lf 11879653543)) (node (lf 1378133375302656018) (lf 68727060930637) (lf 131956831289446) (lf 1378133375302656018))) (node (node (lf 13624500363) (lf 7181393995) (lf 14020102025498287898684) (lf 13624500363)) (node (lf 50031738724379) (lf 66526426865689) (lf 3162439) (lf 50031738724379)) (node (lf 129204361715851) (lf 16242229475) (lf 128653061865496) (lf 129204361715851)) (node (lf 12013854871) (lf 16175194287) (lf 12013854871) (lf 12013854871))) (node (node (lf 95667176464522) (lf 15906513101) (lf 8658034785) (lf 95667176464522)) (node (lf 10478164998020038606860) (lf 121510733439131) (lf 3473761) (lf 10478164998020038606860)) (node (lf 1360113478899384334) (lf 136905372803303) (lf 119858445107246) (lf 1360113478899384334)) (node (lf 103366643826858) (lf 1085498367919587504) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14161207443) (lf 132506252353741) (lf 3424537) (lf 14161207443)) (node (lf 123155772539024) (lf 68725718556701) (lf 3449251) (lf 123155772539024)) (node (lf 62125695672337) (lf 131407546245347) (lf 1966192) (lf 62125695672337)) (node (lf 16980091061) (lf 68727597867123) (lf 16980091061) (lf 16980091061))))) (node (node (node (node (lf 1204359) (lf 1548465) (lf 139104933028083) (lf 1204359)) (node (lf 15944596496403) (lf 1080978823225868432) (lf 3473695) (lf 15944596496403)) (node (lf 12081004712) (lf 123709890977949) (lf 3416479) (lf 12081004712)) (node (lf 132503030849705) (lf 131407411962059) (lf 128657491050586) (lf 132503030849705))) (node (node (lf 1138699) (lf 14564270279) (lf 13872528070710125068344) (lf 1138699)) (node (lf 10268893321) (lf 7852433429) (lf 3309875) (lf 10268893321)) (node (lf 1400875) (lf 1585337444088873040) (lf 128652524994576) (lf 1400875)) (node (lf 16308986035) (lf 139104127639757) (lf 138554169589866) (lf 16308986035))) (node (node (lf 918828891648401546) (lf 119860459298954) (lf 139104597410012) (lf 918828891648401546)) (node (lf 120407060603027) (lf 136903762026649) (lf 3457359) (lf 120407060603027)) (node (lf 11879686315) (lf 131407277777063) (lf 102265050841116) (lf 11879686315)) (node (lf 66524279119897) (lf 1974385) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 10035389090457605750796) (lf 183623408467982) (lf 3227907) (lf 10035389090457605750796)) (node (lf 8117414155484147122316) (lf 999920078253801626) (lf 3391851) (lf 8117414155484147122316)) (node (lf 131403519221927) (lf 136905372803273) (lf 119859250413626) (lf 131403519221927)) (node (lf 68723570860061) (lf 1666395641519816754) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1543626759) (lf 1745097) (lf 139104933028053) (lf 1543626759)) (node (lf 1237015) (lf 63228026183699) (lf 3227941) (lf 1237015)) (node (lf 11342766215) (lf 139103322218709) (lf 3441023) (lf 11342766215)) (node (lf 16174686381) (lf 1071986469458690218) (lf 126458870415456) (lf 16174686381))) (node (node (lf 11476770955) (lf 14027399305) (lf 16712106216) (lf 11476770955)) (node (lf 972861642219094152) (lf 14832836821) (lf 3522875) (lf 972861642219094152)) (node (lf 102816082665643) (lf 15101305049) (lf 138548129792016) (lf 102816082665643)) (node (lf 1482805) (lf 132507057627309) (lf 136355683172466) (lf 1482805))) (node (node (lf 3154255887) (lf 6241787981) (lf 3129472) (lf 3154255887)) (node (lf 120409073868939) (lf 1008925627771322520) (lf 3342675) (lf 120409073868939)) (node (lf 15906250925) (lf 1044962122311188646) (lf 126454307012636) (lf 15906250925)) (node (lf 1414163272303001626) (lf 13577380161131920359472) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 1543675923) (lf 7584096337) (lf 3482023) (lf 1543675923)) (node (lf 157231907782670) (lf 68725987057755) (lf 3506545) (lf 157231907782670)) (node (lf 1071953480082866342) (lf 1117024664621465800) (lf 131953878499386) (lf 1071953480082866342)) (node (lf 12685107357) (lf 134706483585203) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 10134610055) (lf 6912794631) (lf 1117027414004367540) (lf 10134610055)) (node (lf 10268893319) (lf 133605361344659) (lf 3309863) (lf 10268893319)) (node (lf 15503515783) (lf 8265136760400524181660) (lf 83572547584016) (lf 15503515783)) (node (lf 8855234388183685070992) (lf 1941613) (lf 136354475212896) (lf 8855234388183685070992))) (node (node (lf 13624270987) (lf 8560262142083443769480) (lf 14020102025498824900700) (lf 13624270987)) (node (lf 3959660571) (lf 16443416725) (lf 3227973) (lf 3959660571)) (node (lf 129204227498123) (lf 63229100089443) (lf 119856968712216) (lf 129204227498123)) (node (lf 16443154611) (lf 1135039063399170220) (lf 16443154611) (lf 16443154611))) (node (node (lf 96216999387275) (lf 15906480331) (lf 8658067569) (lf 96216999387275)) (node (lf 981886983818403978) (lf 1558296054712582170) (lf 3375457) (lf 981886983818403978)) (node (lf 11142049619144025096206) (lf 66528037642343) (lf 136349911810076) (lf 11142049619144025096206)) (node (lf 103916399648923) (lf 132507057856689) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 12013707411) (lf 62128917192777) (lf 3457297) (lf 12013707411)) (node (lf 1253521) (lf 68725718605853) (lf 3252619) (lf 1253521)) (node (lf 1450033) (lf 1925227) (lf 1835104) (lf 1450033)) (node (lf 103916399599773) (lf 134156727763122) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 13745036271623) (lf 1646665) (lf 70926621024345) (lf 13745036271623)) (node (lf 48929945346057) (lf 1089990970819895442) (lf 3440943) (lf 48929945346057)) (node (lf 15637749927) (lf 1843297) (lf 1179664) (lf 15637749927)) (node (lf 12550840499) (lf 68727060930605) (lf 133056342933606) (lf 12550840499))) (node (node (lf 7453250302387237781643) (lf 7181262859) (lf 139104664527069) (lf 7453250302387237781643)) (node (lf 3959644179) (lf 53332287234073) (lf 3342663) (lf 3959644179)) (node (lf 129205167022219) (lf 16242262243) (lf 131951596797976) (lf 129205167022219)) (node (lf 1458342) (lf 16040943847) (lf 1458342) (lf 1458342))) (node (node (lf 95667176464518) (lf 15906611405) (lf 8657969249) (lf 95667176464518)) (node (lf 12684861595) (lf 121510733373595) (lf 3490145) (lf 12684861595)) (node (lf 1360112928808026126) (lf 132506789404873) (lf 123156980039726) (lf 1360112928808026126)) (node (lf 103366643826842) (lf 1085498367919390896) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12013756563) (lf 132505178579089) (lf 3490077) (lf 12013756563)) (node (lf 160532187676712) (lf 68725718491165) (lf 3187075) (lf 160532187676712)) (node (lf 62125695639569) (lf 131407546245323) (lf 1982578) (lf 62125695639569)) (node (lf 12684992669) (lf 66528306159701) (lf 12684992669) (lf 12684992669))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d6291817b0abd 0x12022dbc22b0425 0xd5c2cb44818a16 0xb0429f45b98b1e) (w 0x13ea2ddc5ab0b26 0xce41a545bd89fa 0x126e285849a8b7f 0x136e27d84fd09b5)) (q (w 0x135a27dc3570845 0x170e07685c18902 0x11d623a8509089d 0x14222e2c50b09ad) (w 0x113c26b85c78a16 0x12a22e5c3270b93 0x9ec29244a98a16 0x171c27c45cd8b3a))) (q (q (w 0x16da2e7c44f0b8f 0x142c27445b784a6 0x11cc24545d18a12 0x11e627084788ba7) (w 0x70a2eac1a70381 0x13a22ebc0970226 0x69c0ee45d98936 0x162417885528bb7)) (q (w 0x177e289844e8bbb 0x122c22784730a29 0x128427684868bc3 0x179604781c08bc7) (w 0x3aa2f3c27b064d 0x4ac0ad45e98186 0x17b62f180ea8bd7 0x13622f7c3a107b5)))) (q (q (q (w 0x137a2f8c5050a0e 0x13b426345f389c2 0x132627084c88beb 0x170419245f78946) (w 0x31c065800a8bf3 0x32e23884ac818f 0x120c2fdc5070955 0x32e06584d28bfb)) (q (w 0x2a063c0c70acd 0x31606380c50192 0x124c105846d0975 0x143e287844e818f) (w 0xc3e188830f0425 0x5742ffc46f0941 0x35c00480d48c03 0xf3c23984f081ab))) (q (q (w 0x1284276851081af 0x11cc25244a1889e 0x181609881708c07 0x1412303c30b0425) (w 0x11c424446098a0e 0x182e08f810688e3 0x82a306c181020d 0x11b4249460f896a)) (q (w 0xcc0ba446d81fe 0x184620384308927 0x772306c1850c19 0x184e0f68209028e) (w 0x10c4219840b0c15 0x77c01c81dc8c17 0x57424d84d68c2b 0x186609d816e8c2f))))) (q (q (q (q (w 0x130a30dc18b0411 0x187626b84c38a16 0x16b230fc50709a1 0x121a310c5a106ba) (w 0x11542cb46238bea 0x117c2cb462588b2 0xeac1ef462788b6 0x18ae0d981be8c53)) (q (w 0xd42316c1150c1a 0x782317c1150786 0x124e22881390926 0x232318c3370b21) (w 0x178c076408d836a 0xf6a31ac15d0c67 0x8b41b94637875e 0x5ca31cc3df07ba))) (q (q (w 0x153a31dc10d030a 0x144a2b5c56b016e 0x3b2244c48909c2 0x11742d545138bc2) (w 0x772313c6270b26 0x70231ec1eb033e 0xf8231fc095034a 0x13aa320c22b0462)) (q (w 0xbdc2c2446f88de 0xe42275c54d0b32 0x742321c14902a2 0x13ca322c1e70256) (w 0x13e421444f389fa 0x192627f84608c8f 0x123607f8003091a 0x118623184610005)))) (q (q (q (w 0x512231c11302e9 0x141c24e464b828e 0x814104464d8956 0x40408181930c9f) (w 0x15c409585628ca3 0x11ce23984ae8ac7 0xe52257c4a90a05 0xf3a329c0390076)) (q (w 0xf3a32ac27b02f6 0x19661ab865784f6 0x181a32dc3a1088d 0x197617186078612) (w 0x112a32fc2b1082d 0x12c2914661836e 0x5240a681708cc7 0x139e28384e68ccb))) (q (q (w 0xa72333c1f10895 0xe5c2264669855a 0x19b623981cc8cd7 0x7822ecc5d902b5) (w 0xad4226466f83e2 0x12d427f84cc8ce3 0x19ce1cc843c899b 0xf3233ac1990381)) (q (w 0x13f427246778732 0x19e632681d289cb 0xdca33dc3030425 0xdce1ed83df0242) (w 0x19ea33ec2c90425 0x141c262467b8602 0xfec21644ab8956 0xd5421944c586aa)))))) (q (q (q (q (q (w 0x1a0609e81748cff 0x12d206bc0d70949 0x129610580030c92 0x2240438023003e) (w 0xcea00fc0a10146 0x84a011c3c30782 0x69c0f140878502 0x2860f681e08113)) (q (w 0x1522051c0c701fd 0x86a063c575017a 0x13842774227844e 0x192615a83f2896b) (w 0x112a341c13f0111 0x9541724685860a 0x69c1fc468785d6 0x1a2e0d081c08d13))) (q (q (w 0x3aa346c5070905 0x171c213468f8bfa 0xc8a213c3fd089e 0x17f40e845c78b92) (w 0xb8c01d82488d23 0xfbc20b469385ca 0x97c1da4695836e 0x1a660c983dc8d2f)) (q (w 0x113a268c68d09a1 0xb1433e45118a22 0x21e13e80868cfb 0x1a3611e80b905ad) (w 0x1a6e07585c1064d 0x3aa34ec0b701d1 0x137a244c44f0912 0x69c1fa44b5896a)))) (q (q (q (w 0x1a7e2f080e889bf 0x462350c2d30639 0x3e404c46a3823a 0x1436286844e8d4b) (w 0x1432353c2fb0b8d 0x10dc282c5050a0e 0x1aa608781c28a0f 0x6fa25dc4bb0415)) (q (w 0x171419046ab8036 0x11cc28a43218a12 0x1ab620484308b8b 0x73a357c2690669) (w 0x64c10446b183ce 0x1ad613783248d67 0x13ea2e0c5c101d5 0x6c08c45cf8b9e))) (q (q (w 0x114a35bc1bf0382 0x174422746b98772 0x1aee15484308ba3 0x114a35ec07d0381) (w 0xd9421946bf877e 0x12de25b820a8d83 0x10b2361c1a3020d 0xab421646c586ba)) (q (w 0x1b1e2038446885b 0xc92364c0c303a5 0x113c284850b09ae 0x142e08f83708a13) (w 0xfec21b46cb8866 0x12e625c820a8d9b 0x113a26dc4db0845 0x122c07643218642))))) (q (q (q (q (w 0xc92245c4b3011e 0x1b3e02682630c3a 0x70a368c40b0861 0x10c2369c109011e) (w 0x121c07546d58656 0x994263c4c709da 0x133410546d7809a 0x133627084d28417)) (q (w 0xbaa269c67d0861 0x171422746d9819e 0xdce1dc83728b8b 0xe3c1c6803d048d) (w 0x17162e281ce8db7 0x114a36ec30f088d 0x20c0e046df8636 0x13407546e180fa))) (q (q (w 0x1b960f8844c8dc7 0x232355c6ab0381 0x116c27d407780ee 0x13ee04b86a8811b) (w 0xa2f3c45f0bcd 0x11ac001446988d2 0x1196232800288d7 0x3fa001c4670005)) (q (w 0x124407f4467891e 0x113e28a844e81ff 0x11da23ec4fd08f9 0x138423f447789da) (w 0x11ee259847a88ff 0x1192247c4ff0979 0x13dc00144658a02 0x119e27b84668007)))) (q (q (q (w 0x11a2248c4f7096d 0x135425c446989aa 0x11ae258846a8967 0x73a258c2ad0d29) (w 0x2f435844b78bf6 0xa6c04183f48973 0x135612f83de897b 0x77408280390285)) (q (w 0x5240a144e183be 0x17441e644ed83be 0x13f626880ea89ef 0xfe227fc2ab0c91) (w 0x99a280c3f5055a 0xeec2294267898e 0xf840a783b48a2b 0xbdc346464987b6))) (q (q (w 0x1aa623783cc8d2b 0x1ac61dd832b08a5 0xfda373c68f03a1 0x131c13146e9851a) (w 0x1bae0268273098f 0x6fa376c39909ed 0x13b404446ef823a 0x5dc1044089834e)) (q (w 0x1bc60cc85e489db 0x1b7a244c04d0911 0xe7405146f38772 0x17441e440a3873e) (w 0xe7e1cc83c8873b 0x10b237ac40f0861 0x11321e9c69307a6 0x6e420b442d8372))))))) (q (q (q (q (q (q (w 0x41a37bc447089a 0x82c14946f983fa 0xa4e13783208417 0xc4e18983150425) (w 0xc861ef822d07b9 0x10122dfc3bf0b7d 0x6c621184290362 0x68c202c40d07e9)) (q (w 0x1bf612b82488df7 0x17ba37fc26f0b95 0x8e413145ef8772 0xd4c114834c8e03) (w 0x1c0e2fc80e88453 0x1c1609f80c903c1 0x1c1e17380810539 0xc62384c29d05c5))) (q (q (w 0x4d41db431981ea 0x782385c395071a 0x1922386c1ed026a 0x192610683bb06be) (w 0xb9a37bc3ab0ded 0xa7400480810492 0xd7c19e470f8d26 0xe841dc85ef0db6)) (q (w 0x1c460d381be86bf 0x119e23384990259 0x79c19285f10879 0xd9c109443d85f6) (w 0x1c4e1ae84328be3 0xb1e16682c70425 0xf6a166c3670865 0x106421843678746)))) (q (q (q (w 0x1c1e38382e28e2b 0x27e034809f01d9 0x113238bc411085d 0xcf238cc3a903f2) (w 0x13141e4471b877e 0x182426e846f086e 0x6e420c443789b2 0x1c761b48432898b)) (q (w 0x10c238fc411020d 0x7411347218822 0xd9e0438366844f 0x1922391c29707f1) (w 0xe5c22446498456 0x1c9e0d381de8e4b 0x11221cfc26f073d 0x12f41f94729875a))) (q (q (w 0x1cae0f68208897b 0xdc2396c1a70d6d 0xe8c109472f8242 0xda41ae81188e63) (w 0x1cd61d484488e67 0xf3239bc199037d 0xff421d4739896a 0x1be610086f88e77)) (q (w 0x8241aa81770795 0x1824366473d885e 0x1cfe1b086988d9b 0x13d20d5c1ab03c5) (w 0x23c2ea44f58966 0x136e26d83268e83 0xeca37bc2110ded 0x12d41e747438422))))) (q (q (q (q (w 0x1d1613d85e7096b 0x1a52065c0cb03a1 0x13f4346469589fa 0x6b40e047478172) (w 0x1d2e1a384528e93 0x10bc3a6c2b10831 0x9ec39c85e68e9f 0x1d4e0dc842e8ea3)) (q (w 0xf3a12cc259008d 0x1d5e237875586aa 0xd661ac835b0145 0x2fe05f80c108d5) (w 0xfca060c27f0c51 0x5d2314c2b10552 0xb8a0bac1730c96 0x19f2325c2e70102))) (q (q (w 0x98a1b3c2c506ce 0x13d40d8461d8c3a 0x78403f81dc8363 0x1d6605c80ea89eb) (w 0x79c32284af0ce5 0x180c084815c895f 0x4040c186388eb7 0x35e06b815c8307)) (q (w 0x176633b812b0bb1 0xb92129c2530509 0x2a3aec213055e 0x1a1c3ae475f80f6) (w 0x5c61de81708d0f 0x7323aec1150385 0x40c3a4464d8c9a 0xc5a3a4c1c30232)))) (q (q (q (w 0xc5e225844904be 0x5623b0c17b0a39 0x63c39541598c06 0x1d96027815c8ec7) (w 0xeda3b3c4430989 0x19340af476982a2 0x1dae203842e8c9b 0x1b6414e82ab05cd)) (q (w 0x1cde08487368db3 0x1cc23b6c3b10899 0xe6421c47318c82 0x119424a810a8edf) (w 0x104021848c88cb 0x125619b83e68083 0x1dc61c782570729 0x144a3b9c273079d))) (q (q (w 0x1874193477580aa 0x154a30ec45f04de 0x98a3bbc56f016e 0x1da40f0477984de) (w 0x113a3b4c771071e 0xf04340466d8cda 0x1dee0a481448d03 0xa7e16e82ab053d)) (q (w 0xaae22482b5082d 0x9741da477d889a 0x86a12ec3dd07c2 0xaac38c421b8452) (w 0x105a155c1f90752 0xef40c146718ce2 0x19c420a4183875a 0xbbc1788558882b)))))) (q (q (q (q (q (w 0x162c16085368ce3 0x1dfe1e184528a6f 0xd423c0c3a107b9 0x4cc0f04351877e) (w 0x152c17d858c877f 0x9c429646718ce2 0x14bc1fe852a8f07 0xee41dd833a8a57)) (q (w 0x1e1e20384488f0b 0x1ba23c4c25f0765 0x19c427546e987f6 0x11243c4844a89d7) (w 0x5c00d81728ce3 0x6fc3af84510f13 0x8c4285478b8386 0x1e3621784310a17))) (q (q (w 0x1064158820f0d95 0x83414546cb8f1a 0xd40a242898512 0xd5c1e5428b82e6) (w 0x1e461f6833c8f1f 0x196a3c9c1f10411 0xf72216c3a1085a 0x3423cac35d0776)) (q (w 0x21c19a40d18076 0x1e660c987928f2f 0xb5a3cdc3a10891 0xa0c109479d847a) (w 0x115c1cc839c8507 0xdee095837a873b 0x16ca3cfc5f702b9 0x1896312859908ba)))) (q (q (q (w 0x14d23d0c3bd08a5 0x16043d1c5770582 0xfbc04181ac8f4b 0xf640b84083836e) (w 0x1dca0b8c22d06e2 0x84414343d988de 0x6dc0df4287841e 0x114c0b382088f4f)) (q (w 0x60410082088f53 0xd601a816e8f57 0x70c0df807b0359 0x1ebe1e084528f5b) (w 0x11a01ac03502e5 0xac439847b184c2 0x1cc6219825d085e 0x1e923d9c36904b9))) (q (q (w 0x1d7a3dac2b90866 0x1ede0ef81e10272 0x1ee617682e509d5 0x13a4176866b0799) (w 0xa4e13784750526 0x14625d805108d5 0x19ae02a826f0d35 0xa7a34dc2b50ecd)) (q (w 0xc412c429f8102 0x9661dd873e8063 0x1cea33bc4570ced 0x115c339473b88aa) (w 0x1cfe1dc87808ce7 0xaaa35ac45f0d69 0x117c1cf42ab820a 0xd9e1dc8366873f))))) (q (q (q (q (w 0x1eca257c457095d 0x116c2e747678202 0x109e22a84268b9f 0x136a3a8c45f0ea1) (w 0x115c21b44db88ba 0x174002805e886f 0x17e22c843c80bb 0x17621afc20d06bd)) (q (w 0x117c149443d88ae 0x140420d83f48527 0x17663bd816c8837 0x8223bdc3370685) (w 0x9c4297478183fa 0x1eee04c81c08f67 0x15242bb805f0b05 0x6b400381188f7b))) (q (q (w 0x1f0600b81c28f7f 0x1e323e1c32d08a5 0x2a404c47c5822a 0x1f163e281c28f8f) (w 0x8a61a6822906e9 0xd3600b875f037d 0x148a1bac0170131 0xf40a047c984e6)) (q (w 0xd2a3e5c38f071a 0xd74217434b867e 0x1f3e0d081be8f9b 0x1f4621781b70381) (w 0x1dc61c78771076d 0x160a10dc21b06a5 0x923e9c57f07fa 0x7ac08347d5846a)))) (q (q (q (w 0x13123ecc1ed0faf 0x824219842f0562 0x41c0c9879306d2 0x13163b1819f034e) (w 0x13823edc07903bd 0xee43e144e183d6 0xcce19983e28f87 0x1f7620d81110675)) (q (w 0x1ca61d684150e51 0x28a3efc0fb032d 0x47438847e184f2 0x67c08347e38e5a) (w 0x1f9e0c0872a8fcb 0x16a23f4c2ad0831 0x8223f5c5ad07fa 0x7ac31e87ed82c2))) (q (q (w 0x1fc60c282088fdf 0x13d40f0803b01a5 0x2d4059846a8fe7 0x11ae0a7872a8167) (w 0x1f923fac46f0ced 0x1fde0f181e103ee 0x76e0f9819f03b5 0xe4a0f9c19f0c19)) (q (w 0x1f9238dc3910e36 0x78a3fcc18d0322 0x6940e081e380f2 0x1c4400d81c08ff7) (w 0x1f940e047fd834e 0x200600d810f0fff 0x200e1b882310861 0xa7e258829f0895)))))))) (q (q (q (q (q (q (q (w 0x7b409a85db0555 0xa6e16e829a826b 0x19c43be8743082d 0x1fce16f87f28e87) (w 0x1f94402c1210f25 0x643e043b18762 0x8b411584328033 0x1f061658098845b)) (q (w 0x201e0d3819f0831 0x1df2404c14d0069 0x1e4c405c743029e 0x203e08a81be901b) (w 0x1f92408c1d50411 0x204e0e081c30222 0x86a40ac4e90ced 0x1f1c0e1421b8222))) (q (q (w 0x1f94090811d0866 0x26240bc1df0412 0x141439d48198012 0x1ba421d450588aa) (w 0x133428186e985aa 0x10ca266c5df08ea 0x1d3e1b4873b8e9e 0x52c1e183810285)) (q (w 0x7d60fa81de9037 0x17a240ec10d0385 0x3f240fc04d0bc2 0x152a410c1c3012e) (w 0x152e07585e9016e 0x82422483d7085d 0x8240c786b30e3e 0x208e10081068e3f)))) (q (q (q (w 0x1212412c6f90e3d 0xcdc2a583e709e6 0x15ec2b2857f0af2 0x4ac05b855087cf) (w 0x120c2fd81cd039e 0x6641f345518a96 0x35402a8299010a 0x156c16780a90156)) (q (w 0x11441de822d0c96 0x9641f180870b6e 0x1104203840f0d32 0x10bc21983fb0886) (w 0xda439f820303e2 0x21641281930e3e 0x57c06ac12b0af5 0x15942a584870bfe))) (q (q (w 0xef42ad80550e7e 0x2b4092810903e2 0x10bc22086990866 0x64c38f820301fa) (w 0x1972056c82506d2 0x94c056866908a2 0x110434c83e3045a 0xda43b58085085e)) (q (w 0x21638f88250326 0x84a056c23d0b09 0x103c1f1822d04fe 0xda40c9871f0882) (w 0xda4042842f104a 0x11041994085904a 0xda4042842f0866 0x21638f88250326))))) (q (q (q (q (w 0x112214cc1f103b9 0x11742e5433383e2 0x56c2f185e887cf 0x56c2fb82628b6f) (w 0x192e0cc86b68bef 0x113a2dbc04b0b6d 0x1542e1415982b2 0x115c288465d8d6a)) (q (w 0x98613083b68e3f 0x5dc39fc0550c69 0x4242af81b90412 0x6dc0e0808f037e) (w 0x7b409985da904b 0x8c1c48142904f 0x32e06582d69053 0x30c415c04b01d5))) (q (q (w 0x20be09585b6905b 0x84a418c2450729 0x23c0744833852a 0x6a435e83f8906b) (w 0x12fe25f82188d7b 0x3aa41bc2fb0a91 0xb2c218483980aa 0x20f604785129077)) (q (w 0x142241fc0b70a91 0x21062a482fb04e2 0x1ba6304861f0dd1 0x147a421c1ff020d) (w 0x7ec42146598cb2 0x3be2fe80ee9087 0x15dc13d82fb0a11 0x894252484588ae)))) (q (q (q (w 0xa4153806f001e 0xc8c192843b04a2 0x37406d80eb01d2 0x11fc23885f30a06) (w 0xbec0e784ad0952 0x3e22c81e7016e 0x112a014c1b30c35 0x3cc28f406f880e)) (q (w 0x376095866c81b7 0x112a128c17702b9 0xee41ef42a78c0e 0x3742bd447f8742) (w 0xd4419f834e894b 0x12a62f1815a86a3 0xe4205fc093017d 0x17c2336c147029e))) (q (q (w 0x17c61ef83e1075e 0x73213fc27f0505 0x1e243af42838256 0x4543ae81bf006a) (w 0x1e340db86ca8f13 0xd601a878a908f 0x18443b582310e5d 0x1bc11883128e5f)) (q (w 0x200a037c6110ed6 0xf3a3c5c7170822 0xa4c27482b90cfe 0x17a233fc26f08ea) (w 0x6a4391480380aa 0x212608687ac8e47 0x1eb2425c4110f59 0x3b2426c15d0212)))))) (q (q (q (q (q (w 0xf72369c15f0da6 0x62c35b47318e62 0xff42ac484f86ba 0x5405745558aaa) (w 0x1ec63d880e6802b 0x57a2e1c5c3064d 0x49c2f1c0ed0bc6 0x214e1b483e090a3)) (q (w 0x1cc242ac29d05d1 0xb1c218473186d2 0x5440a6879490af 0x1cc60c987308f2b) (w 0x2166138826f0a51 0x216e3b183690fc9 0x217639581470141 0x1d6242fc27b0a11))) (q (q (w 0xad440348618bc2 0x218e22b8592856b 0xb3a432c271064d 0x10bc15788678462) (w 0x18742d142af8862 0x21ae02a80ec90d3 0xa84125805300a1 0xb5416b8759051e)) (q (w 0x171c30f82250ba6 0xbc42868509089e 0x18540a140518172 0x20cc1f9405383ba) (w 0x8961b583610676 0xf601e83850df9 0x92e22882450721 0xa3e0f0813f0e85)))) (q (q (q (w 0xa8613784b50d69 0xb5e29782ef0a41 0x138a03bc2b700ed 0x2e42c442b78916) (w 0x5408c43618aa6 0x23c3ad81c2802b 0x1a721c2c513089e 0x1712245c1990bca)) (q (w 0x4443d644b58332 0x2a439984328dfb 0x1d6e0e081bf0d56 0xe4423f832104a5) (w 0xefa436c4510742 0x1f9435b486f83f2 0x1400380d290e3 0x41c3f281f490e7))) (q (q (w 0x7de0fb83be90eb 0xefe190825307bd 0x10cc308811f0f59 0x158e2b185a490ef) (w 0x2a060c4510181 0x57a30ac6150d56 0x4ac06e87378e6e 0x73206ec44f0c06)) (q (w 0xce410d47378e6e 0x201c218421b88a2 0x1d5627487548673 0x215a43cc30d0899) (w 0x1f2a42bc441074e 0xe3e228838f0292 0xe3c1c682550899 0x21ee22886db08a2))))) (q (q (q (q (w 0x10ba43ec36d0425 0xb6c226487f8816 0x2206228838d071e 0x21ea364c12b0d91) (w 0x51c083487b9102 0x220e0c981069103 0x1ca2442c1f10e86 0x2dc07548878402)) (q (w 0x147c42085829113 0x168c04285a49083 0x1542a5488b8b4e 0x17e43ac488d8ace) (w 0x7f433842f185e2 0x63c08345f9820a 0x174c075488f8326 0x22363ac888c9123))) (q (q (w 0x224e22f84590b59 0x22562b7812b0b45 0x41a2f4c5e90ae5 0x1d9e22887670e56) (w 0x148c3e4804f0879 0x156c06e8564912f 0x226622e858081bb 0x154042857b01ba)) (q (w 0x226e2ad820903ca 0x17b244ec3850ab5 0x15c42ab85eb016e 0x226c0bb889d08ba) (w 0x15407880850af6 0x3742bd489b8ab6 0x156c02a80dd83ca 0x22543bb86e6913f)))) (q (q (q (w 0x79444f845f0ade 0x156c078889b00aa 0x40c0828196912b 0x8240bb889c913f) (w 0x156c02a88951143 0x1ddc2f685ea9147 0x5dc451845f0ade 0x226c2bd88950412)) (q (w 0x22562ad80f100aa 0x156c02a80dd0411 0x66434781cc81bb 0x15643ad812b016e) (w 0x1164312888b0ae6 0x79402a80dd08ba 0x22542ad820901e2 0x15444e40dd878e))) (q (q (w 0x66433c489b8ab6 0x1d6c09585eb016e 0x189444585730ab2 0x15444d845d08b2) (w 0xf1c06e817701e2 0x1cda06ec8950ab6 0x17fc24185fb0256 0x4ac3264679890e)) (q (w 0x19343b0856e8c9b 0x7040e181990212 0x15ba39bc055107a 0x193424d8573102a) (w 0x70c0cc810902ba 0x224c39b883d0382 0x15ba39bc05510b2 0x79445047618ee6))))))) (q (q (q (q (q (q (w 0x224c2bd80550e6e 0x156c44a80dd01ee 0x223c0cf805281bb 0x14e0f88793031e) (w 0x7ac3b386251081 0x1cde07b80f10412 0x64c3f284e1020d 0x3740298737031e)) (q (w 0x33c437881680a7 0x7c430a80970ebe 0x69c40547378c7e 0x7c431f86150e6e) (w 0x3aa39bc31d0f26 0x128c42e84710162 0x42408e815d0fca 0x15439b81c10386))) (q (q (w 0x1e4c0bb80f7113e 0x37602980dd0ab6 0x160c2a482fb0cb9 0x210239bc08f0afa) (w 0x37407880f71126 0x13b42f5405380a6 0x121c33c85ff03ca 0x153405b86e281bb)) (q (w 0x14c2bb467981e2 0xbc613782f080a7 0x1bdc01c83eb05d1 0x181c14281410cb6) (w 0x824190838b0292 0x214228886d08fe 0x190a0a0c3a110f6 0xa1622883a5077e)))) (q (q (q (w 0x151a1c5c17b0ee5 0x1cc21d2c54b111a 0xbec35a43bf88a2 0xa16142810687d7) (w 0x6cc142814d020d 0x1d6c3128512850b 0x23c37c855b00aa 0x14c07b82850382)) (q (w 0x6cc39b81c0850b 0x2a32dc55b01e2 0x1d6e0e086ab012a 0x1d9e0e188210ebd) (w 0x5ec28e80b70a31 0x15426348158eee 0x20543cf8262898f 0x1d6c3b38109098e))) (q (q (w 0x524321824b0472 0x216432d810702a2 0x154078828508a2 0xc7437c855b01ee) (w 0x115c1c244c780a6 0x131c2c985990b6a 0x3dc02a82850df2 0x18cc0ab42858ab6)) (q (w 0x6fc093808f0212 0xb6c0db83910382 0xe842268449020e 0x63c0bb855b08a2) (w 0x42431a41578412 0x5dc0e081bf011e 0x156c16dc0550412 0x189422744c7850a))))) (q (q (q (q (w 0x49c12583d70866 0x174c2ff817702b6 0x2a402a80ed090e 0x3dc0e18767011e) (w 0x18ce41f856487af 0x1e7e238865b81d6 0x205e3cf84a302b9 0x131c1eb810900aa)) (q (w 0x8240bb80f102ae 0x156c029828500aa 0x21641314157863a 0xf5e26480f700aa) (w 0xf5c2b486790a45 0x4240ae84a308e2 0x92c11c875b0ece 0x65c0a3814f0cda))) (q (q (w 0x5dc02a831d02ae 0xa14078820901ee 0x55e02984510ab6 0x1f9438682e10cd9) (w 0x1f64104831d0c2a 0x14c22881570c7e 0xe9c41983f682af 0xe541c8833d0882)) (q (w 0x914005428588a2 0x9144288284848b 0x47c088821d046e 0x25405480a70212) (w 0x13ec0e081bf011e 0x90424884c0843b 0x154120c263049a 0xa8c120424d90b2)))) (q (q (q (w 0x17d426b8325064e 0x9c07684870902 0x189c1b7821f0ebe 0x29c10d8877024a) (w 0x70c3d6808f0152 0x15427d810306ee 0x88412640a790b2 0xa8c42c805504ca)) (q (w 0x215c3138325064e 0x98c11c802b0722 0x132c2ff815f024e 0x3ac44885c1090e) (w 0x1541bb8451102a 0x29c084881710b2 0x8141698055043a 0x29e14481030202))) (q (q (w 0x8742418199096d 0x148c2a68679016e 0x50414480a70ad2 0x8140f280f700aa) (w 0x14c2ad831d01e2 0x29e0ab81030202 0xe441cb83cd0af9 0x11bc2ff815b024e)) (q (w 0x114442c80ed090e 0x506313857700aa 0x23c04a876b048a 0x48408e81c30f5a) (w 0x81405381770326 0x40c029831d01e2 0x55c07b84fb0202 0x10cc0a040a78ab6)))))) (q (q (q (q (q (w 0x254054831d048a 0x48408e81c3011e 0x29c10481770326 0x3dc27d80530ab6) (w 0x14142bf40a782ae 0xbec06785810d06 0x160c2bb800b077e 0x18fc27d81010a92)) (q (w 0x7c40f2831d01e2 0x92c130803e8283 0x50400580cf027e 0xc74122810103e2) (w 0xa3a01fc4fb0c7e 0x50618e800b019e 0x5042ad87370aed 0x1c440e180a90866))) (q (q (w 0x8240c98121023a 0x29c31f80f1007e 0x40427d80f700ba 0xfe02981570206) (w 0x144a029c04b10c1 0x63c104405d8096 0x5060258384814f 0x10440abc2af0895)) (q (w 0x17602e851e8437 0x172a0a0c1410a2d 0x1dac3d6421d84f6 0x41a10fc11106ca) (w 0x3f40c8818d0436 0x65407e42218412 0x18cc33542418412 0xfc3d2824b8afa)))) (q (q (q (w 0x1eb2126c31f02aa 0x11fc220811f044a 0x7c422883df07c2 0x20e2112c19303fa) (w 0x138c2e982618c66 0x8941348327050b 0x9340c980fd0182 0x55401f87a5063a)) (q (w 0x30637c81f1063e 0x8240bb82930af9 0xfc3d280c10482 0x92a060c31f02aa) (w 0x7f437c88770572 0x884060808503e2 0xc7c0aa803f0182 0x88602a82f08183))) (q (q (w 0xf3c0ae835b08c9 0xb042b8422582f6 0x936070844c8497 0x9c429682c10a2d) (w 0xe12144c323064a 0x824147c17700aa 0x30606082030527 0x27e2e9847b013d)) (q (w 0x73a151c859064d 0x172a170c565018e 0xb042d942f190b2 0x92c299435b8a8a) (w 0xdbe18f87a48497 0xc8a1bbc8370b05 0x155a1c2c377050a 0xbbc3d9439585f6))))) (q (q (q (q (w 0x147a1dfc3270646 0xbec2a943cd84e2 0xbbc1ad43d78b5a 0xe542d9435b8512) (w 0xd6e1ad83be872b 0x9221dfc82b0a3d 0x1e41db82e90f96 0xabc10882a90012)) (q (w 0xd8c167831d0132 0x10c421783450f9a 0x18ac0e086b70d56 0x114408281b30372) (w 0x14c41f5853e8493 0x15f41bb86b487c3 0x9a41bb832487d7 0xa1422883eb07be))) (q (q (w 0xa4c0a8814d03fe 0x55401f8249020e 0xe12124c293063e 0xc7c0aa803f06de) (w 0xe1614981fb050b 0xe1408381ff0509 0xa4c3ec82930492 0xa160c988528493)) (q (w 0x9a4142438588a2 0xa1622883270546 0x914320864d10d1 0xba42b282cf0472) (w 0x39418e8451063e 0x1cec15880830352 0x4740cc8433085e 0x704084811f021e)))) (q (q (q (w 0x3b4058808f0386 0xc7c0aa803f1072 0x1540f7810303ca 0xa4c14284e30ba6) (w 0xba2122c24901e6 0xe2c2c442858e02 0x11bc2fa82850a42 0x121c076428590b2)) (q (w 0x37c0478083050a 0xda40e181bf01ca 0x10c42198355023e 0xa4c0f782450572) (w 0x1a8412480f300aa 0x3cc1e64245863e 0xfc122836f064e 0x9162e4831f02aa))) (q (q (w 0x47409087110e75 0xe141eb42858206 0xc8c193826f04d2 0xa8e42381c28527) (w 0x92412285c90525 0x15415b81c28527 0x47c1b482b787d6 0x55401f82930f6a)) (q (w 0x92618f8249048a 0xfc1b783770b8d 0x92418f824502aa 0xc9413785ba848b) (w 0x1eb2124c31f0646 0x1f4c21d42938c56 0x42a174c5830b02 0x304122410b8236))))))))) (q (q (q (q (q (q (q (q (w 0x15442c85c28183 0x916079864e8237 0x18a41c2c36d059d 0x2221c5c76b0c22) (w 0x1e40d586890712 0x70404c80090dc2 0x2260d387fd08a6 0x6340a7887901f9)) (q (w 0xa940d841ab8412 0x173c13b824f0b7a 0xf9c2e3850f06ae 0x9de08288868363) (w 0x902152c7f90d6d 0x41c270842d01c2 0x21413b87e503be 0x1e417543cd83e2))) (q (q (w 0x43c04c86e107af 0x2621f3c1bf0382 0x7041fc810f052e 0x7fc2a44297837e) (w 0x15940c7800f0412 0x68c1f5c1070b06 0x110628a86b70332 0x1874131809f0995)) (q (w 0x210c10444658472 0x10f43de847b82ee 0x15f402a839904de 0xc7c2c185650af6) (w 0x147c0bd809e8923 0x113c2a485cb01e6 0x15f4007805504de 0x1adc0cc85830aca)))) (q (q (q (w 0x30422084910d7e 0x1e9437f409f82aa 0x98a220c31f0afa 0x66413881cd0956) (w 0x15ec14b851f0256 0x15417382390aca 0x81407980df01ca 0x1ae4104833b03ca)) (q (w 0x40408181930a2a 0xa5c1c383e681bf 0x10c41c2842e81cb 0xc9214bc2950106) (w 0xe1605882ed0b82 0x1194175c2eb05c6 0x3cc28f817b052e 0x15404d80c1063e))) (q (q (w 0x3c2a4844104de 0x15942c180e50332 0x26c04f80df0afa 0x36a072c0c108a6) (w 0xe6421e87bd02f6 0x15413780e50af6 0xc7c2c185650afa 0x30404d809f01be)) (q (w 0x9ec0bd843c813f 0x64407e40db8096 0x40408182050412 0x15ec35c857c81bf) (w 0x187c26b879d0d6a 0xbbc40184830902 0x15d42c185650186 0xa5e0a7820881cb))))) (q (q (q (q (w 0x4de09b839302a2 0x10ca1c9c2ef0cb9 0x14dc43243e7868e 0xb5e144835b05ae) (w 0x37a1adc5e90b19 0x30407240df81e6 0x1f740df409f813e 0xd2419d40e58206)) (q (w 0x554044809e8883 0x1afa04fc09b0182 0x55435b84658182 0x30428a84908957) (w 0x12ba248c1550d6e 0x1242257c2fb016e 0x3cc02e44918956 0x160c2b2800f0a92))) (q (q (w 0x17604784910332 0x1cea248c0c10a29 0x1f4439d435d86ba 0x154250815c8957) (w 0x6cc1048177096f 0x5543998007035a 0x1d2c42344c18212 0x7040e184ab0982)) (q (w 0x11ec0ae44c18182 0x138c30185d3074a 0xb5e04d805505ae 0xb9a1d2c0c10d71) (w 0x2c417680e70062 0x11c42f980eb0512 0x9040bb815d0946 0x4140d981b50412)))) (q (q (q (w 0x4240e080c1063e 0xb5c1f580550386 0x7040cc809b0982 0x27c02e81c30212) (w 0x8240d983ea8063 0x7040cc8031032a 0x3c2ab403180ba 0x173a144c5710b66)) (q (w 0x15f42bc82d78fa6 0x5721f5c5810f4a 0x15430e447b80aa 0xc7c23283ea898f) (w 0x26c04f805d0982 0x3cc2a444cb8062 0x36c2e3851f05f6 0x15942bd87a50afa))) (q (q (w 0x153a27dc31f0b06 0x169a046c555011a 0x13ea290c5730256 0x17426080310996) (w 0x183a018c09f0136 0x16b417c846104d6 0x1bf202ec26f049e 0x9c42e5424f8206)) (q (w 0xc7c04d80df0a3e 0x47c3da426b8062 0xc413581030f5a 0xc604f809b063e) (w 0x1244135c76310e1 0x170a17cc1550062 0x11862be805504de 0x1caa260c19f09c1)))))) (q (q (q (q (q (w 0x1cea265c7e50ff2 0x1afc22984c1068e 0x118227dc1c309c3 0x155617c8537811e) (w 0x7bc30182510411 0x216419380fd09c6 0x132c128c31f00aa 0x170e0e081c30212)) (q (w 0xbe404d80310aaa 0x132e26581be8aab 0x1c52151c2a30d6d 0x1cec1b8820f0462) (w 0x1d3a2e4c6b7033e 0x90c1da45e98206 0x47c0d2800b07c6 0x70c0e082e7021e))) (q (q (w 0x3ac04786b90162 0x13ac23880550eea 0x171c2ef826905da 0x404060831f0b96) (w 0x90e0c9820903de 0x204c2f9c08f0ee9 0x17cc0e146158202 0x185408186cb0cdb)) (q (w 0x24c02e46158486 0x1dd42e585c70122 0x43c0d2800b004e 0x90c2f981c30382) (w 0xdba013c0310aaa 0xf6428f405d8136 0x1cac24381770afa 0x6fc02a87e501da)))) (q (q (q (w 0x3040aa84e10996 0x90e15c843306aa 0x160c2ba83930af9 0x13ec04782428727) (w 0xc7c3d280c102aa 0x9c018809f0136 0x17243d2424385f2 0xc7c0aa82f90486)) (q (w 0x9c018809f0136 0x27c2f4805c8487 0x1e9202ec243004e 0xbe615c831f0d82) (w 0xab404782e50725 0x70c0df869b03ae 0x10c436582090832 0x40c15c80c1050a))) (q (q (w 0x90c02e82f90f4a 0xc7c04f8031004e 0x80405340278136 0x1bec02ec1070063) (w 0x27e06084530f0a 0x7040cc84a50ac9 0x64c10481e50be6 0x27e06086b9013e)) (q (w 0x29e07082dd10e5 0x2c0a183ad0dca 0xa640ef86e10072 0x27c0d381f10d12) (w 0x1ae40aa84530f0a 0x16dc296409f8182 0xb7623a86468487 0xb8217cc1fd0cc1))))) (q (q (q (q (w 0x8240f2820305ca 0x1b8403f81190326 0x66417c81ad000e 0x11cc2f981c10386) (w 0x12442e3844f05da 0x9c04f80c102aa 0xe4e3cc83cc85c3 0xc7c0aa809f05c2)) (q (w 0x2143d280270136 0x27e013809b063e 0x15ec2ba823d098d 0x42c0ad42e18afa) (w 0x11a4301849702be 0x131c193823f09c6 0x24c095805504de 0x11842b2857b0122))) (q (q (w 0x8040d5410b8afa 0x8fe04f85368357 0x8242e082030c65 0x154137811d064e) (w 0xc7c0d5857d020e 0xf360e081a30386 0x15942ba80c30cd5 0x80439a44198afa)) (q (w 0x162c1108556892f 0xf3420c42218b56 0x8fc013809f0136 0xf36203878c847f) (w 0xae418f86110f49 0x1adc08e82088833 0x106411f44a5837e 0x212a11fc0270136)))) (q (q (q (w 0x10662198431068e 0x42a263c6ff0af9 0x27c1a080c10d7e 0xae420c84528217) (w 0x3b405f80ea8833 0x128c11d84710976 0x8240bb85eb0bee 0x158c2d2805504de)) (q (w 0x10642dd824b0df2 0x1afc04d831f049e 0xb0415f82bb02aa 0x27c01380c10216) (w 0x105424b40bf847e 0x6b2085c2010752 0x47c08c86b7000e 0x10cc21884110f5a))) (q (q (w 0x55426382b906de 0x8fc04f80270136 0x174c41c4007817e 0x1b94176832309c6) (w 0x2c406084531036 0x176c0d381df0072 0x1ff400540bf83e2 0xf141c486890dc2)) (q (w 0x176c0d381df0072 0x1e1c3d2423f83e2 0x55411f881b017e 0x304229809b063e) (w 0x176c0d381df0072 0x29c00540bf83e2 0x2fa053c6e10dca 0x2fe0138007013e))))))) (q (q (q (q (q (q (w 0xb8404781ab1025 0x30435f831f08c2 0x1fdc07086e48357 0x1f9407e8147029e) (w 0x10cc1a381bf0996 0x20340f882090d82 0x114c26081ab0572 0x30418f81550d7e)) (q (w 0x42412841ab83e2 0x92e0e081c30ff2 0x23c08d81910549 0x6ac0aa87930496) (w 0x1c64070870c8497 0x1adc3fc87e501fa 0x7c410484330242 0x70c08e87e4849f))) (q (q (w 0x17cc128c7930382 0x114c1e2824f0556 0x5540d5824b0572 0x27c04d80c1063e) (w 0x1e05f8027000e 0x29a013c5e904d5 0x176c34481df0296 0x26e0f881a7104e)) (q (w 0x12bc04fc0f30a61 0x14f429f80db0a2e 0xd3a053c5330a8a 0x6fc21783ed044e) (w 0x44436083650386 0x179c0bd8616817f 0x53c0cb41ab8096 0x15bc00785528497)))) (q (q (q (w 0x18cc1df424f8b5a 0x25604a868a854b 0x1912155c04b0da5 0x89215dc4830bf6) (w 0x57409480710022 0x5ec15580eb0a26 0x13a41a0804b04f6 0x180c2ef847108ea)) (q (w 0x6e41044011889e 0x217c2964071913e 0x8962d583950253 0x15f42c180db0ac9) (w 0x29a06dc57b0a3e 0x3dc003849108ca 0x29e232849101b6 0x36e0bd85d10ee5))) (q (q (w 0x87415c843306aa 0x30428b86b90a7e 0x205423d421d800e 0x174c0e180eb0212) (w 0x46c271808f0c06 0x216402a80f1064e 0x135c3dc83248237 0x21ac09b84810076)) (q (w 0x2bc04780970ebe 0x20c3c88077046a 0xc7c35b810706e2 0x3c4368843110b2) (w 0x1ae408d82b90866 0x29c10e81550182 0x404090864e8077 0x10cc36880f10076))))) (q (q (q (q (w 0x87435c811b0572 0x1b2c3d6403b8182 0xa8c0548430815f 0xec057810300e2) (w 0x3040aa821d0d72 0x3c04f403b814e 0x151406f86b70332 0xec07b831f0a66)) (q (w 0xee053800702aa 0x14fa04fc3570ca9 0x11d4274809f0d72 0x3042a185170a76) (w 0x29c01d80f1000e 0x15e4277809e81bf 0x93c144879f0a3e 0x29c0aa86b70332))) (q (q (w 0x47415b40a780aa 0x40c08082050412 0x37c1d2803b014e 0x14c4245800e8077) (w 0x177c23880f3001f 0xec00385330a8a 0x1adc3df87ac814f 0xec07b80a681bf)) (q (w 0x3c05b82ba8077 0x3cc28b400f8a62 0x113c23886030556 0x14f4095800f0bbe) (w 0xec00385330a8a 0x14a41cc878e801f 0x3a01dc52f0a4e 0x1fac24a40a781e2)))) (q (q (q (w 0xa9208dc5a90b46 0x29c09bc5df08e2 0x56a007c00f01ee 0x154227860309da) (w 0x80c35c853d0256 0x3c00380c10a66 0x14ec274809e814f 0x462a1801108ea)) (q (w 0x29c29f853300de 0x80c07880f30a2e 0x10ca037c007001e 0x57415c849b0eaa) (w 0x12c3d681090356 0x227c037801104f6 0x82407981770a2e 0x29c29f853302aa))) (q (q (w 0x1c007820301e2 0x177c2388838801f 0x11c41304011816e 0x41a007c00f0bbe) (w 0x29e260806f8c26 0x2fe35f81a7017e 0x5dc28b827b0dd9 0x14fc0f7820901e6)) (q (w 0x3c35f853d0a2a 0x6ae00385450182 0x23c15c86150b85 0xf84137865d086e) (w 0x2fc28a853f0732 0x3c35f853d02aa 0x6ac29882fb0182 0xf8205fc0070a8a)))))) (q (q (q (q (q (w 0x11d410484d703de 0x22401385c9050a 0x5542a28543017e 0x2fe00780070182) (w 0x4440d386bf014d 0x138433640a78e22 0x6ae060800f02aa 0x16a42a980510b11)) (q (w 0x8761cc850680a3 0x6ac07880f70449 0x3c05f80a70a2a 0x882053c1550182) (w 0x2c1dc8683019e 0x47c054843301ca 0x1cb4229863f0382 0x5540d387110ffa))) (q (q (w 0x2fc07880a70182 0x10ec29741ab801e 0x142423a827b0a06 0xad43dc82e500a2) (w 0x2a421883fb0cd2 0x70c0f281d701ee 0xa143658209037e 0x9c31f85c90206)) (q (w 0x3c4060831f02aa 0x3dc3c14027801e 0x6ac01383950a12 0x9e05380bf01e2) (w 0x82407981770281 0x394083405183de 0x29e0d384c10c26 0x8740f282410a7d)))) (q (q (q (w 0x29c2a083fd0a0a 0x14f4028853105f6 0x30418f81550d7e 0x1514013841d001e) (w 0x76c0834051800e 0x2c409387630326 0x27c075815b0a7e 0x113c27484710c06)) (q (w 0x145c02584750bbe 0x7bc10480f302ee 0x29e003853b001e 0x79426b82410491) (w 0x2242a0850508ea 0x554053853105f6 0x107400780c1063e 0x9c00380510a8a))) (q (q (w 0x3c407b8840804f 0x1d8c0834027804e 0x29e2f6815a80a3 0x1ba05fc5cd0ced) (w 0x1c443f18349080a 0x3963c98453034e 0x51c37280e10cdd 0x3941c981970496)) (q (w 0x1d0a070c0fd0f26 0x5dc06086bf0cfe 0x3c01381f10f26 0x172a072c0070a7e) (w 0x27a0a0c4330572 0x14ec0a085430ba2 0x1c4429f827b01ca 0x40408e81210326))))) (q (q (q (q (w 0x55428b80e10206 0x1e4c00380c1063e 0x19ba003c00f004e 0x1540a386e5070a) (w 0x14540cb824b10b2 0x9c3c980c102aa 0x540e1409f801e 0x171c34f82b9011e)) (q (w 0x1dc33782ed0162 0x184c0a386e50666 0x27c13581970496 0x1c078879302aa) (w 0x177200ac00f004e 0x3ac17584870d52 0x154058829f0e06 0xe041bf866f10b2))) (q (q (w 0x10cc3be880b072e 0x9440df808f0152 0x3c40f8817708a6 0x1c4409081010206) (w 0x64c0608007023a 0x9c0078793002a 0x2c402a80a6800f 0x1fe414c81df024e)) (q (w 0x7c43c98177000e 0x1932003c027001e 0x48c3ea400f809e 0x9e06481f6802b) (w 0x42a03bc08504ed 0x1ec3ed409f820a 0x3061e18788814f 0x1e3a070c369109d)))) (q (q (q (w 0x114401a40e588b6 0x42e04285e8806b 0x1d12091c1050e51 0x1fcc0f0414188be) (w 0x76e04287308357 0x87a0fbc45f0541 0x3e433c421d8206 0x88601b86d8843f)) (q (w 0x1672112c63d020d 0x1ada08dc5ab0236 0x82211ac449036e 0x9260fe8241913e) (w 0x10e2127c1470285 0x182417e842306b2 0x143428281c70b7a 0xff40f384270a1e))) (q (q (w 0x10040e487e084c3 0x10a41e583cf0806 0x1c2bb426f8846 0x6760f4819c84ef) (w 0xefc0bc80b50919 0x11e4238804100ca 0x7240498091013a 0x109c28985df038e)) (q (w 0xba2020c51f0096 0xa4417f83e9033a 0x11a426784bb094e 0x1d6405a80b70166) (w 0x13cc15e82c3077e 0x24c04884710a06 0x177c23a850f0082 0x15fc28f804b0a26)))))))) (q (q (q (q (q (q (q (w 0x14d42c187d30a92 0x3d407d80f90b02 0x3cc291404184ee 0x23c2ea82a480cb) (w 0x12c2ef851308e2 0x3ec07a80410a3e 0x22143c9404184ee 0x7c43be866f0296)) (q (w 0x177c23883be8123 0x55426080910162 0x4dc020827701f6 0x24613b80f501f6) (w 0x197c20b82870669 0x15d2049c3050d0a 0x24c2a4851f00a6 0x5540f886b90492))) (q (q (w 0x3ec07a80410122 0x3d407d813704ee 0x11040e2405384ee 0xc1406980790136) (w 0xe40a1814b0dca 0x7c40d385db03be 0x2462298155026e 0x121c1ab817b07b1)) (q (w 0x147c152857d0af2 0x1ae435f823f0b02 0x9dc07a80fb0122 0x1040aa805308a6) (w 0x14e17686ae8083 0x12ac42d84e1108d 0x23c15281c30382 0x12c2ef851308e2)))) (q (q (q (w 0x3d402081550a3e 0x1e4a020c27701f6 0x3d409b8041051e 0x4da020c27701f6) (w 0x10404480fb01ea 0x1060aa827701f2 0x16342ac804b0eb1 0xa1408340898a5e)) (q (w 0x1cea048c14d03d6 0x152a04dc1030242 0x10f204ec5df08e2 0x16e416e40b384e6) (w 0x6142ad40b58f46 0x136430482e8826f 0x13ac2bb8859064a 0x26407b805b0442))) (q (q (w 0x7540eb816d0032 0x6fc0e181a503de 0x40c2ad810d0f5a 0x10409b820903ca) (w 0x1ec1ba816c8297 0x4340df81c303aa 0x3e407a82050ab6 0x82408081030296)) (q (w 0x186209bc041026e 0x6fa0a5c10d0782 0x8a20a6c1dd02c2 0x8920bcc1150786) (w 0x3c43d1413b8276 0x67642c88410b96 0x15e407283990b05 0x11d4274857d0af6))))) (q (q (q (q (w 0x1dca0e2c58109da 0x173c23a852b09d2 0x122429241d786ae 0x75e2be81d70ad6) (w 0x160c2a481e705d1 0xf3c134833505da 0xd5c23a84e90a06 0x75c2bc857d0572)) (q (w 0x1ebc2ad41d78aca 0x7160e2804103d3 0x1afc19f81790ab5 0x71609b8041038a) (w 0xfac07b819d0aed 0x16ac1ca86b4833b 0x165c421847509ae 0x1042ad877f033a))) (q (q (w 0x14ea0cec1c5026e 0xb5c2d0859f04c2 0x23623a84f9011a 0x71c15e82c30145) (w 0x14d421c842502fe 0xd5c3e985830a3e 0x13e4281808d0af2 0x75c2be856508ea)) (q (w 0x2360f287d90b02 0x234051c0c10ab5 0x67407a80f901f6 0x10409b81c5040e) (w 0x4de3d0855a811b 0x236046819d8082 0x7162a481e70ac9 0x8c20d87ef0e21)))) (q (q (q (w 0x8e22981a70ab6 0x1a9c2e680f30a9d 0x3cc29641c78b96 0x75e2e385e7072a) (w 0x7141ce80530ce5 0x1a9c2a440538572 0x6c42cc41c58aee 0x7be13c84b28363)) (q (w 0x11d426b85e70a3d 0x6c40e280f30aee 0x71c2c741b18f4a 0x75c2cb41c58b42) (w 0x1e942be81c50362 0x6c623a84d707ca 0xe74137806301d5 0x13a42bd851f0c66))) (q (q (w 0x177c238847509f2 0x3ac03180e4838b 0x14f405b8399073a 0x15940e285170a62) (w 0x177c238847509d2 0x14c2bd406386ae 0x160c2c0835700c6 0x3d407d85790afa)) (q (w 0x1ebc23a85030362 0x23402080230ab6 0x1524422851e8047 0x3e407880f70b06) (w 0x156c3bf80230afa 0x7ba011c19d0082 0x14a2029c0ff04ea 0x18e07d87770dc6)))))) (q (q (q (q (q (w 0x822046c1031091 0x2ca07fc1ff0302 0x2dc0e740b382f6 0x225c2c841b183ce) (w 0x1ae42c841c58ad2 0x106020855a838f 0x7c440581650c79 0x4ec0c2814a83af)) (q (w 0x75c3c9413b813e 0x8c020813b08a6 0x176c0b581be8277 0x186c09d8453034e) (w 0x4ee01181f10082 0x5ba0a5c6ef0d6d 0xe6c02941d78516 0x3940e483cf07fe))) (q (q (w 0x2d429185b90b9e 0x163c2cb85910a72 0x144423782f10b2a 0xbc42c940538f4a) (w 0x80c104817700a6 0x1e9408381af01fa 0x10401187ab011a 0x62410440538276)) (q (w 0x234083805303fa 0x4ec02080230f56 0x15f432c857880a7 0x8240bb85770b02) (w 0x14c07b810703fa 0x1eac046851108de 0x14e09d80410046 0x8240bb87730a3d)))) (q (q (q (w 0x16042bc83570df2 0x23402980fb0afa 0x144423780410046 0x14e02087af0276) (w 0x49c0b680490a25 0x15942278473039a 0x70c0cc81e5011e 0x61408681bf0412)) (q (w 0xcec37d87ab020e 0x4ec02080530f5e 0x3d403140238046 0x8e0ce802280a7) (w 0x106011877f0081 0x1eda031c4711059 0x53205ac09900f2 0x195c01d40e58fca))) (q (q (w 0x2fc2cd403b86ae 0x21d201dc03b0b42 0x21d205fc1e103f2 0x20c205fc0bf0266) (w 0x4340b7413b827a 0x1d2209ec3bd030e 0x2041fc41878dc2 0xe9c36e408180fe)) (q (w 0x1814083419d841a 0x5ec30041c98c1a 0x2ce02780b283df 0x7fe10882950d25) (w 0x16b2110c3a10db5 0x16aa112c45b08aa 0x14ba114c45508ae 0x1894020423f809a))))) (q (q (q (q (w 0x98625a84cc8493 0x1e72137c40b0d89 0x96c26a427589a2 0x96c12f837284f3) (w 0x79c05e826084b7 0xa16306816e84c3 0x7a2112c2250b65 0x200c2c241e9800e)) (q (w 0x30c27e82d4850f 0x11742c8428980aa 0x72c2ad812b0ac6 0xa3e0c783e28517) (w 0x7e210841f003d 0x892148c3ad051d 0xda413542258452 0xd8434a42298866))) (q (q (w 0xa6602682958b46 0x3aa138c2710d9d 0x218c2cc427584ea 0xe42ed429f9126) (w 0x20743ff40398e4e 0xa8e00b84628543 0xa9622888090925 0x11642d480850b61)) (q (w 0x42c13542ab88be 0x1b1c1d58212856b 0xe8c3e6833a856f 0xda40c786c28577) (w 0x1e1415d83df07b6 0xfdc1f980870cfa 0xe8c07083de8577 0x21c3c2833b06ce)))) (q (q (q (w 0xaec1f887cd0cfa 0xaec36f84bc8577 0x18cc3478282857b 0x1540f285650af6) (w 0x10bc1ea80f50412 0xee41de855b09be 0xaec1fa8199057a 0x97420588828577)) (q (w 0xaec21582c9056e 0x21c33e86370776 0x97615d842b0776 0x1ff42ea86bd0131) (w 0xa3e1d7828e857b 0xa3c08382bd0ca1 0x19f419d840b01ea 0xadc165825d010e))) (q (q (w 0xd9c15d842b0592 0x41a12ec2bb0856 0xe8c1ef818f0da2 0xee43e182cd0426) (w 0x63c2f8428f8e3a 0x12f42058106856f 0xcec13781068577 0x1e5c18d82b70576)) (q (w 0x974147871d010e 0x9bc228879684df 0xb14356425d84ba 0x32a12ec57f04ba) (w 0x19f416640bd817a 0x41a065c311061e 0x9be2bf86d10e3a 0x9bc0c782790631))))))) (q (q (q (q (q (q (w 0x97406584310812 0x151a065c6df0afe 0x9be2b3856d0e8e 0x744144812b0b0d) (w 0x120c1fc85fb051a 0x1544063854b0332 0x7943b1805504de 0xaec0c780f50412)) (q (w 0xef427f855b0cf6 0xb3406583b90f0a 0x15fc12e82ed0e3a 0x19ea065c25d065e) (w 0xf4a12ec32f059a 0xee43cb83350422 0x6dc252426f8636 0xf8c103842f0e9a))) (q (q (w 0x6cc06f4279810a 0xf54104826b0d6e 0x1c3c12b827d04f2 0x97413782c50e0e) (w 0xee41dd83bd0216 0x1b7c18d80cb07ca 0x73421a837a84bb 0x17ac24e85fb09ce)) (q (w 0x37a0e6c3370256 0x1c4c21886b7036e 0x37c1f282b484d7 0x9be1f2810b02aa) (w 0x16c00481ad0f75 0x186c3f386650032 0x3e4137855b020e 0x16e1f2810b01f6)))) (q (q (q (w 0x186c0dc86d50f41 0x12e42fe8758835b 0x160c2ba85490aca 0x16e0d6805a84df) (w 0xf94389826b077a 0x3d404286510196 0x9bc328864b0d62 0x21407a815500aa)) (q (w 0x45402d41ad84ba 0x32c1f282090526 0x6b42ad818b077a 0x41c0f580a680b7) (w 0x7040df88010132 0x6b63b1810b0fca 0x16a12ec04b0a3d 0x3e406583e5035a))) (q (q (w 0x32e22b857c80b7 0x1622135c04d01d9 0x115c2a985290532 0x5dc0bd80a284f3) (w 0x9f6047826a8147 0x242144c7a70861 0x9f40e1409183e2 0x35c27881090ba6)) (q (w 0xd4a13ec0550ee6 0x12a4076428f867e 0xad63d387cc8533 0x22a15bc0051031) (w 0x39c15981b50156 0x240f081df005e 0x8cc01240ab8192 0x117415585ae804b))))) (q (q (q (q (w 0x6ae0d5871a8467 0x2620f1c1a503c5 0x11bc1cf42a38546 0xae41aa832309ba) (w 0x1b5a155c431085e 0x95412342b384e6 0x148c41785908577 0xafe0f281d0857b)) (q (w 0x1a4a160c3110ded 0xd7a161c3ab0742 0xb2e182830f0662 0xb3613186230dc5) (w 0x171216ac10d0069 0xbdc13042d78cea 0xb76195843284c3 0x5ca170c2f70dd1))) (q (q (w 0xb52174c4510c1a 0x7e43b64185830a 0xa5c194844c85ab 0x3d4102429783f2) (w 0x1fc4072820885d7 0xbc60f580e58fce 0xb3a138c23d04e1 0x3ec12e42f7807e)) (q (w 0x9ec192425d8ab6 0x20414d427b8a3e 0xb32040c1df07f2 0x794373429b809a) (w 0xcbc11b42cd8412 0x19ea11bc331061e 0x12c40ef42818502 0xc140f8866705ca)))) (q (q (q (w 0xb8c06882e483bf 0x4343f387fe81a3 0xbf63f684f485cb 0x1ba172c2e50385) (w 0xbfe0df810d03d6 0x8e01181f10449 0x6f414284510786 0xa1617282ff033e)) (q (w 0xcc17fc60d02d9 0x5c17f430f83c2 0x67c0de830f0ebe 0x776172828503ba) (w 0x4bc0f5863b020d 0x304011412f83ba 0x4bc0b48163006a 0x5a41a6402383ba))) (q (q (w 0x6fa01ac2e50272 0x77401a817303e6 0x44c17e800a806b 0x77409c8023006a) (w 0x59440881be8047 0x8e0ee802302d6 0xd60a884450d2d 0x4be08083ad0c71)) (q (w 0x3ba09cc5fd0361 0xdc2077c1b1016e 0x1cac0a141658462 0x17ba0a1c1e1049e) (w 0x1d420b4c47f0242 0x1ce419241dd872e 0x540b8806c83e7 0x5c641d8098802b)))))) (q (q (q (q (q (w 0x144a127c0170d49 0x124047824f053e 0x69c08581210f26 0x782085c433034a) (w 0x51c3fc80590066 0x41c39587e703da 0x1f1c00b819f0216 0xce200bc017034a)) (q (w 0x1cec1b8820f0462 0xbda02cc19f034e 0xfc04c410b8f82 0x93e0d2800a841f) (w 0x640de819f05d1 0x198c2894285849e 0x117c2be42e9800e 0x3f217fc57705fb))) (q (q (w 0x21743c9824b049a 0xb72126c1f9010a 0xa5c08387930242 0xcf43854297833e) (w 0x844083824706ca 0x1b54069880710ba 0x25c0d281ad01ea 0xa5c39d831b08a2)) (q (w 0x91e0cf81a7049e 0xb7606d84570b05 0x16b42a982950b11 0x156c02a851f05ba) (w 0xc6c0d680f501f6 0xa5c39d8355048e 0x93c04b819f034e 0xa7c3ba4247850a)))) (q (q (q (w 0x117c0d6857c852b 0x25c04785770eea 0x91c14bc55b034e 0x163a123c24f050a) (w 0x1aec14e42858c62 0x20440b6429d8fd2 0xbf400342dd8c1a 0xc3e2ad82fd8aee)) (q (w 0x93c00c82dd052d 0x8da14bc19f037a 0xe04440844d0242 0x50e229866f0286) (w 0x95c0a7837f0765 0x144a11bc44d05c6 0x32c2c1425784ba 0x6b4047879304ae))) (q (q (w 0x67c00c82dd012e 0x69c0de824f052e 0x16b4375852e8197 0x15f422b844e84af) (w 0x8e407485d304ae 0xd8c058867b05c6 0x26c083805910ba 0x6b4047873b053a)) (q (w 0x93c0d2819f012e 0x91c06587f9034e 0x19a411b40e9852e 0x114c0748685060a) (w 0xa5c0d68247034a 0x2441278097034e 0x217408340978196 0x25c06981430136))))) (w 0xb74065809101ea 0x6f40cf81a5034e 0x93c00e80130032 0x9c297048e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(3,8590729263),(7,32340979549720044529565713),(8,70372703985693),(9,1121499123566174346),(10,317181384845330884921201120547695771091078),(11,1121499123566174351),(12,1171591),(15,46525596582924153230980564185069527050),(17,136355549503663),(18,977373488317800582),(19,102815948316811),(20,132503299317935),(24,16980517037),(26,130307833176253),(28,133603280773259),(29,500937519657846373401418218439640974368816),(30,15906463915),(31,123160269013145),(32,16644817024),(40,132503701979304),(41,1288161449924313200),(44,76171514195260712320131240),(45,16712081633),(46,139104395624616),(47,4612172460518827057181),(49,1932094271880814609),(50,123155839189008),(55,102816418250920),(56,1103513862249234576),(59,139104463233197),(64,73450582465322117580153010),(65,134704335896755),(66,16980582641),(67,132506252378321),(68,86447494243329625943932975),(70,133053390643369),(72,136901882765489),(73,42041866003515192960183720697058984080),(74,12147957907),(77,1135044011536818345),(78,981870489264152590),(79,1139547061408850093),(80,102815948423322),(81,127001176711185),(83,103366643605651),(85,8117544776917985763467),(86,1008926170479853643),(87,76171514204273412018749620),(89,4612194984013112664081),(90,6936818041062578905222),(94,27808651491857247890653213),(95,1139513521337483403),(96,15503589551),(98,707150362641645626),(99,119857236893723),(104,67103500542408130997485714),(106,128646820257835),(107,316946806048744545341571121166),(109,576522881690099729),(110,1292591920887226382),(111,8929260061856380600488),(112,1121528814004224177),(114,12617998511),(119,4611951758295139794958),(127,11745468573),(133,5050872178158835249561949277667462),(141,7505115550093248009750285254524978),(145,9335169527061702738093),(148,74958714054926967767834716),(151,76473708761184222754242733),(154,1139547060938694829),(155,16175054894),(156,1292601816491900957),(157,8781708649257690849419),(158,132502896591017),(160,4169432588351825117201),(165,126455784022190),(166,846779546229678255),(171,9335174031759700885656),(172,576487143736950822),(178,1080992019110371496),(180,1139543212648169641),(184,9187577550721627865222),(186,71939720181062681064751242),(188,9150666051479267565736),(193,9335169526511208620205),(194,14966710441),(195,73148498539320759098196102),(206,1139544861915750605),(213,599234314308446429700265689244),(216,1414199006430904349),(226,4746638500612454566952378854408239),(227,1085490670397636704),(228,8781460923237216141451),(230,21436337017990776510984055863848067086),(235,71939720181063231424790694),(237,1121528814339719337),(238,8744265651028440252433),(239,76473708689117831885185178),(241,102815746941075),(244,129207515480161),(247,15680241395252085268494),(249,38689795678270884193894448),(250,1139513522210095258),(251,508963939007823920),(255,8966171584196203208917),(261,4206235996809310306322),(263,8265145743406428995718),(269,9335174020762168631448),(270,1139547610426065065),(271,1288113612510421009),(272,76473450493254742402875596),(274,138555110064257),(275,14564253847),(276,9187564042675887235246),(278,16711819465),(281,133049564938337),(282,76473265989759366744883368),(287,138548129792015),(288,1080967276810059920),(289,614061785242683180695452770346),(290,9297996781648163995793),(292,138555109933278),(293,8855504605810728960144),(294,5132066191570182501059809688879248),(296,139100771680406),(297,1008921229120831632),(300,132506990731433),(301,74962293205222907937661128),(304,8965694149300729634845),(307,40686628061198),(309,19193315345),(311,9298140900133431558158),(312,4722848421362262564881),(314,481935743770640398),(315,15033434159),(316,72544183234974736890994813),(317,12987156416614193963100),(318,38689795660247136882515985),(319,132505379938449),(320,1085491220087267537),(321,11585037196439035723823),(322,8634112177563386011744),(323,10552546536331604877359),(324,136903694655654),(325,74962034901235487602073643),(327,8929296117045101379750),(328,1139543212446843053),(329,133053592060070),(330,1135039062525468694),(332,216198623455789070),(333,43985431379985),(335,138554573062273),(336,102816082657430),(337,8781438402489226551442),(338,8228090126223656927371),(339,1139544860841803964),(341,616567888762045364232075878492),(343,1121530462668038296),(345,62127104802833),(346,1121528813870031014),(347,10201784459),(349,121510666264714),(350,579423643544551076710890995759),(351,1414234190802927642),(352,9335169527061703041229),(353,76473450488743995547279570),(355,136903761952921),(357,9335142504913780351197),(358,792665972829011982),(362,1139531665762640045),(363,675610316876767258),(365,12617924655),(366,6899893029918335090830),(368,8458366497383761163933457907425306),(370,12550791318),(372,1008885489958510614),(373,9298172426982104924332),(376,12550840495),(379,8265145767050023076014),(380,139102986346675),(382,16107962415),(383,16107962497),(391,16107962542),(393,139103053611165),(395,76473561110659443088392348),(400,1085498367919333552),(421,8929296117045168758982),(424,1089998668676251814),(429,10552672637127211581454),(430,9298280542513911357620),(432,1080983767806246939),(439,136349643186265),(443,138548934877277),(445,13355929156955920621615),(453,76473745663672971955609752),(455,71335294344913888814252206),(463,13577366650333239771233),(472,9335119982515583410355),(486,9335174031211019157671),(491,8191340772507713200275),(499,1121527714358689959),(534,1139543212648267957),(551,3539072),(563,32038452888361113923944458),(565,15906332845),(566,224853617901608),(567,3481969),(568,3514655),(569,3547451),(570,3383424),(571,3481873),(574,3449113),(580,8590147601),(583,3187015),(589,3383599),(592,2482304),(594,126456455119022),(597,1135044011537268886),(603,70371965788198),(607,1837524727892598790),(608,128655411290286),(609,3383631),(610,136905372426419),(612,3514703),(617,136905574064332),(621,4464634540575601393744),(626,3449191),(627,3416427),(633,3449203),(634,103366643761299),(635,576522881958805552),(640,133605831123122),(644,70375254491216),(645,1080992019110371495),(646,3408000),(647,3440768),(648,3473536),(649,8590114830),(650,16175128798),(656,9298212957725321977899),(661,9298248963432396005392),(689,9150639005139001606187),(730,8264925050529462878257),(735,1094503917638443206),(740,623997044361407791257663946920),(741,70375254458448),(745,3547423),(746,16308986006),(747,11745304711),(748,579413066993516285054074077322),(749,133603280773290),(751,3506304),(752,2351232),(753,211692274780913678),(754,1458199),(757,11142315338119512449038),(761,10134487087),(762,3481935),(764,1139544862251368629),(765,3416379),(767,3481903),(771,139103053766856),(772,3416445),(773,1121529912374952103),(774,12081045679),(775,213310893555784),(776,139104933011672),(777,12550815917),(781,16174776495),(782,508960090112999438),(783,3416411),(784,9298280537558256320614),(786,138555109933185),(787,136355549806721),(788,133605831155925),(789,12685058214),(790,127006278033583),(791,127558852591791),(793,12483526683),(794,216198623187353614),(797,130853629141134),(798,12550840490),(800,1085498366644265136),(801,1071985917487980717),(804,9298244509318174679241),(806,32340979549720044529565710),(809,1071985919098314891),(813,157242646298638),(818,1071960626908471438),(819,139104597278907),(820,134706416476306),(822,11141120047),(823,139100771664026),(824,9335151511563211866284),(830,136904298930380),(832,1058442130840731787),(833,1094503914617913483),(835,8191340776356541169818),(836,133605831098555),(838,1558304301117038621),(840,1292566082363932698),(841,8634076146574324023500),(844,1085498367919587497),(846,157234122432534),(847,8590147606),(849,1035925232752582790),(850,123705192759430),(853,1458311),(857,16174776489),(859,126455783997608),(860,16175161566),(862,16309305491),(863,15772475614),(864,136904701575337),(865,133602676670632),(867,1139547611231781084),(868,11585037213481465954351),(869,76171514204273412018700455),(870,15385688009759605489756),(872,136905506881717),(874,136905574064351),(875,43985162944529),(880,1728659),(881,19193348113),(882,139104060407995),(885,62127373238289),(888,417815),(889,132506923573467),(890,139104932790485),(891,9335169527061703000269),(893,139104530219189),(898,1058449279075721355),(900,73148203431966120884125842),(903,73148646162831639393763532),(905,136905372786904),(907,139104932921525),(908,1139539913106481325),(909,1090000867967975594),(911,28455182449),(912,139104932790453),(913,133605831172243),(914,139104597016685),(917,12550799533),(918,1094501165839007912),(919,9335174031211019157681),(921,9187564044322335940742),(925,1135044011537268916),(926,111230362982076263191945324),(927,26391433494550),(928,16308985879),(932,73148498426724169733521542),(934,1135041812513890484),(935,9298280542513910939817),(937,136904768463029),(939,15680781871742624333872),(940,157236269916174),(942,15503581334),(944,911196411325982073426991775761),(945,16174768301),(946,1360113478899384337),(948,623994324130717185555184304282),(949,139104933011688),(951,114852675792886373922201660),(952,76171182144862937689718954),(953,13577380161131920097297),(955,1080966175620202523),(956,1504264404458881038),(957,13208386729564038815782),(958,9335169527061367193780),(959,15503966383),(960,16980025520),(963,1139547611231781052),(965,9335174029561080225960),(966,1121530463741853863),(969,16980074672),(970,1121528813870096557),(971,8892344075504718643412),(973,1139544862318485692),(976,16175055023),(978,136354475475033),(980,122058408583335),(981,16979976365),(982,133053390684326),(983,15772401839),(984,4807475826508591366795195292188810),(986,127558382452825),(992,9187491977930661314694),(994,1121530463741403286),(996,1008885488952279121),(998,136905574195431),(999,12148064403),(1000,136904768397462),(1003,103916399591592),(1004,12685107368),(1007,8855450562615200546984),(1009,1094501165839032494),(1010,102816351092904),(1011,12550791341),(1013,9298249016208954138736),(1016,12617900201),(1018,15680295474736128458800),(1020,102816351133841),(1021,12550750355),(1022,16308985991),(1024,102815881289863),(1026,139103858811049),(1027,1135041810500378803),(1031,15503605935),(1033,127006143774870),(1039,70374851567633),(1041,139100905963688),(1042,1103505066156212320),(1044,1076485117055426698),(1047,3948013091778749390865),(1050,19194372122),(1054,10134487054),(1059,76171514204273412018692263),(1062,91282828442804668072321038),(1066,73148129640482377456369810),(1068,131951059804241),(1075,1049461873043996824),(1077,19193520150),(1081,119857237680263),(1086,1121524414548639913),(1087,136905507012789),(1088,98967926169768),(1092,157234122432526),(1093,1053910490579599466),(1096,29058351118),(1100,16644055137),(1103,1080963428250927248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314553,get4 s1314553 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314553 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x26204bc31105a9 0xb742ad40cb858e 0x5e0de819f002e 0x114c073803f0115) (w 0x1b041b683c50626 0xc54055408b8866 0x19c4207808b0196 0x2fc0f08101005e)) (q (w 0xbe00287050192 0xd441e2813f0e35 0x95412f83170856 0xf12045c2110616) (w 0x113421583a706a2 0x42c229808b0896 0x32c113820d0422 0xec4219408b800a))) (q (q (w 0x2ac23583b28157 0x5540cf802f0116 0x6f400984c5002e 0x41a055c1a7034a) (w 0x2ac38c83a710fa 0x10c42078433089a 0x5540cf802f0116 0x6f400984c5002e)) (q (w 0x6aa055c1a7034a 0x201421940c9827e 0x168c13a85888197 0x164413a858481a7) (w 0x34e02a80d303ee 0x34a074c45f000d 0x32c083815302ee 0x78405880cf005a)))) (q (q (q (w 0x324176843306aa 0x6f40458431087e 0x5c0aa802f0156 0x4c0d2819f098a) (w 0x201405f402d834e 0x22c219802d03b2 0x67c0d281a7005e 0x5c0aa8013037a)) (q (w 0x23c14a402d898a 0xb400bc4c5002e 0x69400980050d4a 0x140d286a4805b) (w 0x7c400b40138026 0x1bd2009c013005a 0x194c3b44017858a 0x462016c451027e))) (q (q (w 0x1400981c306ba 0xbe0d3819f0e9e 0x4c01787630541 0xa9408a86ca805f) (w 0x4c0cf81a70542 0x2ae00981c28117 0x2fe0558813108d 0x113a065c013034e)) (q (w 0x128c238808904f2 0x156c02a815d1122 0x5dc3fc80b1019e 0xd14016872b0142) (w 0x69c08481190e76 0x4cc0808005033e 0xbc04580cb004e 0x2fa013c0130386))))) (q (q (q (q (w 0x67c0d381070e9e 0x45c005402d8026 0x1d8c2e480270386 0x4040d281a70026) (w 0x9dc2ad40278fce 0x9c31287e7005f 0x1fe4126877c804f 0x67c0d3872b029e)) (q (w 0x1f9c01f81ed0202 0xba42ad4027804e 0x1fe404780130c4e 0x1fc4359820904a2) (w 0x9c0cf81f1020e 0x70c025883c8113 0x41c3fc811d0a46 0x1894013819f000e))) (q (q (w 0x156a045c2090112 0x41a045c08b01ca 0x189413b40a18d66 0x1f6205fc55b0112) (w 0x2fe0ea80bf027a 0x22c05f8023005d 0x22401680890c4a 0x4340834023804e)) (q (w 0x1542f1402785e2 0x156c10787fb024e 0x4243558613004e 0x8c0e0808f037e) (w 0x135c13d857c8047 0x186c0c4808988ea 0x1134176845d0f02 0x22c3d581068117)))) (q (q (q (w 0x614083408b8fe2 0x32e10081fd017f 0x21640f9408b8116 0x6240bb839708ba) (w 0x22c065861b0f02 0x15f40df82f905da 0x1ec2069c0cb0c36 0x1e403a81bb087e)) (q (w 0x68404a81c101fa 0x216427b40758016 0x1e040c4817708ba 0xe5c3f881070c36) (w 0xc7203cc08b0196 0x112c206833d0276 0x29407e409588a2 0x25421f81bb01c6))) (q (q (w 0xbb404440958382 0x9aa044c09505f2 0x256227808f0ba6 0x2242fc81b70382) (w 0x45403a80790a52 0x186c0c480d30226 0x1fc422e81070f02 0x1d63d5808b0196)) (q (w 0x62431381290b55 0x1fc408387810c36 0x20d203cc7ab00ea 0xbb417c81c10bc2) (w 0x41c30d862700f2 0x1e63d580cb0fe2 0x1d401185710186 0xdbc0ee844c8113)))))) (q (q (q (q (q (w 0x1e2045c0f1061a 0x162c0458557016e 0x6242d5852d0112 0x41c3c0861b02ee) (w 0x15c43d580cb0fe2 0x169a03ac02300ea 0x98c32181d106f2 0x1ac12980b70686)) (q (w 0x15642d0835504d2 0xc841ee83df0ae6 0x4542f0829f08b2 0x19940b780490212) (w 0x3fc0f2814902a2 0x13942fa82090f56 0x120c24284870bf6 0x1ae0c0802308a2))) (q (q (w 0x114433280490cb5 0x604011820901fe 0x144a035c57700d6 0xcfc0bc4079809a) (w 0x203c14486810346 0xec08d4089822a 0x1444287846f09e6 0x5dc0c481610ee2)) (q (w 0xcf403a85810c4e 0x6cc0d187c50412 0x1d740cc8029036e 0x1ac22881c30382) (w 0x21641e740298aee 0x9ac294403b86ae 0x177c23784710076 0x1e4292403b8a22)))) (q (q (q (w 0x15dc2c086270076 0xee0c4818b02ee 0x1c7a03cc0a910cd 0x160c2be87b50eae) (w 0xddc284408b853e 0x172c04580f110b2 0x6240bb857710b2 0x55a045c18b053e)) (q (w 0x22c39084110152 0xa404782070076 0x22e319869e8077 0x22c052c4590b05) (w 0xa404785770046 0xec10481fb0f02 0x84412f88548077 0xcfc18e8391076e))) (q (q (w 0x1d40bc8163006e 0x2c14480890066 0x15dc03585d70152 0x62c3e780290206) (w 0x68c08a84510182 0x1faa019c03b101e 0x216426d852b0282 0xd542bb85810f4a)) (q (w 0x74c3b0851c806f 0x138c26e847308de 0x39c42c80b1064e 0xae41678211008e) (w 0xdc21882af06c6 0xd541c18449053e 0x5d4093862f06a6 0xadc1518019003a))))) (q (q (q (q (w 0x15dc03580230132 0x62c0bb87cf0c5a 0x68c0da81b70332 0xa401980fd101e) (w 0x45422880c10312 0x1ac05f401d8076 0xbdc219401d803a 0xedc08f820d0422)) (q (w 0x26403d81db037e 0xa600e803f08a2 0xb3c1068641076d 0x10cc217873b0812) (w 0x114401481c3023e 0xa6083801d007e 0x16442b4800f0a45 0xa7c1c78007001f))) (q (q (w 0x10bc34c873b07da 0x70c0cc8109023e 0x742ad84510382 0x148a019c1e50046) (w 0xde14f8007012a 0x1144014803303b6 0x81408380f30ab6 0xa6104801d0046)) (q (w 0x76c019c0370385 0x8140798029021e 0x8c2ad84510412 0xca014c107003a) (w 0xa408e81910326 0xa6083801d0ab6 0xce08e872f0f59 0xa4042801d061d)))) (q (q (q (w 0x116401885828053 0x742ad8577000e 0x18c25140318052 0xc34084815d0b12) (w 0x14a407e87ad0096 0x53c0c68787089a 0x15bc100820902ee 0x3a401f8031053e)) (q (w 0x742ad8577000e 0xb5a014c0290046 0x22640034031811e 0xa400e855b0aee) (w 0x162c2b18242806f 0x156c003845d0ae2 0x15a415e85848077 0x2140bb81950076))) (q (q (w 0xd6a01dc55b0f02 0x222c2b9805501ba 0x156c003845d08b2 0xf1c2bb801d0046) (w 0xdc00e80230076 0x424047873e8077 0x5dc0db81bf0382 0x156c0fe87810f36)) (q (w 0x1a023c01d006e 0x11c2ad804b814a 0xee2bb801d0076 0x156c0db81b905b5) (w 0xba031c037003a 0x11642bb402f803a 0x15a2035c02f0b06 0x1d62b1828b08ba))))))) (q (q (q (q (q (q (w 0x1d417c85e50531 0x5dc0ca80fd061a 0x1ac3c08085008e 0xec011855b00aa) (w 0xbc00e803f006e 0xa7c0fe821a8077 0xdc00e803f0c4e 0x102c3e640478076)) (q (w 0x2260dc87a880d7 0x22e083810d03ad 0x2562c1876f0af5 0x18d2052c12b02b1) (w 0x1a7205fc5930b6a 0x42405240c38272 0x8040c68208814b 0x47417582088197))) (q (q (w 0x30a069c1010206 0x6fc0e18199011e 0x21fc28581be81bb 0x41a071c1a30da2) (w 0x1522072c6b70f2a 0x57425184711112 0x147c417857a81cf 0xc6018869e81d3)) (q (w 0x42e01d83290859 0x46e0fd80f30481 0x8c26086bf0295 0x162093c781033e) (w 0x82425287e30136 0x4c01381be8137 0x6fa009c7e705ca 0xd1c25540ab8156)))) (q (q (q (w 0x2042264129908e 0x69c28081f9075a 0x78c0a480a68103 0x4cc41486888267) (w 0x175400481e300fa 0x1a4c156870e80fb 0xc2c37b41338dee 0x4ee18d81de8273)) (q (w 0x96a09ec7130451 0x1c14064413f841a 0x24e18d80928193 0x21ca0a0c3b90441) (w 0xc6c3cb4143860a 0xc34099844a8293 0x18cc16641518406 0x22c2ad812b00aa))) (q (q (w 0x1dc19a820707a2 0x112c223857703fa 0x1a4c099870f0552 0x4e609c856502a2) (w 0x15ec09c83050aed 0x199c20e804108ba 0x4ce20e83050266 0x11c020845d0aed)) (q (w 0x112c00388248273 0xdc00e81fd0ab6 0x92209cc1390082 0x4e609c8625005e) (w 0x2020a8c03b0f41 0x7c409181350676 0x189c01780408103 0xdec1cb8234805f))))) (q (q (q (q (w 0x165424e833709ce 0x1d42c886fb02b6 0x163c0e586b90676 0x5dc0fe81030a2a) (w 0x1e040ca8523009e 0x11740a8855b0492 0xbc01d80410b02 0xe3416f81408247)) (q (w 0xee41d0813f067a 0x67c26081f50e5a 0x4e408181230ad2 0x11740a885150492) (w 0xbc2c0803b0082 0x7c404080a08247 0xbc01d85150492 0x48c02e40a18246))) (q (q (w 0x176017803b0492 0x2b62c280ad0179 0x14e411d801f0685 0x87c13183370176) (w 0x1324047859503a2 0x17ec23e84e508e2 0x127c25181c107ea 0x3c0af8199093a)) (q (w 0x4942918109009e 0xf8c134822f04fe 0x2b4184860706d6 0x80c01a84430a9a) (w 0x174359819303ca 0x15a419d80750b22 0x5442ad80a10d72 0x92428a845d0b1e)))) (q (q (q (w 0xbb4017803b0082 0x1a42007c5810272 0x7e02a8889016e 0x104017c4550b05) (w 0x17600783050636 0xd40c9836b07c5 0x1acc02840358fb2 0x84c14084c1006a)) (q (w 0xc1411283030602 0xd6007831b0082 0x15c42b181e7003d 0x1742d98557006a) (w 0x3c18283070ab6 0x10418282250f42 0x89435c800f0636 0x3c18d8041060a))) (q (q (w 0xbe0178580803f 0xd6007831b0082 0xb0c334840d020d 0xc6c28a80810d66) (w 0x7c372866703e2 0xd4007813b019a 0x103401e870880a3 0x1b9433384130c7a)) (q (w 0x2c3fe8092807b 0x33c0668051007a 0xc6c01a81f10276 0x14a201ec01f001e) (w 0x15f2028c52d08b6 0x1042c0805d88b6 0x3a020c00f0636 0x4cc2c040758de6)))))) (q (q (q (q (q (w 0xc6c01a804100ea 0x4ac15f4081801e 0x18cc08385650d66 0x196c24185fb0af6) (w 0xb44118829100aa 0x1e840a480870ab6 0xcec04086fb03fe 0xf4020851500ea)) (q (w 0xd407c80f501f6 0x7e00f800f0636 0xef40c187810115 0x3d42a440358316) (w 0x10624480b9007b 0x147a03ac7590079 0x3ec00f85750082 0xbe0178041801e))) (q (q (w 0x156a040c01f0ae9 0x1a242b280350d92 0x1cc10c83410676 0x183c105848f0002) (w 0xbd4179826d051a 0x1a3414d826705b2 0x147c2bf857b047a 0x120c30f85fb0172)) (q (w 0x3ec017808100ea 0x3c07a8549001e 0x208a000c45b0afa 0xcb4085844d02d2) (w 0x15f41d086b90652 0x116c017800f0002 0x10b412c81068003 0xb040a082cb067a)))) (q (q (q (w 0x3c04f805d0742 0x41f2802f003e 0x31c06a81d0806b 0x196c24185fb0aca) (w 0x79400780f5003e 0x1acc0f8808d0ab6 0xd400083e5005e 0x1594074857480bb)) (q (w 0x186c0bb855b0982 0x17408381fd0f02 0x3c07d801f00ee 0xd400083e5005e) (w 0x62c0845b0afa 0x3c00085e100e9 0x4ba000c01f0aea 0x1e040838173022a))) (q (q (w 0x1441de818b0c76 0x154026851b0082 0x3ec01780010092 0x2d40cb4001801e) (w 0x7c41288801023a 0x3e00080ab0f26 0x7e08180330001 0x2017c10d0ab5)) (q (w 0x7e00f8033843a 0x10cc1b188730d45 0x19f4109866f060a 0x5c0a78147089a) (w 0x8043d58793012e 0x40558583001e 0x115c03080fd001f 0x3e07d800e802f))))) (q (q (q (q (w 0x6440c48127020d 0xa7c29187930196 0x115c22f8017001e 0x3c07c8576801f) (w 0x117c2bb400f88be 0x156c3c3884c802f 0x408287ab029e 0xd0425f403582ee)) (q (w 0x41c0d7878b08da 0x840218035003e 0x1a4033800d0446 0xacc24384770bfe) (w 0x147c319888904e6 0x5dc10385650a6a 0x407c80d9001e 0xf12006c01701f6))) (q (q (w 0x114c0ce814502da 0x1b5426980050032 0x1eb403d840702e2 0x41c01981bf0386) (w 0x410482010f02 0x15940bd80e68043 0x424086855b0a3e 0x1e0410081070042)) (q (w 0x364007800d0412 0x115c2c1801701f6 0x1eac02a855a801b 0x8402a802e801f) (w 0x3ec11f4017803e 0xcbc17c402f8b32 0x156c390878b101e 0x400b8055020e)))) (q (q (q (w 0xcec1c5808c802f 0x6243c080c1020e 0x157c29187af01ee 0x11c0008055009a) (w 0x117c017800f002e 0x1f04093401788ae 0x41c053814d0e42 0x47412887e51002)) (q (w 0xbc3c981f1001e 0x115c00680170156 0x70a006c00108be 0x18443b5862900f2) (w 0xcc046810d0676 0x43d587af020e 0xdf415786c6801f 0x101c22983c50716))) (q (q (w 0x5e01980010f5a 0x114a006c00d0af9 0x7042ea831b0252 0x3ac055808f06c2) (w 0x134000805301da 0xf2017c0fb0a52 0x92c3c3400d801a 0x1eac06587ad0412)) (q (w 0x2ac08281010402 0x2a400b40358002 0x70c3d681070c22 0x5e00080ab006a) (w 0x68c11383c3051d 0x6fc08187210f16 0xbfa01ec0010386 0x344137400d801a)))))))) (q (q (q (q (q (q (q (w 0x48421780830083 0x70c104819900f6 0x4040698205037e 0xcbc00080f50206) (w 0x6a402040438656 0x66404181b7015e 0x10c1b886b7085e 0xb2407a815500aa)) (q (w 0x106195832f0002 0x10e2a480c30b05 0x120c30487af0129 0x15242c181e70d3a) (w 0x6640df878d07f6 0x34020855b0086 0x106195800101ea 0x34428f804d04dd))) (q (q (w 0x211c3c681a907de 0x23c0e081c30332 0x4197832b0082 0xa020c0f501f6) (w 0x4b423384990336 0x7940e881cf0056 0x5fc0be83990412 0x11bc3b983c902ee)) (q (w 0x120c24382170bf6 0x9cc37186eb0dae 0x3d4319400381b6 0xac00185828057) (w 0x147c000843306aa 0x3407d80410af2 0x79c01840038aca 0x15bc2d687770057)))) (q (q (q (w 0x3400180318aa6 0x34018400381ea 0x7bc2ad403181ea 0x22240848115090e) (w 0x3d42a4804d01ba 0x20f43ae40418b06 0xc402080028087 0x121c3fa856c8083)) (q (w 0x10cc195865b0d7e 0x342ad827d06aa 0x28c2b9827301ea 0x13400180010062) (w 0x34020804d0086 0x2dc01540038006 0xc28c851d0a5e 0xe07a80fb001a))) (q (q (w 0x1ba015c0fb0a3d 0x10cc1588071100e 0x2ac08a8111085e 0x1dcc01740318002) (w 0x128c24d847109d2 0x42407a800d02ba 0x15401883550056 0xc05581150ab6)) (q (w 0x822015c0fb0002 0xaa017c72b0fae 0x2ac088802f02ee 0x26a015c0010006) (w 0xac00180010026 0x10603e84528063 0x10cc0e0832b0f82 0x200401686cb023e))))) (q (q (q (q (w 0x81c0f681eb005e 0xc055802b0062 0x3441e40038002 0x41c086855b00aa) (w 0x843c082090402 0x272015c0030f26 0x1d240c3807f0d0e 0x1542b2802b0382)) (q (w 0x43c2ad82c90656 0xf3408f810d0866 0x1e4c1008021020e 0x3d400682090f02) (w 0x37a010c0010006 0x7c3c581070f56 0x1132015c0010e5e 0x53c33786a30286))) (q (q (w 0x104408388810f56 0x2ac0f8878d023a 0xc07a80210056 0xf9c22940218002) (w 0x92c2268329065e 0x7c408e811501f6 0x8400180010156 0x5dc00684b68063)) (q (w 0x1f7a021c1090ab6 0xc400f8043006a 0x1b5435f40358006 0x4540838411007a) (w 0xc400f80350f56 0xc601080030002 0x1e4c1008033020d 0x8401882090f02)))) (q (q (q (w 0x16d43b240038006 0x442b440218a46 0x342ad80070a9a 0x1e4c10480030406) (w 0x1e043c98029001e 0x41a007c0030002 0x45400e87af007a 0xac00f80030f56)) (q (w 0x1c9439e4011801e 0xa9c143848708de 0x104438b81fd06c6 0x164c007802b0002) (w 0x442ad80070ad2 0x164200fc003001a 0xa435f8017014a 0x156c0038569003e))) (q (q (w 0x34000802b0022 0x4600781770006 0x157200bc00305f9 0x157c28d856104e2) (w 0x32c00680cf002e 0x53c37286bf05da 0x49c440866f020e 0xc011845302ce)) (q (w 0x400780ab023a 0x13d408b800b0022 0x114c0b381271102 0x2ac08e80030046) (w 0x440f8800f0002 0x32416f82ba802f 0x1b9400b83c50e36 0x41c33785db029e)))))) (q (q (q (q (q (w 0x114c0b381271102 0x2ac0f88023023a 0xc000800f0022 0x15340798020801f) (w 0x15a438f82610bfe 0x41408086cb0e5a 0x156c00385990b26 0x4240068003001e)) (q (w 0x1b0c42340118002 0x5e00780010d6e 0x814079881f0a45 0x82400580410ad2) (w 0x47408786cb0052 0x400880170206 0xc007855b000e 0xe1c1eb4011801a))) (q (q (w 0x1c8c22981c10676 0x1b2c00581a90dc2 0x3c0318103021e 0x5e00180010f1a) (w 0x8407981b10a99 0x1c7c28685ff0bf6 0x66402c801f8ad2 0x442c280170d6e)) (q (w 0x16642c980010212 0xc007855b000e 0x342ad866d001a 0x164405980648023) (w 0x153408d80290d7e 0x15a4047805501de 0x6fc05581c30332 0x1c2cc85930002)))) (q (q (q (w 0x3c001800d0ab6 0x69400f40178022 0x1c2cc85930332 0x3c001800d0ab6) (w 0x17cc0e0401f8212 0x5c08b800b003e 0x46006855b0022 0x44001801d0f5d)) (q (w 0xa240b2842e802f 0x3c057808d036e 0x44001801d0efe 0x7e00080ab037e) (w 0x5c30685d90411 0x7c07180ab0032 0x44001801d0efe 0x70c03d800b0002))) (q (q (w 0xe6402f4017837e 0x44c35e800a8033 0x743bf833b002e 0x1e32005c0110006) (w 0x1dfc00586cb0112 0x5c0088003003a 0x743d78001001e 0x15da005c0030022)) (q (w 0x182c36540118006 0x10c40e081c3036e 0x3c407f82b90132 0x160c00c85490b96) (w 0x2c00480050002 0x44003855b10b2 0x1ebc2bd800f001a 0x3400880070ab6))))) (q (q (q (q (w 0x7a42b640178afa 0x342b382ef04e2 0xe7a00cc00f0ae6 0x130c21984e906aa) (w 0x430e87790572 0xb9c0628546803f 0xae16982ed05f6 0xc9415586cd09b1)) (q (w 0xe6400f82390056 0x13400c87af0ada 0x5c2b785730a3a 0x4400388590ab6) (w 0x14007800d0002 0xadc3a440118016 0xdc00e803f01c6 0x1400180010022))) (q (q (w 0x2fa004c00b0012 0x1c02a86cb0e82 0xc006855b00e2 0x2ac3c68109001e) (w 0x9a008c0010012 0x2405580110fce 0xb842c240098002 0x21ac05880cf0906)) (q (w 0x17541e2808f0d06 0x1534365802d08a6 0x40c08081e50b32 0x156c08c809b000e) (w 0x2c002800f001a 0x3cc00180230156 0xba008c0090002 0x2ac008810d0312)))) (q (q (q (w 0xb3a008c0090002 0x10cc012806d0456 0x10240b58045002a 0x6e405781c9020e) (w 0x3c001878d021a 0x2c02b8011000a 0x40c480f70412 0x4c410240158012)) (q (w 0x3cc00a862b02da 0x3c0c480570412 0x5600880090016 0x23c07980c30a99) (w 0x15a40df81c30332 0x40c0808244802f 0x166400b81190d46 0x4400a855b000e))) (q (q (w 0x3c001800d0012 0x5a002c00b000a 0x1afa004c0010156 0x227c0e280118052) (w 0x4055800502ee 0x1c2cc80090b26 0xc006800f0ab6 0x8243158010802b)) (q (w 0x2400a85b5038a 0x156c00385930b32 0x140078003001a 0x1dfa008c0010156) (w 0x140018011003a 0x1c42df874c8023 0x9942178433042a 0x128c06b84c906aa))))))) (q (q (q (q (q (w 0x1f240e28021009e 0x42400085b50a46 0x156c00385990b26 0x3c0028011022a) (w 0x70200ac003001a 0x17ec0d88199056e 0x3dc02a88890906 0x3cc2a685690b32)) (q (w 0x156c003800b002a 0x3c0028011022a 0x702006c00d0006 0x1cfc04784530252) (w 0x4542ad80230212 0xe40bb8003001e 0x44088802f0122 0x340058001000a))) (q (q (w 0xed40a583e28007 0x214106822d0c92 0x2002c0010006 0xac4167400b8026) (w 0x1ccc054842f000a 0xb40e0800b027a 0x2ac3b188010d72 0xc01d8001010a)) (q (w 0x3635c80028017 0x148432686f10bc5 0x15cc02a800d0b4e 0x2c001803b010a) (w 0x3e000820903ca 0x3940808005059d 0x10cc3a982b10152 0x70400d8733085e)))) (q (q (q (w 0x1600082090006 0x462b480550c99 0x1642009c459000d 0x55400281990022) (w 0x3c009820903ca 0xec006800b0212 0xec35c40058006 0x89c1a5400d8006)) (q (w 0x3841dd871300d6 0x41c00081c10296 0x3e001818f0326 0xd542c782850685) (w 0x6dc3e885950f9a 0x3400781bd0d86 0x13c0ae849f09ca 0x5dc08481550a46))) (q (q (w 0x63c0c98107032a 0x3600080050006 0x8cc1aa877b0c41 0x3c0de86c30fa2) (w 0x13940aa83c70b4e 0x4c02a815d093e 0x2140c78193020e 0x4240bb80010006)) (q (w 0x1400686b9000e 0x12a002c0030076 0x1e0008003010a 0xc0c781930d85) (w 0x12b4238886a801b 0x3410481e50506 0x70c04781bf0332 0x1c002800b0ad2))))) (q (q (w 0x17ac0e684a0801b 0x82415a81770b1e 0x3414987ad0b2a 0x2c2b481bf0332) (w 0x16640048523009e 0x140008003010a 0xec00381c7000e 0xc01d81370006)) (q (w 0x1402d8000800b 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h43 h55 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u39 := (R (R (R Z4103 u43 43) u103 103) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s1314553 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1541 96),Z2977,(R u1 Z9 1)⟩,⟨(R u65 Z450 65),Z2054,Z3460,(R u65 Z450 65)⟩,⟨(R u82 Z906 82),Z2356,Z3868,(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),Z2730,(R (R Z4122 u43 43) u107 107),(R u96 Z1210 96)⟩⟩,⟨⟨Z158,(R u34 Z1801 34),Z3089,Z158⟩,⟨(R Z588 u16 16),(R u34 Z2119 34),Z3540,(R Z588 u16 16)⟩,⟨(R u82 Z1009 82),(R Z2456 u47 47),Z3908,(R u82 Z1009 82)⟩,⟨(R u91 Z1264 91),Z2781,Z4157,(R u91 Z1264 91)⟩⟩,⟨⟨Z249,(R Z1877 u33 33),Z3221,Z249⟩,⟨(R u15 Z632 15),Z2242,Z3665,(R u15 Z632 15)⟩,⟨(R Z1070 u81 81),Z2594,Z3937,(R Z1070 u81 81)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u127 Z2847 127),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1950 98),Z3317,Z353⟩,⟨(R u80 Z701 80),Z2317,Z3763,(R u80 Z701 80)⟩,⟨Z1156,Z2680,Z4029,Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2910 u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2994,(R u65 Z28 65)⟩,⟨Z472,(R Z2061 u103 103),Z3465,Z472⟩,⟨Z917,Z2361,Z3880,Z917⟩,⟨(R u96 Z1216 96),Z2739,Z4129,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1828 98),(R Z3096 u59 59),(R u1 Z195 1)⟩,⟨(R u80 Z598 80),(R u98 Z2145 98),Z3589,(R u80 Z598 80)⟩,⟨Z1037,(R u80 Z2465 80),Z3914,Z1037⟩,⟨(R u91 Z1277 91),Z2788,Z4162,(R u91 Z1277 91)⟩⟩,⟨⟨Z300,(R (R Z1901 u97 97) u103 103),(R (R Z3225 u125 125) u128 128),Z300⟩,⟨Z652,Z2266,Z3686,Z652⟩,⟨(R u82 Z1107 82),Z2633,(R (R Z3950 u43 43) u107 107),(R u82 Z1107 82)⟩,⟨Z1414,(R Z2880 u55 55),Z1414,Z1414⟩⟩,⟨⟨(R Z378 u16 16),Z2011,Z3325,(R Z378 u16 16)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z2327 u125 125),Z3826,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1167,Z2691,Z4056,Z1167⟩,⟨Z1519,(R (R Z2935 u59 59) u61 61),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1739 98),Z3004,(R u1 Z102 1)⟩,⟨(R u15 Z513 15),(R (R Z2086 u33 33) u43 43),Z3495,(R u15 Z513 15)⟩,⟨(R u91 Z952 91),Z2369,Z3884,(R u91 Z952 91)⟩,⟨(R u96 Z1225 96),(R Z2750 u125 125),Z4136,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1839 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u65 Z227 65)⟩,⟨Z618,(R u98 Z2157 98),Z3613,Z618⟩,⟨Z1052,(R u80 Z2476 80),Z3918,Z1052⟩,⟨(R u18 Z1303 18),Z2799,Z4166,(R u18 Z1303 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u34 Z1918 34),(R u127 Z3260 127),(R u15 Z314 15)⟩,⟨(R Z665 u79 79),(R Z2273 u107 107),Z3735,(R Z665 u79 79)⟩,⟨(R u82 Z1120 82),(R Z2645 u123 123),Z3956,(R u82 Z1120 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2888,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z417 1),(R u39 Z2020 39),Z3337,(R u1 Z417 1)⟩,⟨(R u96 (R u80 Z815 80) 96),Z2333,Z3832,(R u96 (R u80 Z815 80) 96)⟩,⟨(R Z1179 u95 95),(R Z2696 u114 114),Z4063,(R Z1179 u95 95)⟩,⟨(R u96 Z1530 96),Z2958,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1770 u33 33) u43 43),(R Z3016 u114 114),(R u65 Z126 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z2111 u97 97) u107 107),Z3521,(R (R Z560 u79 79) u107 107)⟩,⟨(R Z966 u81 81),Z2380,Z3896,(R Z966 u81 81)⟩,⟨Z1235,Z2755,Z4140,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1852,(R Z3199 u61 61),(R u65 Z237 65)⟩,⟨(R u15 Z622 15),Z2223,Z3639,(R u15 Z622 15)⟩,⟨Z1063,Z2525,Z3931,Z1063⟩,⟨(R u82 Z1332 82),(R u127 Z2834 127),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1938 98),(R u63 Z3267 63),(R Z347 u79 79)⟩,⟨Z671,(R (R Z2302 u47 47) u61 61),Z3759,Z671⟩,⟨(R (R Z1151 u31 31) u55 55),Z2664,Z3960,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1490,Z2904,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z443 65),Z2030,Z3397,(R u65 Z443 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2341,Z3858,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1185,Z2719,(R (R Z4118 u43 43) u107 107),Z1185⟩,⟨Z1535,(R (R Z2964 u123 123) u125 125),Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1542 96),Z2978,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z452 65),Z2056,Z3462,(R u65 Z452 65)⟩,⟨(R u82 Z907 82),Z2357,Z3873,(R u82 Z907 82)⟩,⟨Z1212,Z2733,(R (R Z4123 u43 43) u107 107),Z1212⟩⟩,⟨⟨Z159,(R u34 Z1803 34),(R Z3092 u59 59),Z159⟩,⟨(R Z590 u16 16),(R u34 Z2128 34),Z3542,(R Z590 u16 16)⟩,⟨(R u82 Z1012 82),(R (R Z2458 u16 16) u47 47),Z3909,(R u82 Z1012 82)⟩,⟨(R u91 Z1265 91),Z2782,Z4158,(R u91 Z1265 91)⟩⟩,⟨⟨Z261,Z1887,Z3222,Z261⟩,⟨(R u15 Z634 15),Z2243,Z3680,(R u15 Z634 15)⟩,⟨(R Z1072 u81 81),(R (R Z2616 u55 55) u59 59),Z3938,(R Z1072 u81 81)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u127 Z2850 127),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z363,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3318,Z363⟩,⟨(R u80 Z710 80),(R Z2323 u125 125),Z3764,(R u80 Z710 80)⟩,⟨Z1158,Z2681,Z4032,Z1158⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2911 u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2995,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z509 u66 66),(R Z2062 u103 103),Z3467,(R Z509 u66 66)⟩,⟨(R (R Z941 u17 17) u27 27),Z2363,Z3881,(R (R Z941 u17 17) u27 27)⟩,⟨(R u96 Z1217 96),Z2745,Z4131,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1836 98),Z3111,(R u1 Z213 1)⟩,⟨(R u80 Z604 80),(R u98 Z2148 98),Z3591,(R u80 Z604 80)⟩,⟨Z1038,(R u80 Z2468 80),Z3915,Z1038⟩,⟨Z1280,Z2793,Z4163,Z1280⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z1906 34),(R (R Z3226 u125 125) u128 128),(R u15 Z308 15)⟩,⟨Z653,Z2268,Z3688,Z653⟩,⟨(R u82 Z1109 82),(R Z2641 u123 123),Z3951,(R u82 Z1109 82)⟩,⟨Z1447,(R Z2881 u55 55),Z1447,Z1447⟩⟩,⟨⟨(R u80 Z388 80),(R u39 Z2016 39),Z3327,(R u80 Z388 80)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z2328 u125 125),Z3829,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1168,Z2692,Z4059,Z1168⟩,⟨(R u96 Z1527 96),Z2946,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3010,(R u65 Z116 65)⟩,⟨(R u15 Z517 15),(R (R Z2088 u33 33) u43 43),Z3496,(R u15 Z517 15)⟩,⟨(R u91 Z960 91),Z2374,Z3885,(R u91 Z960 91)⟩,⟨(R u96 Z1226 96),(R Z2751 u125 125),Z4137,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1840 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z231 65)⟩,⟨(R u15 Z619 15),(R u98 Z2158 98),Z3620,(R u15 Z619 15)⟩,⟨Z1057,(R u80 Z2479 80),Z3924,Z1057⟩,⟨(R u82 Z1319 82),(R Z2802 u114 114),Z4167,(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1932 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u15 Z317 15)⟩,⟨(R Z666 u79 79),Z2276,Z3739,(R Z666 u79 79)⟩,⟨Z1126,(R Z2646 u123 123),Z3957,Z1126⟩,⟨(R (R Z1473 u31 31) u61 61),Z2891,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u39 Z2021 39),Z3339,(R u1 Z426 1)⟩,⟨(R u96 (R u80 Z817 80) 96),Z2336,Z3837,(R u96 (R u80 Z817 80) 96)⟩,⟨(R Z1180 u95 95),(R Z2697 u114 114),Z4064,(R Z1180 u95 95)⟩,⟨Z1532,(R (R Z2959 u123 123) u125 125),Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z3017 u114 114),(R u65 Z128 65)⟩,⟨Z565,(R (R Z2112 u97 97) u107 107),Z3536,Z565⟩,⟨(R u18 Z971 18),(R u127 Z2411 127),Z3900,(R u18 Z971 18)⟩,⟨Z1241,Z2757,Z4153,Z1241⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1855 39),(R Z3200 u61 61),(R u65 Z238 65)⟩,⟨Z626,Z2236,Z3641,Z626⟩,⟨Z1064,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3934,Z1064⟩,⟨(R Z1337 u92 92),(R u127 Z2837 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1942 98),(R u63 Z3269 63),(R (R Z348 u79 79) u103 103)⟩,⟨(R Z694 u16 16),Z2304,Z3760,(R Z694 u16 16)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2665,(R (R Z4023 u43 43) u107 107),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1494 u95 95),(R Z2906 u128 128),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z2031,Z3399,(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2345,Z3860,(R u96 (R u80 Z823 80) 96)⟩,⟨Z1192,(R (R Z2722 u55 55) u61 61),(R (R Z4119 u43 43) u107 107),Z1192⟩,⟨(R u96 Z1538 96),Z2965,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1551,(R Z2990 u50 50),(R u65 Z24 65)⟩,⟨Z455,(R Z2059 u103 103),Z3463,Z455⟩,⟨(R u82 Z910 82),Z2358,Z3874,(R u82 Z910 82)⟩,⟨(R u96 Z1213 96),Z2736,Z4124,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 Z1810 34),(R Z3093 u59 59),(R Z191 u66 66)⟩,⟨(R u80 Z592 80),(R u34 Z2134 34),Z3543,(R u80 Z592 80)⟩,⟨(R Z1021 u92 92),(R (R Z2459 u16 16) u47 47),Z3912,(R Z1021 u92 92)⟩,⟨(R u91 Z1273 91),Z2783,Z4160,(R u91 Z1273 91)⟩⟩,⟨⟨Z276,Z1898,Z3223,Z276⟩,⟨Z650,Z2261,Z3682,Z650⟩,⟨(R Z1074 u81 81),Z2624,Z3939,(R Z1074 u81 81)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2855 u103 103),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3319,(R Z374 u16 16)⟩,⟨(R u80 Z713 80),(R Z2325 u125 125),Z3787,(R u80 Z713 80)⟩,⟨Z1159,Z2682,(R (R Z4054 u43 43) u107 107),Z1159⟩,⟨Z1500,Z2912,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 Z1735 98),Z2998,(R u1 Z92 1)⟩,⟨(R Z510 u66 66),Z2064,Z3488,(R Z510 u66 66)⟩,⟨(R u91 Z948 91),Z2365,Z3882,(R u91 Z948 91)⟩,⟨(R u96 Z1222 96),(R Z2747 u125 125),Z4132,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R u65 Z225 65)⟩,⟨(R u80 Z609 80),(R u98 Z2151 98),Z3595,(R u80 Z609 80)⟩,⟨(R Z1046 u17 17),(R u80 Z2470 80),Z3916,(R Z1046 u17 17)⟩,⟨(R Z1286 u81 81),Z2794,Z4164,(R Z1286 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u34 Z1910 34),(R (R Z3227 u125 125) u128 128),(R u39 (R u15 Z309 15) 39)⟩,⟨Z663,Z2269,Z3697,Z663⟩,⟨(R u82 Z1113 82),(R Z2642 u123 123),Z3952,(R u82 Z1113 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z2883 u55 55),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z402,(R u39 Z2018 39),Z3328,Z402⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2329,Z3830,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),Z2693,Z4060,(R Z1176 u95 95)⟩,⟨(R u96 Z1528 96),Z2947,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1746,(R Z3013 u114 114),(R u65 Z117 65)⟩,⟨(R u91 Z541 91),Z2096,Z3500,(R u91 Z541 91)⟩,⟨(R u91 Z961 91),Z2375,Z3886,(R u91 Z961 91)⟩,⟨(R u96 Z1228 96),(R Z2752 u125 125),Z4138,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1841 98),Z3192,(R u65 Z232 65)⟩,⟨(R u15 Z620 15),(R u98 Z2160 98),Z3632,(R u15 Z620 15)⟩,⟨Z1058,(R Z2482 u128 128),(R (R Z3929 u43 43) u107 107),Z1058⟩,⟨(R u82 Z1322 82),(R Z2804 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1936 98),(R u63 Z3265 63),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z667 u79 79),(R (R Z2299 u47 47) u61 61),Z3756,(R Z667 u79 79)⟩,⟨Z1129,Z2647,Z3958,Z1129⟩,⟨Z1478,Z2892,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z434 65),Z2027,Z3341,(R u65 Z434 65)⟩,⟨(R u96 (R u80 Z819 80) 96),Z2338,Z3848,(R u96 (R u80 Z819 80) 96)⟩,⟨(R Z1181 u95 95),(R Z2699 u114 114),(R (R Z4114 u43 43) u107 107),(R Z1181 u95 95)⟩,⟨Z1533,(R (R Z2960 u123 123) u125 125),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1798 u97 97) u103 103) u107 107),Z3071,(R u65 Z129 65)⟩,⟨Z573,(R (R Z2114 u97 97) u107 107),Z3538,Z573⟩,⟨(R u82 Z997 82),(R (R (R Z2430 u79 79) u103 103) u107 107),Z3902,(R u82 Z997 82)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2767,Z4154,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1866 39),(R Z3201 u61 61),(R u65 Z239 65)⟩,⟨Z628,Z2239,Z3642,Z628⟩,⟨Z1065,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3935,Z1065⟩,⟨(R u91 Z1381 91),(R u127 Z2841 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1943 98),(R u63 Z3270 63),(R (R Z350 u79 79) u103 103)⟩,⟨(R Z695 u16 16),Z2309,Z3761,(R Z695 u16 16)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2678,Z4024,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2907 u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z2051,Z3434,(R u65 Z447 65)⟩,⟨(R u80 (R Z825 u79 79) 80),Z2348,Z3861,(R u80 (R Z825 u79 79) 80)⟩,⟨Z1198,Z2727,(R (R Z4120 u43 43) u107 107),Z1198⟩,⟨(R u96 Z1539 96),Z2966,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u80 Z1646 80) 96),Z2992,(R u65 Z25 65)⟩,⟨Z460,(R Z2060 u103 103),Z3464,Z460⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2359,Z3875,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1215,Z2738,Z4128,Z1215⟩⟩,⟨⟨Z194,(R u98 Z1827 98),(R Z3094 u59 59),Z194⟩,⟨(R u80 Z596 80),(R u34 Z2137 34),Z3560,(R u80 Z596 80)⟩,⟨Z1023,(R (R Z2460 u16 16) u47 47),Z3913,Z1023⟩,⟨(R u91 Z1274 91),Z2787,Z4161,(R u91 Z1274 91)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1900 u97 97) u103 103),(R (R Z3224 u125 125) u128 128),(R Z296 u66 66)⟩,⟨Z651,Z2265,Z3684,Z651⟩,⟨(R u82 Z1103 82),Z2627,Z3945,(R u82 Z1103 82)⟩,⟨Z1410,Z2859,Z1410,Z1410⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3321,(R Z377 u16 16)⟩,⟨Z722,(R Z2326 u125 125),Z3803,Z722⟩,⟨Z1162,Z2690,Z4055,Z1162⟩,⟨Z1510,(R (R Z2934 u59 59) u61 61),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),Z3003,(R u1 Z99 1)⟩,⟨Z512,Z2083,Z3491,Z512⟩,⟨(R u91 Z951 91),Z2367,Z3883,(R u91 Z951 91)⟩,⟨(R u96 Z1223 96),(R Z2748 u125 125),Z4135,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1838 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u65 Z226 65)⟩,⟨(R Z615 u92 92),(R u98 Z2154 98),Z3596,(R Z615 u92 92)⟩,⟨Z1051,(R u80 Z2474 80),Z3917,Z1051⟩,⟨Z1288,Z2795,Z4165,Z1288⟩⟩,⟨⟨(R u39 Z310 39),(R u34 Z1916 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u39 Z310 39)⟩,⟨Z664,(R Z2271 u107 107),Z3706,Z664⟩,⟨(R u82 Z1115 82),(R Z2644 u123 123),Z3955,(R u82 Z1115 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2884 u55 55),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z408 1),(R u39 Z2019 39),Z3335,(R u1 Z408 1)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2332,Z3831,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R Z2694 u114 114),Z4061,(R Z1177 u95 95)⟩,⟨(R u96 Z1529 96),Z2948,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u39 Z1765 39),(R Z3015 u114 114),(R u65 Z125 65)⟩,⟨(R u91 Z546 91),Z2109,Z3505,(R u91 Z546 91)⟩,⟨(R u91 Z963 91),Z2377,Z3895,(R u91 Z963 91)⟩,⟨Z1231,Z2753,Z4139,Z1231⟩⟩,⟨⟨(R u65 Z233 65),Z1850,(R Z3198 u61 61),(R u65 Z233 65)⟩,⟨(R u15 Z621 15),(R u98 Z2163 98),Z3635,(R u15 Z621 15)⟩,⟨Z1059,Z2499,Z3930,Z1059⟩,⟨(R u82 Z1323 82),(R Z2805 u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z329,(R u98 Z1937 98),(R u63 Z3266 63),Z329⟩,⟨(R Z668 u79 79),(R (R Z2300 u47 47) u61 61),Z3758,(R Z668 u79 79)⟩,⟨(R Z1150 u31 31),Z2652,Z3959,(R Z1150 u31 31)⟩,⟨Z1479,Z2898,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z440 65),Z2028,Z3395,(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z2339,Z3854,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1182,Z2700,(R (R Z4115 u43 43) u107 107),Z1182⟩,⟨Z1534,(R (R Z2961 u123 123) u125 125),Z1534,Z1534⟩⟩⟩,⟨⟨⟨Z146,Z1799,Z3088,Z146⟩,⟨Z574,(R Z2115 u97 97),Z3539,Z574⟩,⟨(R u82 Z1000 82),Z2435,(R (R Z3907 u43 43) u107 107),(R u82 Z1000 82)⟩,⟨(R u91 Z1262 91),Z2768,Z4155,(R u91 Z1262 91)⟩⟩,⟨⟨Z244,(R u39 Z1868 39),Z3220,Z244⟩,⟨(R u15 Z630 15),Z2241,Z3651,(R u15 Z630 15)⟩,⟨Z1069,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3936,Z1069⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u127 Z2843 127),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1948 98),(R u63 Z3272 63),(R (R Z351 u79 79) u103 103)⟩,⟨(R u80 Z700 80),Z2311,Z3762,(R u80 Z700 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2679,Z4025,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2909 u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),Z2053,Z3456,(R u65 Z449 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2349,Z3866,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1201,Z2729,(R (R Z4121 u43 43) u107 107),Z1201⟩,⟨(R u96 Z1540 96),Z2968,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
