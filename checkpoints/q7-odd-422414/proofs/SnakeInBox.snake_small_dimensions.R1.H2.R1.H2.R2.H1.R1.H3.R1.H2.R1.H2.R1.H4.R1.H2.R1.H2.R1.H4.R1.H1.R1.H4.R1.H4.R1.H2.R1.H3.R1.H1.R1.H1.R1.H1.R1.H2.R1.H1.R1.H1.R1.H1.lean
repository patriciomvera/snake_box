import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1959322 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622771) (lf 132507057627309) (lf 141838208024582)) (node (lf 88520417992841) (lf 35738222026797) (lf 139104597410012) (lf 88520417992841)) (node (lf 85772310036618) (lf 5436416017) (lf 126454307012636) (lf 85772310036618)) (node (lf 96218878664843) (lf 121510263619740) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 11208417415) (lf 101167352037526) (lf 1990771) (lf 11208417415)) (node (lf 10403111059) (lf 12953518240) (lf 3309863) (lf 10403111059)) (node (lf 1745010702) (lf 1744981) (lf 1523770) (lf 1745010702)) (node (lf 7315365933) (lf 128108608413863) (lf 7315365933) (lf 7315365933))) (node (node (lf 5033385995) (lf 101717107974297) (lf 68727329415253) (lf 5033385995)) (node (lf 10268893331) (lf 15638012103) (lf 3342681) (lf 10268893331)) (node (lf 12081004712) (lf 1728711) (lf 2031736) (lf 12081004712)) (node (lf 11745411214) (lf 136905372803273) (lf 11745411214) (lf 11745411214))) (node (node (lf 112711552868493) (lf 9150449853405433594024) (lf 66528238960728) (lf 112711552868493)) (node (lf 6789122479188201341064) (lf 5436448781) (lf 131951059927056) (lf 6789122479188201341064)) (node (lf 1035927981128999046) (lf 136903762026649) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102816619602099) (lf 129758144512170) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 9799024774) (lf 31339772796951) (lf 1135039063399170220) (lf 9799024774)) (node (lf 936828446616682632) (lf 68723839311925) (lf 3162371) (lf 936828446616682632)) (node (lf 1286173) (lf 132505178546321) (lf 138548935098396) (lf 1286173)) (node (lf 129204227498123) (lf 753744) (lf 129204227498123) (lf 129204227498123))) (node (node (lf 92919001325703) (lf 66524279136309) (lf 63779392602162) (lf 92919001325703)) (node (lf 14161436819) (lf 1745097) (lf 3350935) (lf 14161436819)) (node (lf 88521223381137) (lf 14832804051) (lf 136351925076026) (lf 88521223381137)) (node (lf 129753983303820) (lf 127558852591782) (lf 129753983303820) (lf 129753983303820))) (node (node (lf 13624254603) (lf 136902151184567) (lf 136905641320629) (lf 13624254603)) (node (lf 12282159239) (lf 14027399305) (lf 3285391) (lf 12282159239)) (node (lf 100617059377319) (lf 1777753) (lf 138553901154406) (lf 100617059377319)) (node (lf 35737416622097) (lf 1117024664621465800) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 1171471) (lf 33539064422427) (lf 136905641238745) (lf 1171471)) (node (lf 7969822190145161576584) (lf 13758980237) (lf 105563317338136) (lf 7969822190145161576584)) (node (lf 3288670217) (lf 6174687258) (lf 3288670217) (lf 3288670217)) (node (lf 102816619585683) (lf 68727060930667) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 4765048839) (lf 30790016876566) (lf 62129655578704) (lf 4765048839)) (node (lf 1543675923) (lf 1581121) (lf 3293443) (lf 1543675923)) (node (lf 121506840682651) (lf 131955422724240) (lf 102266795671606) (lf 121506840682651)) (node (lf 129205167022219) (lf 133606435250403) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 110512261177481) (lf 66524279136297) (lf 134706483585203) (lf 110512261177481)) (node (lf 954862087519248530) (lf 179225227747334) (lf 3342661) (lf 954862087519248530)) (node (lf 88521156264080) (lf 14564368533) (lf 128655746220096) (lf 88521156264080)) (node (lf 216198623455920142) (lf 62129454243913) (lf 216198623455920142) (lf 216198623455920142))) (node (node (lf 11476885643) (lf 106115288703129) (lf 139104933028021) (lf 11476885643)) (node (lf 396347555212083208) (lf 8560262142083443769480) (lf 3219847) (lf 396347555212083208)) (node (lf 127005875314855) (lf 5973286937) (lf 136355548954736) (lf 127005875314855)) (node (lf 35737416572945) (lf 1117024664621220008) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 3154239495) (lf 32989308600346) (lf 136905574121656) (lf 3154239495)) (node (lf 3959660571) (lf 15906611405) (lf 131951596797976) (lf 3959660571)) (node (lf 12416524425) (lf 761941) (lf 12416524425) (lf 12416524425)) (node (lf 837769598330101906) (lf 139104396091627) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 13355786375) (lf 101717107859607) (lf 16175169768) (lf 13355786375)) (node (lf 5570224147) (lf 4362534960) (lf 3178789) (lf 5570224147)) (node (lf 990879889489084556) (lf 1522279351851835410) (lf 131953610063926) (lf 990879889489084556)) (node (lf 1417261) (lf 57181517660230) (lf 1417261) (lf 1417261))) (node (node (lf 1812062219) (lf 35737953443865) (lf 134156727763122) (lf 1812062219)) (node (lf 3691192343) (lf 126457260597382) (lf 3293515) (lf 3691192343)) (node (lf 160532187676712) (lf 1777875) (lf 1884262) (lf 160532187676712)) (node (lf 25841342136334) (lf 132506789404873) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 95117487743115) (lf 136902151184553) (lf 1135041812513849524) (lf 95117487743115)) (node (lf 119307817394325) (lf 15705137290) (lf 102264245534736) (lf 119307817394325)) (node (lf 127005875298439) (lf 14564368537) (lf 127005875298439) (lf 127005875298439)) (node (lf 32439284441139) (lf 130307900334283) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 79174434898054) (lf 12550815898) (lf 68727262249052) (lf 79174434898054)) (node (lf 221195) (lf 1712209) (lf 100066027552796) (lf 221195)) (node (lf 1400875) (lf 8389369885) (lf 1400875) (lf 1400875)) (node (lf 4094074931) (lf 139104127639725) (lf 4094074931) (lf 4094074931))))) (node (node (node (node (lf 1138823) (lf 12148170901) (lf 139104127393965) (lf 1138823)) (node (lf 114909770817679) (lf 35738222026781) (lf 16980541676) (lf 114909770817679)) (node (lf 102265051635858) (lf 7583965201) (lf 128653330300956) (lf 102265051635858)) (node (lf 129204361732267) (lf 138553297895580) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 13356032135) (lf 100617260679318) (lf 64329148555347) (lf 13356032135)) (node (lf 12013723795) (lf 696397) (lf 3277107) (lf 12013723795)) (node (lf 213014) (lf 5973385299) (lf 126456320278586) (lf 213014)) (node (lf 11611234445) (lf 127008828350631) (lf 11611234445) (lf 11611234445))) (node (node (lf 5033517067) (lf 136901614297269) (lf 13724918087124272185396) (lf 5033517067)) (node (lf 10268893319) (lf 13490512009) (lf 3318163) (lf 10268893319)) (node (lf 1368103) (lf 1728663) (lf 2064508) (lf 1368103)) (node (lf 96218677297294) (lf 136905372803241) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 112711552966797) (lf 9150418326558640242840) (lf 66528238960696) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 136349106503696) (lf 7969714099905612644488)) (node (lf 1384489) (lf 136903761928345) (lf 1384489) (lf 1384489)) (node (lf 100617462112403) (lf 129758144315562) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 1006706695) (lf 31339772698647) (lf 1974385) (lf 1006706695)) (node (lf 936836693155233932) (lf 68723839311917) (lf 3187075) (lf 936836693155233932)) (node (lf 414364153013288980) (lf 131955422757064) (lf 105564793733166) (lf 414364153013288980)) (node (lf 102816082649227) (lf 720976) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 110511187370119) (lf 35737953558569) (lf 63228495937586) (lf 110511187370119)) (node (lf 86321931657363) (lf 1745101) (lf 3178821) (lf 86321931657363)) (node (lf 106113677893785) (lf 16443416787) (lf 138550948364346) (lf 106113677893785)) (node (lf 1433647) (lf 127008761233574) (lf 1433647) (lf 1433647))) (node (node (lf 10403045515) (lf 101717107875993) (lf 139104664576213) (lf 10403045515)) (node (lf 819738705199775878) (lf 15638143177) (lf 3309941) (lf 819738705199775878)) (node (lf 96218610196615) (lf 8120901717) (lf 136355146301546) (lf 96218610196615)) (node (lf 62126769446959) (lf 1117024664621465768) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 1140973579) (lf 270248416591036442) (lf 136905641238713) (lf 1140973579)) (node (lf 1269787) (lf 14832771277) (lf 1245208) (lf 1269787)) (node (lf 12416524455) (lf 6174621722) (lf 12416524455) (lf 12416524455)) (node (lf 133603213631667) (lf 68727060930637) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 9597689991) (lf 30239925518358) (lf 62129655578672) (lf 9597689991)) (node (lf 1812111379) (lf 35738222010417) (lf 3326211) (lf 1812111379)) (node (lf 720662262378037388) (lf 1728595) (lf 105565330604086) (lf 720662262378037388)) (node (lf 837765199746654346) (lf 15705358563) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 900803498022609030) (lf 66524279136281) (lf 133605898215603) (lf 900803498022609030)) (node (lf 1237015) (lf 15503794375) (lf 3211591) (lf 1237015)) (node (lf 105563922071704) (lf 16443482325) (lf 131954281152576) (lf 105563922071704)) (node (lf 26391433527334) (lf 13282160193960348811304) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 13624369291) (lf 136902151184565) (lf 139104664330421) (lf 13624369291)) (node (lf 101715631349911) (lf 7181262859) (lf 83572547584016) (lf 101715631349911)) (node (lf 100617059360903) (lf 8120901657) (lf 138554572243056) (lf 100617059360903)) (node (lf 62126769446953) (lf 1925227) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 9961448974183116652550) (lf 32438948806682) (lf 136905573990584) (lf 9961448974183116652550)) (node (lf 3959644179) (lf 14832738445) (lf 133051108442136) (lf 3959644179)) (node (lf 15637881001) (lf 761933) (lf 15637881001) (lf 15637881001)) (node (lf 1089971177462849682) (lf 132507057873101) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 10134610055) (lf 100617327796375) (lf 16175169744) (lf 10134610055)) (node (lf 3422773267) (lf 1581240) (lf 3260709) (lf 3422773267)) (node (lf 990878240020267148) (lf 16309199059) (lf 136351656640566) (lf 990878240020267148)) (node (lf 3288703019) (lf 57181517660198) (lf 3288703019) (lf 3288703019))) (node (node (lf 2885804043) (lf 66524816023593) (lf 133605831098546) (lf 2885804043)) (node (lf 3691175955) (lf 1646665) (lf 3342667) (lf 3691175955)) (node (lf 1417385) (lf 14564352151) (lf 1917034) (lf 1417385)) (node (lf 96218744414351) (lf 132506789404841) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 95118293049483) (lf 136902151184537) (lf 1135043461982617780) (lf 95118293049483)) (node (lf 119309428007061) (lf 1679437) (lf 105562780467216) (lf 119309428007061)) (node (lf 819750800968704134) (lf 16711885001) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 32439284424723) (lf 130307900334251) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 95667109314694) (lf 12550750362) (lf 68727262117948) (lf 95667109314694)) (node (lf 483355) (lf 7583965261) (lf 102265050841116) (lf 483355)) (node (lf 58827831877675) (lf 139103053717661) (lf 58827831877675) (lf 58827831877675)) (node (lf 4094107701) (lf 130307900154029) (lf 4094107701) (lf 4094107701))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 1080994218401956012) (lf 1204359)) (node (lf 720655664502898824) (lf 68723839311931) (lf 16980541660) (lf 720655664502898824)) (node (lf 102265051635850) (lf 12396716465226405969936) (lf 133051376877596) (lf 102265051635850)) (node (lf 102815948431499) (lf 138553297830044) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 7305658333200028598407) (lf 1515577) (lf 63779392733266) (lf 7305658333200028598407)) (node (lf 12013756563) (lf 178126521466952) (lf 3309875) (lf 12013756563)) (node (lf 213006) (lf 7852466261) (lf 128655343566906) (lf 213006)) (node (lf 15906218155) (lf 127558852821190) (lf 15906218155) (lf 15906218155))) (node (node (lf 10403029131) (lf 106115288719529) (lf 139104933028083) (lf 10403029131)) (node (lf 12282175639) (lf 14564335817) (lf 3309929) (lf 12282175639)) (node (lf 56628540203047) (lf 1630359) (lf 133056342933606) (lf 56628540203047)) (node (lf 35737416622125) (lf 132506789159081) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 918828891648401546) (lf 9150449853405299277976) (lf 66528238829624) (lf 918828891648401546)) (node (lf 7969822190145161576596) (lf 14832738507) (lf 100065759117336) (lf 7969822190145161576596)) (node (lf 3825541159) (lf 1117012018828214424) (lf 3825541159) (lf 3825541159)) (node (lf 133602945179827) (lf 129207784521898) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 1543626759) (lf 30790016974886) (lf 62129722499121) (lf 1543626759)) (node (lf 936836693155233928) (lf 68723839311901) (lf 3227907) (lf 936836693155233928)) (node (lf 414364153013288972) (lf 114912656949392) (lf 1425454) (lf 414364153013288972)) (node (lf 129205167055019) (lf 1859683) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 110512261111943) (lf 35737953558553) (lf 134706483716307) (lf 110512261111943)) (node (lf 117108525703317) (lf 14228750536) (lf 3195205) (lf 117108525703317)) (node (lf 106113677893777) (lf 14832836821) (lf 1572928) (lf 106113677893777)) (node (lf 26941189349391) (lf 1908841) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 11476787339) (lf 136901614297257) (lf 139104664576181) (lf 11476787339)) (node (lf 1253401) (lf 14564270217) (lf 3252619) (lf 1253401)) (node (lf 127005338443943) (lf 5973385241) (lf 138554169589866) (lf 127005338443943)) (node (lf 62125695688721) (lf 1080992019110232232) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 3154255887) (lf 32989308665898) (lf 136905641107641) (lf 3154255887)) (node (lf 3959660571) (lf 15906513101) (lf 126454038577176) (lf 3959660571)) (node (lf 11342766217) (lf 5503533082) (lf 11342766217) (lf 11342766217)) (node (lf 133602945163411) (lf 68727060930605) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 10134560903) (lf 101717107957927) (lf 62129655382064) (lf 10134560903)) (node (lf 1812127763) (lf 4362567736) (lf 3350935) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 7718215763) (lf 1490998) (lf 8117288054694580748428)) (node (lf 1053937981860438154) (lf 16242229475) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 900812294115631238) (lf 35737953542169) (lf 134156727894226) (lf 900812294115631238)) (node (lf 1677910035) (lf 13490512007) (lf 3342663) (lf 1677910035)) (node (lf 105563922071696) (lf 14832803989) (lf 136352327729216) (lf 105563922071696)) (node (lf 26391433527310) (lf 13282196226605859799080) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 13624500363) (lf 136901614280857) (lf 1135043461982863540) (lf 13624500363)) (node (lf 119307280507017) (lf 1486246156249423882) (lf 95667175669776) (lf 119307280507017)) (node (lf 127005875364007) (lf 12691900403601361141784) (lf 136355683172466) (lf 127005875364007)) (node (lf 62126769446929) (lf 59380809351242) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 102816351084699) (lf 136904768684216) (lf 96216999387275)) (node (lf 221203) (lf 15906480269) (lf 136349643374616) (lf 221203)) (node (lf 15637749897) (lf 1024093) (lf 15637749897) (lf 15637749897)) (node (lf 1089973376486105234) (lf 132507057873069) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 11208351879) (lf 101167352135846) (lf 16175136976) (lf 11208351879)) (node (lf 10403094675) (lf 12953518240) (lf 3309861) (lf 10403094675)) (node (lf 990879889489035404) (lf 16309182611) (lf 138550679928886) (lf 990879889489035404)) (node (lf 4094009387) (lf 56631426072614) (lf 4094009387) (lf 4094009387))) (node (node (lf 5033287691) (lf 66524816023577) (lf 2007157) (lf 5033287691)) (node (lf 3691175943) (lf 5973352521) (lf 3342673) (lf 3691175943)) (node (lf 1482921) (lf 1777863) (lf 1966192) (lf 1482921)) (node (lf 11745444006) (lf 136904835915977) (lf 11745444006) (lf 11745444006))) (node (node (lf 95118293082253) (lf 136901614182553) (lf 2039929) (lf 95118293082253)) (node (lf 101715631349897) (lf 5436448843) (lf 1179664) (lf 101715631349897)) (node (lf 1035927981531660455) (lf 14564270233) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 63225878470707) (lf 129207851638955) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1187857) (lf 102816283967642) (lf 68726725247036) (lf 1187857)) (node (lf 102814874558611) (lf 5436448785) (lf 105563585773596) (lf 102814874558611)) (node (lf 58827831894059) (lf 139103053652125) (lf 58827831894059) (lf 58827831894059)) (node (lf 4094074901) (lf 139104396091597) (lf 4094074901) (lf 4094074901))))) (node (node (node (node (lf 1204363) (lf 16443187381) (lf 1135037413930401964) (lf 1204363)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 16980476124) (lf 7674566190327676371080)) (node (lf 102264984453258) (lf 132505178579089) (lf 136349911810076) (lf 102264984453258)) (node (lf 129205167038635) (lf 753752) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 84122371432583) (lf 35737953558581) (lf 63779392733234) (lf 84122371432583)) (node (lf 14161240211) (lf 1679561) (lf 3277117) (lf 14161240211)) (node (lf 180238) (lf 5973385237) (lf 131953878499386) (lf 180238)) (node (lf 15906218125) (lf 127558852821158) (lf 15906218125) (lf 15906218125))) (node (node (lf 11476770955) (lf 106115288719513) (lf 136905641320661) (lf 11476770955)) (node (lf 12282159251) (lf 15638077641) (lf 3309933) (lf 12282159251)) (node (lf 10847144907794660253702) (lf 118761350283414) (lf 136354877866086) (lf 10847144907794660253702)) (node (lf 35737416622121) (lf 136904835670185) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 918828892453707914) (lf 1531963) (lf 66527433523256) (lf 918828892453707914)) (node (lf 7969822186296669536392) (lf 15906480331) (lf 102264782405656) (lf 7969822186296669536392)) (node (lf 7046766631) (lf 6174687306) (lf 7046766631) (lf 7046766631)) (node (lf 133603213615283) (lf 1941613) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 30790016974870) (lf 62129454063665) (lf 2617434119)) (node (lf 936836693155217544) (lf 95509714816837451367415836) (lf 3285391) (lf 936836693155217544)) (node (lf 88521223397525) (lf 131955422757008) (lf 131953073193006) (lf 88521223397525)) (node (lf 129204361715851) (lf 63229100089443) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 92919001391241) (lf 66524816023607) (lf 134706483716275) (lf 92919001391241)) (node (lf 954862087250813074) (lf 1630279) (lf 3293509) (lf 954862087250813074)) (node (lf 106113677861009) (lf 16443449557) (lf 126456722931776) (lf 106113677861009)) (node (lf 26941189316623) (lf 66528037642343) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 13624270987) (lf 136901614297241) (lf 139104933028053) (lf 13624270987)) (node (lf 396347555212083220) (lf 15638012041) (lf 3187075) (lf 396347555212083220)) (node (lf 100616656707719) (lf 8120901705) (lf 133057014022256) (lf 100616656707719)) (node (lf 62126769446957) (lf 1117020816129196200) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 3154239499) (lf 32989308665882) (lf 136905574121688) (lf 3154239499)) (node (lf 237595) (lf 14027432077) (lf 128653061865496) (lf 237595)) (node (lf 15637749927) (lf 1810525) (lf 15637749927) (lf 15637749927)) (node (lf 133603213598867) (lf 13429734148749316948012) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 11208302727) (lf 101717107957911) (lf 132507057856721) (lf 11208302727)) (node (lf 3422740499) (lf 4362567728) (lf 3244303) (lf 3422740499)) (node (lf 990879889489084564) (lf 7718199315) (lf 128655075131446) (lf 990879889489084564)) (node (lf 1053944578930204810) (lf 16242262243) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 900812294652502150) (lf 66524816023605) (lf 134156727894194) (lf 900812294652502150)) (node (lf 1677910023) (lf 15503777927) (lf 3162443) (lf 1677910023)) (node (lf 105563922038928) (lf 16443416725) (lf 138551351017536) (lf 105563922038928)) (node (lf 26391433494542) (lf 136905372803303) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 86321394720907) (lf 106115288604825) (lf 1117027414004367540) (lf 86321394720907)) (node (lf 101715631349909) (lf 13691871370) (lf 100065222246416) (lf 101715631349909)) (node (lf 127005338427527) (lf 16711885013) (lf 138555109113976) (lf 127005338427527)) (node (lf 1466419) (lf 59380809351210) (lf 1466419) (lf 1466419))) (node (node (lf 96216999387271) (lf 12550815914) (lf 2072701) (lf 96216999387271)) (node (lf 3959644171) (lf 8707854109071898132620) (lf 138548666662936) (lf 3959644171)) (node (lf 1044936279962468488) (lf 761885) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 3825639475) (lf 139104127639757) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 13355835527) (lf 101167352135830) (lf 132506990739664) (lf 13355835527)) (node (lf 12013707411) (lf 1581216) (lf 3326245) (lf 12013707411)) (node (lf 1812127759) (lf 133055135768722) (lf 105565599039546) (lf 1812127759)) (node (lf 4094042157) (lf 128108608643271) (lf 4094042157) (lf 4094042157))) (node (node (lf 2885902347) (lf 106115288719541) (lf 68727597867123) (lf 2885902347)) (node (lf 100615582834835) (lf 14027399367) (lf 3162451) (lf 100615582834835)) (node (lf 1482925) (lf 1777815) (lf 1982578) (lf 1482925)) (node (lf 11745443982) (lf 136904835915945) (lf 11745443982) (lf 11745443982))) (node (node (lf 112710479126669) (lf 7084382990303170461848) (lf 66528305946681) (lf 112710479126669)) (node (lf 119309428072601) (lf 7315529805) (lf 126453501706256) (lf 119309428072601)) (node (lf 1035923583082487942) (lf 16711884953) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11289920815357093109778) (lf 129758144512202) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 88520417992845) (lf 35738222026805) (lf 139104664527069) (lf 88520417992845)) (node (lf 102814874558603) (lf 7583965257) (lf 1277980) (lf 102814874558603)) (node (lf 102816082665643) (lf 138553297895628) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852236853) (lf 139104396091565) (lf 7852236853) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7360e681d50a15 0x73426a81cb09b5 0x135616282ac839b 0x136e1d7835309d9) (w 0x142e2a8835309e1 0x9e22acc0fb0245 0xd74156455b81d6 0x11861d784608abb)) (q (w 0x4e425784c30939 0x5ac10f455f854a 0x158e0b783d08ac3 0x10ea2b2c2f70559) (w 0x5e413d4567814a 0xf7a2b5c0eb0ad3 0x72c14c456d885a 0x15c607d81248adf))) (q (q (w 0x8322b9c1ef0011 0x81c22d4575845e 0x15e600b80368aef 0x15ee01182b302bd) (w 0xf8a2bec2bf0571 0x49a2bfc1bf009e 0x8040f845818172 0x16160d284828b07)) (q (w 0xe9a2c3c2850529 0xd7c23a458982aa 0x163622284388b17 0x6f22aec3590ab9) (w 0x894108458f82aa 0x41400381028b23 0x4160eb826e8207 0x88a2c9c181037d)))) (q (q (q (w 0xd7c239459582aa 0x16660b781408b2f 0x126c0ef848f0945 0x128e25582a4891f) (w 0x125609c8495093d 0x2424fc04b0385 0x9ec13b80a5042a 0x1114239459b82fe)) (q (w 0x11d422485988b3b 0x14413b459988e6 0x6340de459f84f2 0x168e0c683e28b43) (w 0x11ba2d2c445086d 0xeec1d445a7888a 0xa0c28445a9829a 0x127c13d45ab850a))) (q (q (w 0x80c058449f8316 0x15f62be841c8b5b 0x106c20c82c7079d 0x2fc0f4821e879f) (w 0xb14165841c817f 0x16c617684088b5f 0x16ce143817d04e1 0x16d609d813f04c5)) (q (w 0x2122dbc1c90531 0x12222dcc047009a 0x424c85bb899e 0xd4c23245bd8272) (w 0x170619880b08b7f 0x122624584890001 0x122e116822f09e9 0xf922e1c2330b7d))))) (q (q (q (q (w 0xf922e2c05100a6 0xa62027c04d009e 0xfc41f045c7845e 0x172e0bc81c28b93) (w 0x6fa2e6c3330701 0x10f424245cf831a 0x174e1f884808ba3 0xa6a2eac36f0ba1)) (q (w 0x51410645d7848a 0x176e19984868bb3 0x12fe25584cf097d 0x150a25bc4cf096d) (w 0x72427044cf887e 0x143e0d581cb0a1e 0x14d22eec3e908f9 0xfa420a45df8466))) (q (q (w 0x17862b0815e882b 0x178e19782cd0559 0x97a2f2c13b04c9 0x5cc1e645e78402) (w 0x12aa2f4c46f08e6 0x12ae15280010b76 0x16ee0ec81db0b79 0x9f22f5c1eb0445)) (q (w 0xc415645ed83d6 0xe0c15583848063 0xe160f582788707 0x11ba2f7c3330869) (w 0x11ca2f8c3c706b6 0x4e22f9c46f02e6 0xbcc044448f891e 0x7ac21d45f585d6)))) (q (q (q (w 0x17e621f84648bef 0xda2fdc37506cd 0x107200cc0190586 0x4ac14e42c3876e) (w 0x17fe07d836a8bfb 0x502300c3ad0839 0x181600486038302 0x48a303c20504ed)) (q (w 0xd4c233460981da 0x4c01b460b875e 0xdaa306c08f0116 0x12a425d460f86ea) (w 0x184600082d50926 0x1042309c1eb086d 0x11e21d8c3b105fe 0x6442f6461586ea))) (q (q (w 0x185e1a983868bdb 0xa9230cc375070d 0xbe41c444b18962 0x187612684748c37) (w 0x87c30fc02102bd 0x3ec1394621843a 0x87c09e861e8c47 0x5ac23a461f843a)) (q (w 0xeaa312c3bf074e 0x11ba2b1c3a50ac6 0x11142404627876e 0x18a61ba83888903) (w 0xe1a2ccc33f0b31 0x18b61b7862b8692 0xf32043c027010d 0x10f423d462f82de)))))) (q (q (q (q (q (w 0x11240f284388c63 0x12be25782a48c67 0x10d421d820508b5 0x18de183841a8c6b) (w 0xe641ce81670769 0xed6222848282cf 0xa9231cc2f90835 0x15416b44bf897e)) (q (w 0xd1a31dc3e107be 0xda231ec2af0166 0x8b414c40f181e2 0x15e60b685788c7f) (w 0x22d6c09f0b59 0x124c00044918922 0x624680008927 0x4e2246c4990271))) (q (q (w 0x127409c44998936 0x134425682a48273 0x62668000854b 0x12e224cc4c90931) (w 0x130c248449b8986 0x127626184ae8923 0x160a249c4a90925 0x5c0af44a9842e)) (q (w 0x12be1418294895b 0x65225cc2f10835 0xcec10f44c380a2 0x129624884a48677) (w 0x10ea264c3290bdd 0x1252266c4370656 0xde423e44d18516 0x111c3134379850e)))) (q (q (q (w 0x190622d84388bdf 0x992321c3130871 0x19162f5821f02a2 0x191e12982590281) (w 0x492324c01d0011 0x1274263464b81de 0x157a1f7c1a107de 0x10421f5c3ed07d6)) (q (w 0xa1414b43ed87d2 0x131e0eb82788823 0xc62326c3fd090d 0xdf41564319897e) (w 0x10fc23c437b86f6 0x193e1f48478897f 0xee615983b90749 0x1062328c2b30749))) (q (q (w 0x87a329c41b058e 0xe441ef46558482 0x196618d84348caf 0x112c32c465b865e) (w 0x19762e884648cb3 0x193a32fc44d086d 0x16b40734661887e 0xeac16083a68cc7)) (q (w 0x116c2bb861e8ccb 0xfc42b685d28c3f 0x195c172863a8adb 0x3fc13d45d38722) (w 0x11ea334c1910ccf 0x61c13d445f88be 0x19b60f5821c8cd7 0xa6a337c61b0585))))) (q (q (q (q (w 0x8c0ad46718492 0x11ca339c3a7074a 0xa541c382250692 0x19de1e082ac8ceb) (w 0x19e61ad83570559 0xab2328c3bd0ca1 0x13521b0c36306c2 0x121a1b1c32d05d6)) (q (w 0xfdc15644d587f2 0x19f612d84748cf7 0x19fe228824308e1 0x9dc13d80a503e5) (w 0x1a0e0f482228d03 0x88419583a1068d 0x93c062847508e6 0x1a1e12184728d0b))) (q (q (w 0x9e2344c313068d 0x3ac091468b83c2 0x1a3e13c80b90d1b 0x1872348c3f7090d) (w 0xf0c20c4693877e 0x3a234bc3f10d2b 0xcf41d24699805e 0x1a1e22486868d37)) (q (w 0x7ac34ec18704ed 0x1a8619c84348d3f 0x10e2351c0b90245 0x120a352c44903ce) (w 0xfcc15646a787fe 0x128c25b82d48d53 0x1aae1fc8482896f 0xe02152c2a50965)))) (q (q (q (w 0x74c24a44b38552 0x3ac09246ad839e 0x127426584428d5f 0x10d2221c1ff064a) (w 0x11e2265c31b088e 0x17aa221c47d0886 0x10622f0c1eb0bc2 0x7bc13e46b18776)) (q (w 0xe9416585628d67 0x119c20782988d6b 0x15cc13c440f8716 0x1ae606080e28d6f) (w 0x19e235dc45108e5 0x2e410746bd87fa 0x1b0623f846e8d7f 0x87a361c32f08b1))) (q (q (w 0x5e40da46c5867e 0x1b2611e851a8d8f 0xf92365c18d04f9 0x8f414a46cd8722) (w 0x7140e3848c8d9f 0x3d407c84908da3 0x9fc11a82948da7 0x7140e381388dab)) (q (w 0x1b6603b81c08daf 0xe9a36dc18d04f5 0xb9c16b46dd829a 0x9e236fc3e507c2) (w 0x27408e46e183de 0xb3c306409d8232 0x582047c08f02ea 0x5340de46e382de))))))) (q (q (q (q (q (q (w 0x9ec05282768dcb 0x1ba60a181b68dcf 0x7ca375c3e707ad 0x6940df41f3840a) (w 0x28c00446ed880e 0x10d410281f08ddf 0xc742b346f18876 0x1bce0ce85bc8acf)) (q (w 0x56a37ac1550441 0x1bde1d283ab02de 0x121424182f10701 0xa9615282b08df3) (w 0x18fa37dc1dd0419 0x7c1d5463f8396 0x100c24346fd803a 0x1aa62d786a88dff))) (q (q (w 0x109a380c3a102bd 0x11143094703871e 0x19e41fb84828e0b 0x1aac0a04707888a) (w 0x1c1c23985f30402 0xf92355c445086e 0x1372173c3e105ce 0x5140db470780da)) (q (w 0x1c2e1ba83688e13 0x1484386c0ed09fd 0x1c461fa83e08e1f 0xf9413d805305ad) (w 0x5042c1818705ce 0x1a842f984730402 0x1a8621b84350152 0x1c4e20981cb0a59)))) (q (q (q (w 0x1c5603480890e0d 0x6fc0de804b0c91 0x1c5e13d86e70c93 0x13342bb471982fe) (w 0xbb42034577886e 0x982203c419083a 0x1c6e0b58201042a 0x6f2053c0a70871)) (q (w 0x176c22b471d82d6 0x60c1fc83e088af 0x1c7e10082768bb7 0x14f222ac45708a9) (w 0xddc28444578606 0xfc420c472186ea 0x1c960a982228e47 0x19a267c4cf0a7d))) (q (q (w 0xbbe042808d05de 0x170607485c101c1 0x702393c2f10809 0x63436f472982d6) (w 0x190e21e86428e57 0x1b82150c2590541 0x1c9c24240a7814e 0x55c0e046e18906)) (q (w 0x52c36c46fd8dfa 0xb1c20b830a8e4f 0x840e0441785da 0x1cbe377872d8036) (w 0xe02398c221043a 0x1cce199837b05d6 0x18ba388c1830e21 0x1cd623884730596))))) (q (q (q (q (w 0xcbc154862f08e9 0xc4239bc73508b2 0xc32187c30f054e 0x14413c43118556) (w 0x6f239cc2050c0e 0x1340cb473b834a 0x4ec38e873d8382 0xebc209473f82d6)) (q (w 0x10bc1ca44138396 0x120c39984868e83 0x1d0e1db84188e67 0x186e23f861b083d) (w 0xab23a2c33f0441 0xc7421d47478612 0xe761c7839c8e93 0x81421880a903e9))) (q (q (w 0x1d3602681bc8e97 0x88410e80a303e9 0x1d3e15c834683eb 0x1d4601480c301d1) (w 0x1aa23a6c74d0381 0x11d42038471065e 0x1d4e0b781c08d53 0x5023aac3c3080d)) (q (w 0x1bba3abc393029a 0x1bbe13c827b0316 0x124a3acc04900cd 0xab23adc4b100de) (w 0x324392445388a6 0x1d5609d87548e4b 0x29a342c3570d09 0x4b414f40a783de)))) (q (q (q (w 0x1d7e0d284048ebb 0x6000849700e5 0x1ce266845b086d 0xe6a24bc28d08f5) (w 0x8fc14d4761871e 0x1d340d281968ec7 0xb8c16b4765837a 0x1da604180788ecf)) (q (w 0x1dae0aa8149079d 0x18123b6c1550e69 0xf42302c1e503da 0x221e8c3a70cca) (w 0xebc2ab476f818e 0xb9c20447718a92 0xebc2aa43e187c2 0x28408045458a8a))) (q (q (w 0x1dce16780368aab 0x9e23bac0a104f1 0x31410f44c38986 0x1de60f585768eef) (w 0x9da3bdc3ff090d 0x7840a0477d834a 0x1e0619584588eff 0xa6a24cc499094d)) (q (w 0x14c08044a784b2 0x118a3c1c6e704f6 0x63438b4785875e 0x1e2605b84928f0f) (w 0x9da3c5c3030711 0x31c10f478d83d6 0x19b4010821e8f1f 0x1ab4258479183d6)))))) (q (q (q (q (q (w 0xe4c15b83a88f27 0xb1c16284748f2b 0x7ac0f084588f2f 0x1e660f4878e88b3) (w 0x87c11081510efd 0x1e761a283aa8f37 0x190e1b4864308f5 0x1b0e23886c308e9)) (q (w 0xffc3768769053d 0x1c20c82ed07ea 0x97c0ad80cb083a 0x5ac10c80210282) (w 0x11d431383a9040e 0x1bb61db833f068a 0x1da638f871d0281 0x1e7e121824d0281))) (q (q (w 0x8823d0c25f08e5 0x14523d1c24b0292 0x11c23d2c539028a 0xffc0a047a7888a) (w 0x1ea614d825304b2 0x1d32323c6470535 0x1a9a3d5c00902c2 0x191c14d841908d6)) (q (w 0x185c27346478f52 0x45c02280648f53 0x1b438447ad823a 0x1bca3d7c4d90a46) (w 0x1ec60db81b30076 0x102232fc1e70cbd 0x30c00447b385ea 0x1dd400447b58182)))) (q (q (q (w 0x87410f80210e72 0x49a3bac205040e 0x73429947b780da 0x1c0f841cd8a1e) (w 0x9dc10a81bc8a1f 0x95412e81408f73 0x1ef60f584388f77 0x1cea2f2c13f0bc9)) (q (w 0x52c0e047bf82aa 0x134614484d08f83 0x1f0e1a5834f0939 0x1d340e080770ae5) (w 0x7d621081f48f8b 0x8a611882290929 0x6fa118c18b04ed 0x1f2602787c7831e))) (q (q (w 0xfae1a5834f07d5 0xe1a114c2290961 0xeca22fc29508be 0x3dc24443b3828a) (w 0x1f2e03481c081ef 0x12da3e6c2510bf9 0x94c23944b7857a 0xc0c31447cf8892)) (q (w 0x1f4605e84888607 0x9ba3e9c2bd0955 0xda2143c28701da 0x194c1bd47d58632) (w 0x1e4a3ebc3ff090e 0x7437147d985f6 0x1f6e1bb80f08dc7 0xff41e1836108e9))))) (q (q (q (q (w 0x111424247dd84ba 0x16bc17882ac8fbf 0x82c09347e18836 0x6e408f82128fc7) (w 0x3ce07980f68fcb 0x11ea07bc0bb0fa1 0x2cc2c847d186ea 0x1c403784908b23)) (q (w 0x1fa605481f08fcf 0x1f823f5c3f10835 0x3ec32147e1865a 0x1fb607d810506ea) (w 0x106c20e84010ced 0x1d1e18387468cef 0x1d3439746778cee 0x1cbe0aa86f5043a))) (q (q (w 0x1cc23f7c2070905 0xb2c1bd47318e9a 0x1fc62ce87a70fbe 0x11441e682cb08e5) (w 0x5cc20c467f8cfe 0x1fd60e584108fe7 0x10623fbc179037d 0x12940ef46a98d52)) (q (w 0x12961ba855683bf 0x6c23fcc01701cd 0x9ec11081790286 0x49409380eb0166) (w 0x199e0c586668363 0x14323fdc1a504f5 0x50c0d787fd8382 0x26c0ef47ff80d2)))) (q (q (q (w 0x77e1e1841c8137 0xf8a147c499051d 0x89c36b43fb87f6 0x200614684fe8933) (w 0x1232401c3c30d51 0x18c433a4805844e 0x14f41db85388c63 0x201e39083888ceb)) (q (w 0x13721fdc18707f5 0xedc203445788ae 0x1ce639c81409013 0xea2405c16f0441) (w 0x44413c480d877e 0x20461998458901f 0x1392409c075037d 0x13a2364c48b0d92))) (q (q (w 0x702245c48b0bbe 0x95423945df8292 0x17cc0a0425588a2 0x193632682ac902b) (w 0x113c1e0881786f6 0x128a40cc47308ea 0xb74037881b81ee 0xda41b5864b0646)) (q (w 0x48c1c48387057a 0x1d6a40ec0ef06ee 0xc5c19182dd00e2 0xaf41b4836b0c96) (w 0x3bc1bb8389070e 0x6c411285b68eb7 0x1ffc09341b18392 0x9040a0481f8b8e)))))))) (q (q (q (q (q (q (q (w 0x1dd424148218496 0x208e410821e8eeb 0x1a52261c4c304ed 0x8bc26b46958fba) (w 0x17541c344d789c6 0xf1420e45d588ca 0x209631485428fbb 0x209e28a881d09fd)) (q (w 0x1c2433a48298252 0x14b426e81c90606 0x19d638385430a2a 0x13f22d6c3370b59) (w 0x16dc26e47098c96 0x20b622b83889057 0x1b1e36386af04f5 0x7242db87e3036d))) (q (q (w 0x20be146845e8fc7 0x145429687e309b9 0xe023f1c50d0e0e 0x1dec199841b060e) (w 0xa52418c6a707fe 0x20a43f14833845e 0x1fe40af47e38a1a 0x5bc1af8685015a)) (q (w 0x93c2c580c50442 0x4d42398459015b 0x1f8c127877706be 0xe8440c83cc8ff3) (w 0x2b418f83470af6 0x4d40f5822102de 0x1ddc1af80c50b16 0x1f8c12780bf0ff2)))) (q (q (q (w 0xe8418f8346815b 0x39c013815f0d0a 0x11cc110816f0b5a 0xd7c062858b03d6) (w 0x2fc05681290eee 0x1372013c7e3049e 0x6e2056c7070362 0x1e342f581790286)) (q (w 0x2b6056850c8363 0x1f8a0d8c0c50361 0x1df441140ad815a 0x2b6056852c863f) (w 0x15ee27f882f0a85 0x1732342c7210a82 0x121c24180690bea 0x1ddc18f80dd0362))) (q (q (w 0x13fc3ad853f03d6 0x37609480c50a1a 0x1a120d8c77f1045 0x4a43f1802701ba) (w 0x15c2013c52d015a 0xa142088271035a 0x9a40da40ad81f6 0x89411040dd824a)) (q (w 0x1c1c2b841ad8286 0x6dc0d6829884d3 0xc7e1348520835b 0x1f4a2e6c0270a1a) (w 0xe1c193809105c2 0x42c08685590712 0x1c3427f828306ee 0x14842b8807100de))))) (q (q (q (q (w 0x173409480270a1a 0x8940828776804f 0x9c2964091852a 0x42e1db8474804f) (w 0x11e423d82df07dd 0x48c2b581b2821b 0x1b4407b82108507 0x117c2e38289035e)) (q (w 0x842170c06f06ea 0xb741b54327903e 0x4921f7c3730712 0xa2436b847b8da6) (w 0x17360c2827a8ad7 0x1a1600180050201 0x1a2c13d81850281 0x9ec0d181128e1b))) (q (q (w 0x1f4e10281408eff 0x1f8e0018005020d 0xc9a3fcc3c308e9 0xb5240cc541045e) (w 0x17ec1b483e90082 0xd5416f8323060a 0x12f4260807d08f2 0x134433a843d0976)) (q (w 0x894115858b08e6 0x186431482bd0532 0xdd428a835f019a 0x14f2020c50d0a86) (w 0x6840a087130786 0x162c14783ad0332 0xa64112822b044e 0x10423b8255103a)))) (q (q (q (w 0x14541af82670a1a 0xa8c1824041852e 0x186431482bd06aa 0x18c426884c1097a) (w 0x1f5c0a0407d86ea 0x1f42a182550d2a 0x71c29e881d09fe 0x145402081cb0392)) (q (w 0x1061af850d019a 0x1f600480ff0e19 0x11cc0b780170b5a 0x3a407280bf0b16) (w 0x3141278221043e 0x1061af80270082 0x2fe40c80bd08f5 0x15020d0c3bb0839))) (q (q (w 0x7e42ba40418082 0xa5417081af051e 0x71c0e2881d045e 0xd3c1d941af8b8e) (w 0x7e42ea8463041a 0x131436b854303fe 0x2f40d780bf0ad6 0xa5419381cb038e)) (q (w 0x99c117845d0b8e 0x264385828e835f 0x1ec43ad811f033a 0x50c29f82830366) (w 0x8ec3bb822103d6 0x99c14c8225046e 0xa5c3638071018a 0x1b4c1f78304833b)))))) (q (q (q (q (q (w 0x18a436b84bd069e 0x72c14484d10c32 0x20c20e2c1c70392 0x92c34c42838fae) (w 0x17541a482830362 0x6bc28a81c50a86 0x72426e81cb0a7a 0x12142a141b18526)) (q (w 0xdbc1ba843d038b 0x48c04c83690852 0x7ac36984910a7e 0x8dc3bb86d703ae) (w 0x6e211bc295044a 0x3c0dcc0eb0ad2 0x6c40388127024a 0x1c403782368363))) (q (q (w 0x8dc0dc8124846f 0xa5411282210286 0x1454062819d0362 0x104013850d035e) (w 0x6760f588228083 0x5bc00b8701068d 0x11cc11080e90e96 0x5e127858b0eee)) (q (w 0x12340d7c22b0531 0x6c609180f70da2 0xa0413f857100de 0x6e607d85150a1a) (w 0x1f9c14b84990529 0x6e42b885590176 0x10428685210a2a 0x3141af80168373)))) (q (q (q (w 0x9040f28776802f 0x6e400b8540846f 0x2fa00bc041004e 0x171c0d886d700de) (w 0x145407d828104fe 0x1452013c45d0a42 0x9e28680271066 0x2640be82d506d9)) (q (w 0x75c24d87e704e6 0x89411d87770272 0x48c1f7806f0532 0x9fc14080fb01ba) (w 0xfbc3e185d4817f 0x150c05f82930dae 0xa1413f850d01f6 0x10400b80270a42))) (q (q (w 0x148407d8090817f 0x10400b8027017e 0x61c1fa81a8802f 0x1164239402780ba) (w 0x2461ed82768083 0x2fe0b9816b074d 0x1fe206ec69f0339 0xfcc31b417d84ba)) (q (w 0x14ec1f4853c833b 0x145411785408363 0x8ee0b684ac8373 0x160a120c3750a99) (w 0xa0e21a84370152 0xa3e21a87e9086d 0xab2149c0eb04f5 0x5c29642a3878e))))) (q (q (q (q (w 0xb561f38638802f 0x9da170c1d70425 0xb4c1b6430582f2 0x4ac14f432781f2) (w 0x5c286882706ab 0xece12d829a86db 0x14a223dc64b09fd 0x126629185270f0a)) (q (w 0xa7a24dc31d068d 0x15c4295412f825e 0x12ee12b829a895b 0x12f606286630eed) (w 0xdb4260c2470535 0x192c27d4017802e 0x9e42cf810086db 0x15a634d86248a9b))) (q (q (w 0x15ae27583530a81 0x5c2b585d50a81 0x160e12482250356 0x14a22eac7070249) (w 0x15ac1c345fb86a6 0x14b42c1829a8c63 0x18de12186ba8b07 0x18e636681a50cad)) (q (w 0x155a32bc3750a85 0x18c2331c4f706a6 0x1a56331867586ea 0x139a34cc721070d) (w 0x195c1c345fb8bf6 0x115c1c546958d2a 0x6ac00b86948d37 0x14e2124c29b0492)))) (q (q (q (w 0x13ac2a0853d0c16 0x150c0d8847c8d77 0x160c124852c8d8f 0x46419a80ae8493) (w 0x1c3c09141138226 0x1b3607d852a8b07 0x22368c2eb06fd 0x141a36bc0c70192)) (q (w 0xa1e2948557050e 0x15442a985f90a9d 0x153e07d85208a0f 0xebc23347018246) (w 0x1c4e12281408e1f 0x1d6e09d83bb080d 0x9223d8c1910011 0x1ea429442918522))) (q (q (w 0x22c16480368f53 0x5d43b942c9810a 0x1ece0d387b28ee7 0x17320e6c1ab0399) (w 0xefc2b445cd81fe 0x1eae09d87aa8ad3 0xc423e1c6471005 0x6940a043118552)) (q (w 0xa7611f829c8fcf 0x1dc2389c7130535 0x16822fcc4670bf2 0x7a400445a18292) (w 0x1fa60aa83d08ee3 0x141c23385f90a89 0xe6c00882a488cf 0xa960c181be8023))))))) (q (q (q (q (q (q (w 0x13ec26c806d0c95 0x136639e81bc80db 0x15ba283c0750f8d 0x15c0994545847a) (w 0x12c202bc08d0112 0x4a407044d189a2 0xc6c21c45f98156 0x1f1e04c83188e7b)) (q (w 0x1baa3fcc3370235 0x5240de46eb82f2 0x206610284849007 0xc61e2803105a1) (w 0xdfa40ec1370f59 0xa143f6481f8992 0x208e3bc87908fdb 0x1cf2146c28d09f5))) (q (q (w 0x164c0a044fb8896 0x209e0f687488e7b 0x12f2414c5e50441 0xb0415c44bd849e) (w 0x17cc2f38436905f 0x122c28945e788e6 0x145c2d984f88917 0x1d9420d44f98a3a)) (q (w 0x14dc1f483788a27 0xde629984fd0a62 0x1b421f4c0fb06d1 0x2e42ac44fd8622) (w 0x190e08286429063 0x20d615382a906fd 0xa141b780fb0c85 0x12e617584b88c87)))) (q (q (q (w 0xe4c264883786fe 0x190e321852c9073 0x20ee03b81ed0011 0x174c1c882f1103d) (w 0xb0c2f786d0903f 0xfa2368c8390bdf 0x2ec15e834b0632 0x1564314861907de)) (q (w 0x20c14f483d81f6 0x144c0e0837f0622 0xa4428681550972 0x10842a0883d0a2a) (w 0xfa241ec36f04ce 0xe4c26486350626 0x190c368836f107a 0x18641f784b68da3))) (q (q (w 0x75c13980430c52 0xca419985ff0872 0xdbc25c837f0642 0x10e36880fb07a6) (w 0xc8600280a30e9d 0x150a25bc3c30c39 0x28c25440438086 0x1b4612787768953)) (q (w 0x1dde237839f0869 0x137241ec1b108f1 0x20b2181c53d0606 0xdbc1c1829f025a) (w 0x18b42a186430086 0x190e38381b48087 0x13fc18c80990c11 0xe1c1f782bd0646))))) (q (q (q (q (w 0xdbc07d83e90712 0x1efc24143198842 0x504111842f0c13 0x3143d181550fd2) (w 0xfa23dfc017046e 0xe1c1f7834b0f8e 0xdec07d82bb0e02 0x10c210836f0a82)) (q (w 0x1ae218cc31904ce 0xfc432940ab8156 0xbc432c83808ca7 0x12ca2e9c5d30722) (w 0x1ccc20d44b3854e 0x1a241f446b987e2 0x16323f4c5590166 0x1be2254c3430952))) (q (q (w 0x1ddc1a3458d8652 0x12a4222858d0eef 0x1be2254c2670b3a 0x111425483930cb2) (w 0x9242b7853c8953 0x5042c281bd0a1a 0x10dc14182150402 0xdec1e083bd0726)) (q (w 0x8942f982670952 0xc64222846f0b3a 0xfc41da42838086 0x111425985d30bd2) (w 0xdec16087e88953 0x111423782830952 0x10e021836f0632 0x1432141c3210875)))) (q (q (q (w 0x89414d42918522 0x10e31680428633 0x187a254c3390871 0x150a2c6c61303d6) (w 0x5fc0a0462d9002 0x9ec400c1e70fd3 0x148441fc111101e 0x210627e841d0776)) (q (w 0x19e2421c6670d6d 0x17be2f788458972 0x157a423c0430a41 0x7441a5834f05fa) (w 0x18641c482890516 0x145426e845f0b8e 0x9e20e8c52d0a82 0x7422afc27b1002))) (q (q (w 0x62c3b4480186de 0x31c06280090bca 0x55439282230cda 0x20042a1476983d6) (w 0x13f416188470ed2 0x210c393855e89fb 0x1b660ab86d89003 0x3fc07ec0fd0011)) (q (w 0x1b64421c8431093 0xe0c42384fd1097 0x7460e8854289fb 0x13f4426c0170c61) (w 0x3242f544fd86de 0x14407e484f82b2 0x13f207ec78d070a 0xa7a27ec8390bde)))))) (q (q (q (q (q (w 0x13241c9875d1082 0x210602184b906fe 0x214626181e70281 0xa6c08883850b69) (w 0x1d6c00b8851053e 0x13f442088471072 0x160427544fd8706 0x20e2420c5150b6b)) (q (w 0x74227ec4fd0bde 0xdbc29087691096 0x1da61a185ea8bdf 0x17bc41cc36f1099) (w 0x70a2f7c0430706 0xea400d83bf0fd2 0x210c15b8157068e 0x6c41eb47e98d4a))) (q (q (w 0xda2425c5430a76 0x10cc13c885181d6 0x1fa61b787e90626 0xefc0a0817f0351) (w 0x214e42181570f2a 0x214a406c14d1019 0xce417882f30d4a 0x1fa629087e90cf2)) (q (w 0x14843f486fd1085 0x17be1c185ef0086 0x14f428a863f09d5 0x214e07e87e98a5a) (w 0x1fa2321c1cd0c85 0x5c2868853109e 0x13f41c185ef0a42 0x17340a045ef8086)))) (q (q (q (w 0x446088829e8b9b 0x1d74181c3030a85 0x17be27e83830bde 0x7440948077010d) (w 0x210c1c988230c62 0x10c1c1852106de 0x13241bf82f305d6 0xdbc42685ef0726)) (q (w 0x74612b85fc810f 0xda4075855f0c62 0x1e943f2851484af 0x9ec13c817903ae) (w 0x1634286836901d6 0xdbc290808704ae 0x18d418983830086 0x21e2f783930992))) (q (q (w 0x14e41d88443070d 0xdbc2a181b10a7a 0xb6c043845d0842 0x17bc1c984c906fe) (w 0x1604273408789fa 0xbc417285a28363 0xbae31e820e84af 0x20e44238787010d)) (q (w 0xec6407829e85e7 0x110e19483330f79 0x6ca264c0eb0ba9 0x6ce29e87a50396) (w 0x20fc0a086490efd 0x1a9421c85f303de 0x19e419483350666 0xcd60c6825706fe))))) (q (q (q (q (w 0xccc35285f30f41 0x211441b84fd8652 0x14841c18335002e 0xcd6021808705e6) (w 0xdfc33c83330bd1 0x6cc296458d906a 0x95c1f1850d02f2 0xcd42c682f105ca)) (q (w 0x207c17980430a42 0x44433541b3810e 0xccc3528814866b 0xcce25c837f0652) (w 0xcd419983630fc1 0x50440782a08667 0xd242f484490e82 0xb941ef83fb070e))) (q (q (w 0x211c199858d05e2 0xbcc1c1836f0366 0x6ce043881f106a 0x1e7c3c887990f61) (w 0xbc417283e307f6 0xbcc423844306fe 0x1f52043c1b3010e 0xaf40d9c34b0176)) (q (w 0xe241c3812307de 0x150427f80ef0543 0x15ca179c36f0842 0xbcc28a43338e9a) (w 0x20041e2845685e7 0xbe407582d10abe 0xe24150835d0056 0x10842a085150c62)))) (q (q (q (w 0x21c1bd8843056a 0x21341b7884705e6 0x10c42a6402b86de 0xf6c3f742a1863a) (w 0xcb427e42f38cbe 0x502196c4450df2 0x5c2f983358e32 0x211c196835f04aa)) (q (w 0xcb6043802b088a 0xca43bb86850195 0x1b9c25986f90bd2 0x94c12d87e704f6) (w 0xbc433c859d0be6 0x211c19686470906 0x96e043802b088a 0xe4c2f38717002d))) (q (q (w 0x11bc1de83c10ebe 0x502194c4450cf2 0xfe41ed832d8e3e 0x1fc42f883290d56) (w 0xca61bd844506fa 0x94c3f3811104f5 0xdec3f885f10652 0xac222825b076a)) (q (w 0x1e32015c087108e 0x1912088c38500a2 0x31c080425383d6 0x1dd408886b704a6) (w 0xe04178884f0f7e 0x44408042538886 0x94c1c98827070a 0x110c04383810972))))))))) (q (q (q (q (q (q (q (q (w 0x1792129c02b108e 0x1c943c88195002e 0x94c07e878d0222 0x94e015884703d6) (w 0x1b5c2f5814f0bc1 0xf8c3ba81910282 0xe0417882e504ae 0xac34f84430ba6)) (q (w 0xbcc1324257810e 0x1e442f580dd029e 0x95c07e878d0192 0xac0438253108e) (w 0x37426087a881bb 0x10e1b780430056 0xe4c1d18365068d 0x31c4138683048e))) (q (q (w 0x12cc2a682a10f32 0xec422181eb0df2 0x10c0f5808701ba 0xa7438940c78056) (w 0x31c34f8257101e 0xac06e804303d6 0x213c08880088087 0x31e22287bd063a)) (q (w 0x1a7c3cf833b0b39 0x7ac3de80c70726 0x10c42384450e0a 0x1502015c0870056) (w 0x1c943b74043899e 0x1ebc28840878446 0x3760a28212818f 0x58207ec4470be5)))) (q (q (q (w 0x1b8c0df401d803a 0xf6c38e4111837a 0xd341a884b084a7 0x78e0f1878e84af) (w 0x96e044805d0265 0x124a14ec2e30615 0x1af435442a1816a 0xf0c12684b70832)) (q (w 0x59437942f18276 0x6d404a803f001e 0x7ec0938125036e 0xfe12d808c801f) (w 0x3e14c800f052d 0x2d406780930245 0x24e02f855c811b 0xcc410180d9015d))) (q (q (w 0x9e4023811b0232 0x25607f800704f6 0x59617f82fb0939 0x87a0dac78307c5) (w 0xd840be41b7849a 0x7ee17282d682fb 0x107a101c6c90915 0x1a5c1cb425b8d82)) (q (w 0xb5e1e185a70c4a 0x504172c3ff0e85 0xb5e313845105ae 0x18ea179c3f10e65) (w 0x502171c3df05c6 0xca625b86370d4e 0x1c4433b882b0a19 0x1f5c25784fe8677))))) (q (q (q (q (w 0x75c235862086c3 0x13743a3842704b6 0xcec29d838f0b6e 0x1c6428683ff090e) (w 0xe5429f83610a42 0xca421e844f088a 0x12dc31b81410a72 0xffc25c848684b7)) (q (w 0xdbc12b83868677 0x8e424a83ff090e 0x18dc0a08199046a 0x113c15682db096e) (w 0x96c11284750782 0x8d616b852d0652 0x11d41e0833b0559 0x50411a84eb049e))) (q (q (w 0xca422784b70c6e 0x8941758398846b 0xc4c2378473075a 0x774213842b087a) (w 0xb5c11a85150a72 0xb6e1b7861a84b7 0x121c1f3830507ad 0x109c0eb825b0a42)) (q (w 0xb6a175c53f087a 0x114438c81410786 0x11d42c8834685b7 0xe6c1ce83ad055e) (w 0x14e416d850d0f4a 0x1094189825b0a42 0x8d428a82d7087a 0x120a157c2eb0a7e)))) (q (q (q (w 0x1e9428687170dd6 0xabc23783ad0736 0x14e429f825b0a42 0x1eea12dc2d7046a) (w 0x167422285e70d4e 0xe3c12d4235846a 0xf4c1c982350a7e 0x121a11ac2d70a72)) (q (w 0x17241ef805503f6 0x8d429d805587e2 0x7ec1da839483f7 0xb5c11a853b07e2) (w 0x9340a4873083f7 0x6e60dc852c846b 0x145212dc3e90a41 0x740de42af83ba))) (q (q (w 0x25c247401d837e 0xa54106821103f2 0x25e14c81d3039e 0x48c07584c70425) (w 0xb6e303848285af 0x12aa175c7470839 0x17fc04c8323007a 0x49400683ef01e2)) (q (w 0xe1c15e80ed0246 0x5ec2de40998712 0x494138803b001a 0x7f42de40ed8246) (w 0x33c0b4800b033e 0x49c0688299011a 0x236142847c8017 0xa52067c3910dbd)))))) (q (q (q (q (q (w 0x49c09180390016 0x5fc13b400b8a66 0x14cc11e800a8073 0x34603481268017) (w 0x3c6294822f0a3d 0x1ee20b4c1dd04e5 0x12320bdc29b02fe 0x47c07b826f04fe)) (q (w 0x83c079880481ef 0x3ce2dd80f70246 0x206073808101c9 0x1bba07bc105043d) (w 0x102082c04b0036 0x1b0c1e682a90596 0x49a020c1e103d6 0x7f6034819f8166))) (q (q (w 0x1d62137c5b105c5 0x3243b8427185d2 0xa1619f84728193 0xb2e09d868d0e19) (w 0xcc1fe8307083d 0x5dc16680d50bc6 0x5041e184b708e2 0x86c05981e10596)) (q (w 0xce10b80c90006 0x61405982930245 0xcc36183c30282 0x32410b81eb03c2) (w 0x141438185028067 0x3bc28040d581de 0x116206ac12301aa 0x70a149c8110ff2)))) (q (q (q (w 0x414064818b0436 0x2ba082c50d0192 0xf1c1bd811b002e 0xdf404a41c388ea) (w 0x1b8422781c30cf2 0x1c3413d813b008e 0x35204ac66901fe 0x100c0a081c38d26)) (q (w 0x2cc0f081eb03ae 0xb2e10b8473087a 0xb2c15683bd01a9 0x113c21e80b303ae) (w 0x25419f847508e6 0xcc08281ab03c2 0x85c0f581e90192 0xfdc15181408597))) (q (q (w 0x11d424382cb09aa 0x78419f8473089e 0x6440da42a3842e 0x11cc21e81c2836b) (w 0x70c0d481408387 0x2cc0eb827b008a 0xcfc239847f036a 0x4140d580950546)) (q (w 0x7a40f082170066 0x49a04ac1eb0192 0x5d415685f50e0e 0x13413a870d078e) (w 0x11d422782a3012a 0x324059833f08e6 0x11ca026c105042e 0x85c1b788110c56))))) (q (q (q (q (w 0xcc40574095809a 0x46c08c847301b2 0x3660f081e90526 0x3fc06c804704f5) (w 0x85c02680c9012a 0x11cc21e80d4812b 0x75c1df8095067e 0x78410b86c30166)) (q (w 0xa5a04ac1eb009a 0x1e7206ac52d0c5a 0x7ac04a8041072e 0x13410b80330436) (w 0xfc3838120812b 0x50400b87730536 0x3660d580b3077e 0xa6c04481cd01a9))) (q (q (w 0x105c06c804102ea 0x12c029804507c6 0x644334827b01d6 0x7ac02686c3012a) (w 0x85c064800303c2 0xa72019c033020a 0x171413d4041858e 0x164164404d8322)) (q (w 0x5ec0a040538006 0xf5a02cc245047e 0x1641484095871e 0xac22a40598536) (w 0x32624184870ec6 0x3562eb87630281 0x1a406cc5710a41 0x3540d281bf01ff)))) (q (q (q (w 0x1cc2064c0590192 0x1d8c0a08149048a 0x13042fd40d58a1a 0xe4c2bb410580b2) (w 0x6fc0aa82150306 0x4141c341218382 0x1434064852b06ea 0x1984277405980b2)) (q (w 0xd4c285837509e6 0x4843b584670cc6 0x6940c18225048e 0x7040df829b02aa) (w 0x15c2064c0c90a82 0x326064810580d2 0x162090c3750959 0x6ac28680d50192))) (q (q (w 0x182c27340598ce2 0x35605980f68193 0x155202cc0590521 0x136207bc5950462) (w 0x48a0bdc1410292 0xe8431740d581aa 0x8740198220836b 0x70e0a7824d0067)) (q (w 0x14a0f0c64703f5 0x9643e140538276 0x7ee1af84bc83d3 0xc2054c0a90641) (w 0xfd42bf40318552 0x4ec0f442318306 0x8fe121867e83d3 0x1772018c3090061))))))) (q (q (q (q (q (q (w 0xa9c1e4424586ea 0xa461a28220848f 0x14a0dac2c10369 0x4dc08b42938096) (w 0xa8e2b8836c853b 0x502163c04f0b9d 0x13c0df42cb9032 0xb1e163872a859b)) (q (w 0xc160a083bb0db9 0xf8a129c2530831 0x60c118841b0ece 0x13ec156423187ea) (w 0x1d943a683fd0ae6 0x10643ad82b3056e 0xc1e1dd85a9029a 0x106a190c4090c75))) (q (q (w 0x150a194c3f305c6 0x10d421e86590c2a 0xaac31d83e70636 0xd1c05985828557) (w 0x13dc2e1851c8663 0x8c0e0433b8aae 0x30c1a38023803e 0xd8e0c5871686c3)) (q (w 0x2a400b83610012 0x18c41ba833a86fb 0x132c378837d0677 0x196418d8435087a) (w 0x196c15484cd0152 0x14dc11e846486fb 0x12941ba84f70cc6 0x8c15c437f8c62)))) (q (q (q (w 0xdfc00b80c5068e 0x196c154837d00b2 0xc6c21a843d0996 0x1d3400440238cb2) (w 0x5c37e882702aa 0x5cc130437d8046 0xe9c0e080790102 0x14ac04c85088103)) (q (w 0x117c2d5828c84c3 0x1c84143852d04c2 0x39c07280350252 0x28c040814d0e36) (w 0x1bf41be86f1000e 0x75c32d82a9002e 0x10d419b84cb099a 0xd601186590636))) (q (q (w 0x10d421e84cb0675 0x40c022811c8103 0x132c34a4045820e 0x13fa01ac0350cb2) (w 0x150c2868249092e 0x139c11e85288207 0x16432c808084c3 0x20b2040c31b006a)) (q (w 0x6fc1d087e70832 0x5c09780790382 0x4be1aa87210276 0x4bc0a081970dc9) (w 0x28c1a38081002e 0x1643788005000e 0x133432c865b006a 0xd601182ab0636))))) (q (q (q (q (w 0x8c37e83630ae5 0xd1a011c4cd006a 0x20615b83ab0042 0x7ac01180170675) (w 0x132c21a843d006a 0x8e18d8659099a 0xeac37b814d0669 0x7ac01186350682)) (q (w 0x4be0a68332806b 0x1dec1fe86b10281 0xacc35a8346851b 0xac24282ad0862) (w 0x145411984648557 0xc6e275854106a6 0x158c1a08435087a 0x7ac06582ab054e))) (q (q (w 0xa34156433783de 0x8c01583370772 0x11a41a34035806a 0x1c6437b428d886a) (w 0xcde0f585690282 0x9ec07582930ba9 0xa6c099850d030a 0x6161d0846b093e)) (q (w 0x10d40c287190ce5 0x15cc2e683370682 0x7ac01a85690282 0x50438c8016806b) (w 0xd400b812f006a 0x50c05c82e0806b 0x13ac0f585150756 0xd437e8017056e)))) (q (q (q (w 0x4be3858542806b 0x4ba0c2c77d090d 0xc4c13c829381d6 0x50401581850876) (w 0xd041d283ab02de 0x4ba01ac0350876 0x10ec189854f0b4a 0x5c13242e1806a)) (q (w 0xcde02c8595043e 0x118c1b983710451 0xaec28a854104b6 0x1bfc1564229875a) (w 0x5bc0a081990452 0xc4c1a083ab074a 0xe941d5816f066e 0xb8403983430682))) (q (q (w 0xac21d8437087a 0x1b20ccc0350046 0x22409b406d84d2 0x8a608d811d0096) (w 0xa1c316872108bd 0x69c20b85430452 0x143412480170056 0x15ec143426980b2)) (q (w 0xa1e28682490e42 0x9a408d80510351 0x11cc143805b0056 0x8c05787730672) (w 0x5040ac82150012 0x55400b874b02a2 0xe9418e81f10756 0xd40cc81d70682)))))) (q (q (q (q (q (w 0xd4015874b090a 0x86c15540518332 0x4ec1ff840307a2 0x9a60158445090e) (w 0xe9c1d5846b0521 0xcf41d08474850f 0xb8614683a48523 0xa1c10d82150522)) (q (w 0x1e741104287886a 0x9a40a080bf02a2 0x664011828708b6 0xc6a134c051086a) (w 0x10f40a0817501ce 0xab437f83a7088a 0x1bfc0a042878cca 0xab419e828702e6))) (q (q (w 0xac33283a70756 0x1bc4051809f0046 0x10d40cc803504d2 0xee4326428780a2) (w 0x53400b831a866f 0x50437f82aa8637 0x111414383370636 0x10d421e80230056)) (q (w 0x14413486f10146 0xa8a143c199006a 0x1fc0d442ab80d2 0x149a03fc0790376) (w 0x9b42958525048a 0x5e431185208353 0xaaa03fc07f037e 0x1f9c0d381bf0236)))) (q (q (q (w 0xac12f829f00fe 0x16ac14a407f82b6 0x46a0ddc52106f2 0x19f40dd806380c6) (w 0x1fe112802b00fe 0x1062122c183019d 0xa44122807f0802 0x1fe19e815b0742)) (q (w 0x6a41b685ab0e11 0x20c0bc829f022a 0x1e403082f7037a 0xac39d81c100d2) (w 0x16cc27f406185b2 0x148407d853b0a86 0xac030850d00c6 0xdc01f864280c3))) (q (q (w 0x5c286807b0536 0x33c122804102f2 0xedc23580610c72 0xab4170807f074e) (w 0x18d42b486510282 0x159c04f80a3050e 0x9a43788005000e 0x6640eb8051086a)) (q (w 0x31a01ac023006a 0x15c0e687070ae2 0xa6c36f804d009e 0x1e5c167863b0fce) (w 0x5c09d83cd054e 0xbd41ef403f8a1a 0x23c2dc827100ce 0x5d40bc81330c86))))) (q (q (q (q (w 0x9bc28680170536 0x11ac01f814107c2 0x18ea020c0350d42 0x224028c05f0f66) (w 0x10442080690e0e 0xfc137814102ea 0x11ac01a80170a1a 0x20c4278403f8d42)) (q (w 0x72020c5190a4e 0x2c202bc1410306 0xc0a02fc5ad0e92 0x39c074805f0252) (w 0x1a8401188410f6a 0x5d43a9874d00d2 0x11ac01f805702de 0xfe350803508d2))) (q (q (w 0x18617a82e907bd 0x18403480890d35 0x19e4173818304de 0x15a03fc4750692) (w 0x15e40e040838e52 0x11d42c5807f06b6 0x1a6a03fc0690106 0x162c42040838692)) (q (w 0x31e18e8282811f 0x15c047825d1081 0x210203fc03500fe 0x18413781710e2a) (w 0x64a047c13b0642 0x46c34c40cf8a1e 0x33c0f78275015e 0x11d41a483390876)))) (q (q (q (w 0xf841908061011e 0x5c011802b0276 0x96a047c07f0a1a 0x1bc408d83130e42) (w 0x143f180cf815e 0x3a600b80230056 0x240448083018d 0xa9c074807b006e)) (q (w 0x68c0d282e30c76 0x5c01a81870312 0x12406740378282 0xf94003804d0b8a) (w 0x5c04780370dbe 0x8c015803f00fe 0xfe3908630806f 0x2bc19080610236))) (q (q (w 0x1b7c00b818704ea 0xa3c18e804d058e 0xdc039845b0c6a 0x50201bc0230056) (w 0x2430f81870386 0x1340f586130dbe 0x4cc045864280e7 0x1842e2804f0236)) (q (w 0xac13783210326 0x5c05780590a1a 0xd401b882700e6 0x190a030c1790046) (w 0x18ec09982a70c1a 0x694083811b05c6 0x18409d81890346 0x164286802b02f2)))))))) (q (q (q (q (q (q (q (w 0x209c0398017015e 0x1860118035006e 0x46c09982c9063d 0xc2e2804f0092) (w 0xf8436f83e50276 0x1434057807300c2 0xd4011802b002e 0x13e01b8059104e)) (q (w 0x1a42ef82a50281 0x13c16380370546 0x1ce2e2810680c3 0x45c09b80510235) (w 0x8c01580af00c2 0x13c163882700e6 0x1b7a028c03700b2 0x504030c183059a))) (q (q (w 0x13c02880c50f46 0x1eb44034037806e 0xc4168813705f2 0xab433c802d056a) (w 0xac00280af03d2 0x5041e18023002e 0xdc194863b07ea 0xc740f7843a805b)) (q (w 0x240168694809f 0xfd436f8193009e 0xdc00b83290c76 0x14640e806c805b) (w 0xce41a081e90062 0xac14786f108b6 0x143431d83f50282 0x2bc01b8329055a)))) (q (q (q (w 0x64400b8023000e 0xc40364073805a 0x1872036c3390682 0x46c03686350cf2) (w 0x644023807300db 0x2bc2e2850d0056 0xab41e28017000e 0xfd40a08023005a)) (q (w 0x11e01b83290c76 0x143401585ed00d9 0x5c00380af0b8a 0x50401182ad078a) (w 0xdc194863b07ea 0xb402383e50092 0xc43838840808f 0x5c28683390682))) (q (q (w 0xfd40a08023055a 0x11c01b83290c76 0x19e42be83468093 0x11c06580490c6a) (w 0xc00382ad078a 0xd40118017005a 0xca431d83f50282 0x44c403402d806e)) (q (w 0x19409b80050fc6 0x1d1c0c781c100f2 0x77c38e816b05f2 0x16bc0be81e908ea) (w 0xa3c156845b078a 0x50401682c70046 0xdc194863b07ea 0x1cc41258694808f))))) (q (q (q (q (w 0xb4023814905e2 0xca431d83f50282 0x5cc405402d806e 0x1d5431a8343080e) (w 0x2cc38040378276 0x1263368221008f 0x92429080ad0a85 0x1de40bd80658a1a)) (q (w 0x14f2036c13b049a 0x1ce29085430fea 0x178203dc50d0492 0x52403d85f70686) (w 0xb401b8035029e 0x1da42fb40378046 0x10ec10b804880f7 0x1fe01b80498686))) (q (q (w 0xdc03f806d0441 0xafc1144037805a 0x1b600482b900b6 0x1f8c15a80630559) (w 0x16401a802b00da 0x644138023015e 0x93c0dd8347006e 0x10d431a814108da)) (q (w 0xdc02c802d0046 0x66110822500f6 0x1a403b829d0545 0x1d340e08009020e) (w 0x2bc03280590056 0x8844138023049e 0xb442b2406380f6 0x65c0d18013061e)))) (q (q (q (w 0x1d9416c800900ee 0x5c3a681c1037a 0xd0403182650796 0x8c01580190672) (w 0x209c02c802d006a 0x4e110807b006e 0x9941e78765002d 0x18e08d82a28033)) (q (w 0x6f408380690346 0x45a032c74d0382 0x4dc38382a3008a 0x2bc032850d0cee) (w 0x4c0a08019049e 0xb401a80230056 0x1ec01b8059104e 0x12c08340138442))) (q (q (w 0x4dc08381168033 0x4a025c05d00b6 0xd0c21d40138092 0x164c00440498436) (w 0x10f4081805b82a6 0xdc41384370282 0xa8c03487210026 0x1d2c239863080cb)) (q (w 0x1b610a87210672 0x924383867700e5 0x18d40a0805b0a1a 0xa8c034806500da) (w 0x4c01b88270046 0xb3c218874e80b7 0x7ec368835f0b16 0xd4011845b049e)))))) (q (q (q (q (q (w 0x4c00b81530092 0x4d4301881280cb 0x2410a833901ca 0x54c0328437086a) (w 0x8c058805b002e 0x12401b882700b2 0xdd412d405b8026 0x18140df8069095a)) (q (w 0xdc21b84350626 0x196009801702a6 0x162c218882f068d 0x116c12786d106be) (w 0x8c00b815300ca 0x1260098049006a 0x6fc08d8181020d 0x1b603a800880cb))) (q (q (w 0x4dc036804b00c9 0x1640258153023a 0x57c3f1811a80cb 0xac0a0804b00ca) (w 0x4c01b8059006a 0x8c02480af00b6 0xc4c1494013904e 0x4e00985f7070a)) (q (w 0x1bc4189854f025d 0x58438c8037800a 0xd4009813b02ba 0xde00980368093) (w 0x12e024874d002d 0x704025803700f1 0x13ba01bc049002e 0x12e02084f707da)))) (q (q (q (w 0x1eac3da831d0519 0xdc0e0807500ee 0xf34160804b002e 0x12409d802d006a) (w 0x8c009828f08b6 0x1c1c3fe4037875a 0xe24090804b80d2 0x12401b805b8cee)) (q (w 0x8c009828f08b6 0x1960908388806f 0xfb429588310a39 0x16c02083890482) (w 0x1240168037019a 0x8c009828f08b6 0x159c00c4037875a 0x1a403987fc80b7))) (q (q (w 0x1d629083790546 0x1d433b804b0545 0xa3c22d8049005a 0x13aa03ac0230026) (w 0x143427c807b9062 0x148407d80690382 0xb403a83b30546 0x4c147845b0092)) (q (w 0x12c42040758046 0x116c1d980750eba 0x1240118013051e 0x1400380788097) (w 0x4dc08b80af000b 0x46c04f843a800f 0x17403b806d063a 0x115a036c05b0056))))) (q (q (q (q (w 0x162c01b82f90a26 0x68c08c811b01ae 0x16c0368007037a 0x124016802b0382) (w 0x8c009828f08b6 0x1d22003c04b00ea 0x11201bc0af013e 0xac09b81170ace)) (q (w 0x5c01b804b00ea 0x4ba022c023000e 0x159c37880498626 0x17408d801301d6) (w 0x1c00b8037008a 0x1e011802b00ea 0x1e9427580b905ad 0x9ec0bf850d0a2a))) (q (q (w 0x1160038013006a 0x12e27886a30a31 0x145402dc6a309d5 0x4c02280eb00bb) (w 0x5c0bf801c808b 0xd409d8007008a 0x3e440d40078026 0x150409281270696)) (q (w 0x18640e0875500d2 0x1374314830105fa 0xc0c28a81410a86 0x1c009802d008b) (w 0x1dc004406d802e 0x5c03ac1c10e9a 0x26a036c04f00da 0x48c109821103ee)))) (q (q (q (w 0x1bc03884eb0172 0x14e40a284210b6a 0x1d4286851500ff 0x4c036804f04ce) (w 0x1142864075806a 0xd403a851500fe 0x99c0038013005a 0x5ac14d404580da)) (q (w 0xbfc19284d080db 0x20f4363852d05f6 0x195c1c483870a86 0x5bc203806d0a7a) (w 0xb4022814102c6 0xdd43274045800e 0x150c1ba883c80db 0x1d43aa814080eb))) (q (q (w 0x114147843d08b6 0x8c0168013000e 0x4441758004800f 0x15d42964013837e) (w 0x5e40de829b0286 0x34079402d84e6 0x15642b880ed0502 0xc9c27f85fd0a5a)) (q (w 0x76c21d83130fb6 0x1cfc01681d703b2 0x15042e184eb002e 0x58c28a854f0a42) (w 0xa3c22281410a76 0x1c015877b000e 0xffc24083ce805b 0x1c01a802b0276))))))) (q (q (q (q (q (q (w 0xab43a387dc808b 0x164015805080ff 0xff40a0807f002e 0x5c2868037090e) (w 0x1c011802b02f6 0xac2e8802d008a 0xac242402d800e 0x3143d14045800e)) (q (w 0x5b40444051802e 0x89403487070442 0x14f2045c299035a 0x1434124808b0396) (w 0xbd4023813b02f6 0xac243840505da 0x22e09d802d000e 0xa8c09980850e0d))) (q (q (w 0x8ec01b87e30236 0x6fc00b850d02be 0x1f9c02c80350046 0xac0a08487034e) (w 0x20a2042c0070116 0x3fc0df8085002e 0x50424387e700b2 0x1c045802b0fbe)) (q (w 0x136c2314085808e 0x20c427a408b88ca 0x1264020808b0a36 0x3c428840418406) (w 0x14cc1178550811f 0x1e142a0409b8a32 0x2be29e80ad8a72 0x111401a843d0372)))) (q (q (q (w 0xb40038085051e 0x2c418c80ae8163 0xa3c21e8445006a 0xb6003802d010a) (w 0x13fc042c3770131 0x2b411281b90bfa 0x14f42a084610ad6 0x10f401a85390a42)) (q (w 0x104c29e4099851e 0x1a42ef850d0492 0x17ec38740ad8ae2 0x2b4293851f04c2) (w 0x8f430540ad80b2 0x15040568538815f 0xf9c1fc814100a2 0x26434880550c76))) (q (q (w 0xb402a80350056 0x1c01686ab000e 0x1c01587de805b 0x14d431f84f48133) (w 0x9f2056c51b0aa2 0x1dc09a40b18c92 0x52c014802501c6 0x17c058818b0012)) (q (w 0xd0c016804f0046 0x5c02284310682 0x9403481248163 0x52c01480eb018f) (w 0xd0c058884304f2 0x10c401680170682 0x7442a640b1808a 0x10c4016804f0162))))) (q (q (q (q (w 0x13c2a640b1808a 0x182c29940cd805a 0x33e297853509d2 0x80c025808b0a81) (w 0xab4018881c8097 0x12c018c13b07fa 0x12e13c80eb090e 0x31a045c2330c15)) (q (w 0x12c14d816b02e2 0x9e42cf80eb0012 0xac0588037019a 0x13c00380350046) (w 0xd041a18099005a 0x12e0228431087a 0x10c402585610bd5 0x1160168343008a))) (q (q (w 0xff43a382bf0619 0xcca025c419083a 0x10ec016801706c2 0xa9c02684048163) (w 0x1aea026c0030572 0x89404c80350162 0x2c600380230096 0x26411280350d75)) (q (w 0x1d1c264827a818f 0x31c02a841d032a 0x8c061872d0a1a 0x2c41a38007005a) (w 0x31e016804f0012 0xc24f80170195 0x5cc0588347018e 0x17dc09d804f02d6)))) (q (q (q (w 0xb2058c02d008a 0xd8c063c43b0ae6 0xb402280170186 0xc412384048187) (w 0x4ec0ca827b0aaa 0x146435f84f08063 0xc402a80cf0ade 0x5dc101850d090e)) (q (w 0x1c015829b0382 0xd404c843b03ae 0x8c01b83450162 0x5400d80210006) (w 0x1142fb80c30196 0x1f02001c02d009e 0x4ec0268573003e 0xf140254015890e))) (q (q (w 0x121c00a83fd055a 0x10ec00380158056 0xc1a38035005a 0x139200dc023008a) (w 0x146a010c4ed0bb2 0x80c01086bf0b7e 0x6c286829b0043 0x10d421e843b03ae)) (q (w 0xd404c802d0bee 0x5200dc0450162 0xd1c00d8017006a 0xb4022843b0006) (w 0x402001c023000e 0xce4063401586c6 0xc623285408037 0x1dc09a80e1044a)))))) (q (q (q (w 0x6c014814b004a 0x10f419e833f0692 0x8c21a805f0132 0xce400a827b0316) (w 0x56016804f0006 0x5dc13a80db0235 0xff417a83c90e2e 0x6c014814b0aba)) (q (w 0xd7425d80150cce 0xce421d8099006a 0xac00384870006 0x16bc2024015805a) (w 0xb1c00a8365054e 0x4ec04c802d0046 0xac00384870006 0x80c23280ac802b))) (q (w 0x37200dc50d002e 0x146c2a384f50172 0x6c14d822508ca 0x10f40eb83490b5e) (w 0xd401685f7086a 0xd9419c843b0a1a 0x2640118015002e 0x38006)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1697181528371671154694),(1,133605830852777),(2,9866182799),(3,138554774405300),(5,72542633271599188418961430),(7,35737349513230),(8,31435871780658490781532231),(9,72846267088918502475907219),(11,1425561),(12,102264984453263),(14,1035927981598785704),(16,614087779804545920534829219887),(19,8892389092256384262289),(21,1990877),(22,133605830901940),(24,136347227193400),(25,1121499123901980838),(26,133606166773940),(28,102816284008621),(31,138555109376152),(32,614090803521092561402093305972),(33,138555110080629),(35,1523863),(36,16913162266),(40,12282306713),(41,6383294109016499798155),(42,139104396075234),(43,8671005642625423630504),(44,1581239),(45,10200997914),(46,12215058458),(48,129207784300717),(49,8117405146635222220814),(50,138550948003854),(54,68727262290027),(57,1135039059975479343),(58,138554573144180),(61,10201030711),(62,6899906534668695126150),(63,1085484072120426641),(64,1040455773233758343),(65,16107905168),(66,483357),(67,824256600089084042),(69,544997684231462937),(70,563009333223759931),(71,9150449853955188408377),(72,1067482319538315442),(73,977367441071022221),(74,517973337956999210),(75,34458555115943455212625958),(76,136905506963636),(77,9150666030035837517881),(78,990879889489027212),(83,134156727574675),(84,1035946674974253203),(85,7969714102104837218440),(87,544997684231544857),(95,127008761127081),(100,56220658967276348559015992),(103,74962256289195867029110840),(104,1171478),(106,828762940777127962),(108,1523726),(121,160950038792278780000107315206),(123,69822365989285002300588187),(126,1121529912375287977),(130,1171515),(133,1121528813870317752),(134,309520072802661997625461055560),(136,1049465169229766826),(156,222104838832168),(178,222658688614481),(179,108807751488354105707528262),(180,517946396431958042),(189,8633913996644156039340),(194,1139531664554606765),(206,132506923409553),(207,1237006),(208,132506654998697),(215,35737819283497),(216,837753097467387918),(217,2454453840179386901895043514318871),(218,131957033328807),(219,1121496924475957398),(220,136352328237113),(226,16376365180),(239,136905372598441),(240,139104932995288),(241,101167352160403),(244,136905372475561),(249,1103514961828012178),(250,6863017558368784269427),(254,1237135),(257,1116998272919207993),(280,132506923163821),(282,136901480013993),(283,133602945179801),(287,76473745650164369345388712),(292,12281446447),(297,72846451646455971801587881),(298,1139547609419391129),(299,224306345377817),(301,12483002450),(304,9150422813657874776121),(322,136905573728407),(336,1841985993033465862),(337,12483526670),(341,12483526799),(343,100063276130355),(353,136905372786896),(355,129207784399023),(357,1139531664017686696),(362,16174129233),(365,1139540460647653546),(370,1139547611097522349),(375,51989713904173907562283144),(377,1139543212648177864),(386,8892371099298821431468),(387,8966203115991402406057),(392,14295900304),(396,1581113),(406,842274846687969448),(408,972892981522022556),(410,102816418226344),(426,12953297049),(445,139103053611165),(473,16711688345),(476,132506655146185),(488,9150666051479267508390),(501,37783396483989686670753832),(503,630810),(519,544997683224911928),(520,68723839295536),(522,563012083009585200),(553,1139545409590984885),(554,1117027414004564148),(555,16107307089),(573,1277966),(576,1139547611231781084),(580,213856219643910),(582,213308745809960),(584,222652312666118),(585,224851335921670),(589,1094493469995614355),(591,102816082608267),(593,213310893555784),(594,138555109081181),(595,16711688361),(596,134156727820466),(597,3099395317538511470598),(600,224306009833544),(605,12953395353),(607,563016481593196636),(609,1053945129088696492),(611,12550619187),(619,9150404794861318774800),(643,129204361502859),(645,1117024659184681049),(674,544997681681260569),(678,102816283852946),(679,1523739),(684,483350),(685,12550815771),(686,14564294809),(693,16644243545),(694,76473524293741835720483018),(695,62126769504303),(696,483342),(697,1094477525801844870),(698,544971292731129894),(702,1085495068981780614),(704,3691192334),(705,12483526678),(706,139104596893867),(707,68723839295544),(708,1044962122311065775),(709,136904768422041),(711,127005875364010),(714,1040432131183337622),(715,136905573728409),(716,9187573024583421583511),(717,6899915550115495256198),(720,1058448729051619497),(736,455616342022563348727372857480),(739,66524816007216),(740,1139543212648317098),(741,96218408665131),(743,129205167054990),(744,16980344949),(749,1139539913509036205),(750,563012083009683516),(751,100617059377294),(754,1116998273120706712),(757,1094477526070509718),(760,136905573867689),(761,136905573990569),(764,55616380669045303061651592),(766,106115221397657),(768,16174940265),(771,134702725243050),(772,9335151506611986882733),(775,8389214234),(776,3911052058430999183366),(779,8120926233),(780,1024088),(787,1121530463808970968),(788,1024080),(789,1777756),(790,138548934615101),(792,16644243548),(793,1121529911972389045),(800,76171477315273469722001586),(804,96218677207186),(805,237582),(807,563013732679901276),(809,139104396075209),(810,824258249557745814),(811,2064477),(814,1139531660124684344),(817,1135043455740772441),(822,1094477526137757862),(823,136905372786780),(826,16644243581),(828,16711885004),(829,1139541013624946888),(832,1089973926376145066),(835,1121529912375042229),(836,118760544583763),(837,102816619602074),(839,102816283025433),(842,16913465496),(845,16107307096),(846,129205167079597),(850,1121529911972421813),(852,9298280541963551178924),(854,1842034374364004401),(855,1269774),(857,1094477525197996179),(860,139104396075208),(863,30790016974873),(866,119309361143986),(869,1058448728716075162),(870,138550948364315),(871,66524816048153),(872,136901480038553),(873,27179311110),(874,35738087759897),(875,12282159242),(876,127005338247303),(877,129205167055002),(880,1139544862251368620),(882,127005338452137),(884,91812442529806),(886,1121528813869793431),(890,1040432681274695830),(893,517946396499173414),(894,127008761045127),(896,1523734),(897,522480785875066930),(899,9664061455),(907,12550791338),(908,12550791341),(911,102816753819818),(912,16912711773),(913,139104396075240),(915,96218610016391),(918,11745288327),(919,127005942538415),(920,101167352111270),(922,9187577558973266985127),(923,623997044361407791257462669479),(924,1103484724587069579),(925,130303873360038),(926,810744151469572235),(929,136905372827879),(930,119309361143974),(931,132505379938449),(934,11745411211),(936,7969822195093433688199),(937,128104850071694),(939,8634098642579275219111),(941,1135039612953878697),(942,12953297041),(944,517972787999858726),(950,75264635363083714307678375),(952,842273747645841542),(957,139104395952301),(960,1135041812513841332),(962,544999334170386488),(963,15772115119),(964,1841985993033531402),(965,7584055313),(969,34155253799430815851380785),(970,1053969871388590215),(972,102816686727315),(973,8523238036351483216022),(974,127008760971415),(975,136901614297260),(978,126456051392551),(979,1139547611231748280),(986,10268893322),(987,3154296849),(989,136901614207129),(994,8965959891371196465297),(995,4206235996809310306327),(996,129207784300683),(997,11745411087),(998,106115020071065),(999,1121529912375124149),(1000,8389558332),(1001,134702188298408),(1003,139104395567261),(1004,34155253821948813988233265),(1007,139104933011676),(1011,130304208887976),(1012,1080969475900244015),(1013,139104396075216),(1014,133599051915323),(1017,132506990354601),(1019,11745214507),(1021,130304678666394),(1023,3288653839),(1025,100617059385513),(1028,9298280541963685781676),(1030,1121523314097250473),(1035,1139543211104600221),(1040,101717107900569),(1042,2064464),(1048,3959873561),(1049,66524816048183),(1053,73448995856160250357997706),(1060,102814874558598),(1061,1135039063196975146),(1063,1094501715594895495),(1064,10402627666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1959322,get4 s1959322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1959322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa6c242843d0041 0x75c0f582630a1a 0x540c28140802b 0x7ac00e4015802e) (w 0x540a0818502fe 0x1c01680990006 0x172001c02b006a 0x3ac19a8007802e)) (q (w 0x13da00ac1eb04f6 0x80c314851d0d7e 0x106c13182f90536 0xe4c00b884b0e86) (w 0x5e40c3817f034a 0x75c0a0838d002a 0xc217848503d6 0x50434e80158056))) (q (q (w 0xd1c05981228037 0x8623684a8803b 0x9e40758039000d 0x14f2003c141002a) (w 0x1b3c2ee85410cde 0x14ec2a184eb0c5a 0x3dc00b850d0492 0x1c42788490e42)) (q (w 0x50400a818504f2 0xc00d83930056 0x2418e8330800f 0x70439e86d90746) (w 0x1a413180210262 0x164151829b053e 0x560018393000e 0x1cf400480d30935)))) (q (q (q (w 0x55c14d82ab053e 0xc1c980070746 0x8615581c08037 0x8e19c83590c81) (w 0x8c003801b0041 0x16a00ac0150766 0xd5400dc5150a9e 0x5602c8007002a)) (q (w 0x54010c39100ad 0x145200ac0590006 0x148402c802380f6 0xb60d88510804b) (w 0x1c00a80170035 0x18ac1a3401580b2 0xaac0e083a3006b 0xc21980210726))) (q (q (w 0x16400381f10146 0x139a01bc721002a 0xc6401185110d7e 0x540eb8037002e) (w 0x92011c059000e 0x27c01181170256 0xac00a81f1014a 0xd1a00ac059000e)) (q (w 0x98c06f82b301a6 0x112c1c9829b055a 0x1f7c1fc8403085a 0x5414f8487090a) (w 0xc0a0802b00b2 0xe8c0fe8346802b 0x1cec216855d037e 0x121c24284030fce))))) (q (q (q (q (w 0xc0a08393002e 0x1fb429640238056 0x8c01bc5430a42 0x5c0108007002a) (w 0x86003801b0006 0x14b4275822d0b0d 0x8e2a185150a42 0x12142178047043d)) (q (w 0xdc01587df0bca 0xd1c06d80628073 0x6f400481a3056e 0x7b403480190e9a) (w 0x165437a81c10866 0x31400b802b02aa 0x60c08281be8033 0xe400b80190726))) (q (q (w 0xc0a080150042 0x1e0038521000e 0x177c36b883b0445 0x121a00ac0070292) (w 0xc01581bd07b6 0x8606085f88033 0x174402040398546 0x121c1ed81be8083)) (q (w 0xac020803900d2 0x1c8c0b687270012 0x640b7816b0f4e 0x141c00a80030722) (w 0xa8a00cc787000e 0x212435940398f0e 0x15c40164041831a 0x27404980aa805b)))) (q (q (q (w 0x104016802f0252 0x2400a802b0072 0xb600385070e4e 0x5b40b580210035) (w 0xae401a4039800e 0xc2a01ac721054e 0x15740448347057e 0x4cc060803500ce)) (q (w 0x7040b6803905de 0x4ec01680690b9e 0x2418e80150722 0x1c28380030e4e) (w 0xf6c088402d8032 0x7201ac41b083a 0xe2c31483490d9a 0x1fc15482b9063a))) (q (q (w 0x3f200ec0070e4e 0x1b2c00e403986ae 0xc7405483470142 0xaa415c80190012) (w 0x1fc01a82f90e4e 0xc1c8802d033a 0x660038507002a 0xbe400c83490715)) (q (w 0x541c8802d006a 0x19ea00ac5070006 0x111424080390be2 0xa5200cc0070056) (w 0x7614b81d509ae 0x7600e809b0529 0x23c016c1d50531 0x3cc28a40418a4e)))))) (q (q (q (q (q (w 0x1c042b8800d00d6 0x10629680410502 0x137c27084d70f09 0x14b400e804109c6) (w 0x10f41c883db04ee 0x642428487085e 0xc00381630056 0xe2a00ec825002a)) (q (w 0x150c00c80418ad6 0x134a022c1d50822 0x11427184df015e 0xe2a022c0030722) (w 0x11622b80450a16 0x98429180c90a4d 0x8d429680450a52 0x115c00e80510b42))) (q (q (w 0x540018391000e 0x1cc41ed87f2803b 0x192022c1491006 0xe2c1a483470ada) (w 0x7c0c680478056 0xf7403c80690e5a 0x7e0de874d0382 0x10cc1a380b30425)) (q (w 0xd0c023404b83ae 0x145402586cb0872 0xc343248069058a 0xf641f98013037e) (w 0x10642be845b07b6 0x50c0b7814b0e46 0x11401a8311003e 0xc1c88007003a)))) (q (q (q (w 0x94c3544013802a 0x4ec00183c30032 0xbe40094015800e 0x740228035002a) (w 0x4e0018391000e 0x561c586290cc5 0x7e391801d802e 0x7c1e286b90039)) (q (w 0xd1a00ec013000e 0x17cc15f842d033e 0xfcc3838679055a 0xc20e84190e8e) (w 0xe41e180130a1a 0x1a5200ec01d000e 0x1fac00980170786 0x1074003801d05f2))) (q (q (w 0x25a00ec01d05f2 0x14f43d284eb045a 0x8c133852d0a2a 0x15142a0401f8842) (w 0x2a011c53d09d6 0x14642a8850b0172 0x80c067856f09e2 0xc1c8801f0032)) (q (w 0x7400980170a1a 0x5c01182488017 0x17cc39a87448033 0x6dc2cc821c803f) (w 0xc3cf801f085e 0x143200fc0070276 0x2c00f80130032 0x2e0018391003a))))) (q (q (q (q (w 0x1d6a009c48500e5 0x14341248013090a 0x88c2f5842f02f6 0xe4c0a8813b0056) (w 0x6600380030016 0x143421780130491 0x5cc3a6821d0cda 0xd1436b83a90776)) (q (w 0x1c01581510032 0x4e001800b0726 0xcf423a40198036 0x15c200ec3bf101a) (w 0x5c0a685210f96 0x2c1c980070032 0x6e401840198006 0x10e41a3843d0692))) (q (q (w 0x240bb831d073e 0x4c36c802f0f8a 0x5343a687b50032 0xc0058393000e) (w 0x8e09a85c0803f 0x39c087843304f1 0x1a6c1a48751068e 0x1415b80290046)) (q (w 0x7043da801f00f2 0xe4c0a680190e9a 0x7e00180070016 0xd1c21684850029) (w 0x70403c82b70e5a 0x53401584570e9a 0xc003800b0726 0x1abc13c401f803e)))) (q (q (q (w 0xa60e080690047 0xe4c0a680190f8a 0xbe00180070016 0x7e0178083003d) (w 0x1e5403485730045 0x7c0b981c10e9a 0xe4c003814d0032 0xa200fc0030016)) (q (w 0x17cc2178019029a 0x2c1c9880d067a 0x66001801f000e 0x6400b87e90a19) (w 0x10bc26140198026 0x102017c485003f 0x107417c87470072 0x13ac05c87b709ba))) (q (q (w 0xc1c00b850d0a2a 0xe4c00980190776 0x2e00380030016 0x68400b82f90081) (w 0x1c0f48393060e 0xbca009c00b0006 0x5200cc7eb0ca6 0xa6c0b9841d05f2)) (q (w 0x64005800703d2 0x2c00384bb0026 0x2c25d80068027 0x2c02c801b0033) (w 0x121c21780908037 0xc015801b090a 0x10bc3ab80288063 0x4ec0158485005e))))))) (q (q (q (q (q (q (w 0x940018031000e 0x7a012c0190016 0xefc12c8471003a 0x2c00d83930276) (w 0x5200dc003000e 0xfc14f812d08ae 0x2c00c80130036 0x129c3184015804a)) (q (w 0x1c005801906ea 0x22c25385568037 0x14742a984f70a92 0x16400c80130036) (w 0xe4400380250016 0x1212001c003002a 0xac0e24007889a 0x2c22685428017))) (q (q (w 0x81c14d400b8006 0xd2430c40138006 0x2c00186750f9e 0x79c053854c802b) (w 0xda419187c68033 0x160c151811f07de 0x108430c8389057a 0x1f3400c84770e42)) (q (w 0x4c00a800b0006 0x79c0158007006e 0xfbc0d9400b8006 0xaf409185150a82) (w 0x195c009c3870712 0xac00380eb0842 0x56005800304f2 0x3ac00a80490d49)))) (q (q (q (w 0xac003800b04f2 0x1c32b40158006 0x96a003c02b0006 0x4a00cc4390626) (w 0x1084224852101f6 0xc00580070032 0x8dc34a4007802a 0x81c24283390d0e)) (q (w 0x1c0f28343043e 0x1a52005c02b0006 0x2c21c8633089a 0xc00381e5046e) (w 0x1e11c82988007 0x14c428b85c70a95 0x4600883988017 0xf52009c2070909))) (q (q (w 0xb0a00ac2dd05be 0x23200cc74305da 0x6e2088389081a 0x761d3817307a1) (w 0x7e20683eb0715 0x181a003c1c7000d 0x3440e04025831a 0xae3e585808053)) (q (w 0x1652017c36f0cb9 0xa8412b40318402 0xdc41b984a2806b 0xe001853e806f) (w 0xe5201cc421072d 0x108422a403f8842 0x11621087368083 0x1a02021c4210085))))) (q (q (q (q (w 0x10840f940478842 0x12e21087808093 0xa04135819b052d 0x8ac1138209091a) (w 0x12141fe8452809b 0x25429d404f890e 0xebc3b040518a72 0x16e09e823e80af)) (q (w 0xdc402ec2ff0fb1 0xa541c5838704fe 0xc2420f405f8532 0xdec3bd40638782) (w 0x502031c3ff00c6 0x89406a40658ea6 0x17602e838880cf 0x502035c20b0531))) (q (q (w 0x2d43c440738dca 0x1ee0a681c080f3 0x14dc298843f00d9 0x193c005406d8a6a) (w 0xa2400f400b887e 0x2c0e987d108f2 0x2e1ba843f00da 0x105200fc1d3035d)) (q (w 0x7c09c805d02ca 0x193c14582890882 0x129428d854b0bba 0x2e2a1806d0016) (w 0x95a00fc0670529 0x1761c5838906e6 0x189a033c2570c31 0x42a036c0190cf2)))) (q (q (q (w 0x1b200cc0190cf2 0x1bd203fc019040e 0x5543ce80318062 0x13fc42482788107) (w 0xee402783048113 0x14638b817900a2 0x195c3bd848707ce 0x22e001803906de)) (q (w 0x1dec001803900a1 0x124a028c48707ce 0x3418b84b105a6 0x48c1b483ef06d6) (w 0x42046c0ef0c96 0x14e41c780150c02 0x23427f837b0772 0xe241a7834b05f2))) (q (q (w 0x2360018541070e 0x144046862b03c1 0x22c29d80030072 0x23e38c880880a3) (w 0xeb423c84410021 0x5420d841d07ce 0x18a41c382f9057a 0xc0478539071e)) (q (w 0x1442a1808b0a76 0x18a416a84be8023 0x1442a180110a82 0x1b6a008c0030116) (w 0xf4c086831510a2 0x77c1968472802b 0xaf400a843d0086 0x18a430c82f90692)))))) (q (q (q (q (q (w 0x63420585430cae 0xb6c03940158462 0x6342e483f1007e 0xc00880150462) (w 0x14543fb81688023 0x153c0018031002b 0x1564059857100d2 0x1842018c0110a42)) (q (w 0x183c1b4803d062e 0x502021c5430cae 0x15401f807b0062 0xfbc034800d0086) (w 0xf4c11885710ab2 0x442a785210006 0x10e1bd804e8063 0x10f410f82af084d))) (q (q (w 0x50424282cb0026 0x2341ad81e08027 0x14e41c7801306de 0xe40a080430772) (w 0x13fc018853b0006 0x14842ac80b3010a 0x177c00a40138022 0xc5418b84aa802b)) (q (w 0x183c1b482bd05a6 0x150c32b86290c32 0x1f5c009404387de 0x1a400680150086) (w 0x2142b8855909fe 0x442a785210006 0x163a008c0310a76 0x1e7c39740138306)))) (q (q (q (w 0xfa00ac003007e 0x15aa018c0030e5e 0xc4112840f1042 0xe400980150a82) (w 0x4429e8003007e 0x1482009c0590a5a 0x150c32b80158036 0x11ac0a086090b36)) (q (w 0x1e7437a80bf003a 0x55437e85890106 0x16429680110a7a 0x1b44020401b8026) (w 0x8540d2858509d6 0x1ab40e081bf04ae 0x9fc1f7854300d2 0x153c02f85870ae2))) (q (q (w 0xa6414a87190a42 0x4429e8003044a 0x7609f80590a5a 0xeb40eb86c508e9) (w 0x14ec1c78761084e 0x1db4022843d0bb6 0x4fc29c80030286 0xc401981f48063)) (q (w 0x1b5a018c13f0006 0xc11081f5093e 0x18429d403f827e 0x150401f814300ae) (w 0x14f4001801d0062 0x6c29c80130022 0x15c3e4853a803b 0x195c39c80148063))))) (q (q (q (q (w 0x150402d876d0a86 0x5040f180090062 0xc0a1814902a6 0x16429680110a7a) (w 0x7400d85390026 0x1dc406c40138e62 0x1d340348077010e 0x14f401684dd0382)) (q (w 0x14b40088013044a 0x15ac207401580b2 0x85432a82430a82 0x540a482190282) (w 0x14b400e8013044a 0x4e008853d00b2 0x9440c686e10015 0x1c640a082070e3e))) (q (q (w 0x1eea005c16b0a7a 0x2e4275800b0e32 0x89437d82110a42 0x11a005c1430a2a) (w 0x10a200ac13f02fe 0x15640ee80b30d12 0x6d421e80150a42 0x14542c5859706be)) (q (w 0xc00880130016 0x14842ad81228037 0x6c27588310172 0x1d200ec0130a2a) (w 0x10f40a08255004a 0x162c2cb835f02de 0x2c28a868f09d6 0x7400180110026)))) (q (q (q (w 0x17f4026852c803b 0x2ec275803b0912 0x20c40b4800d09fe 0x1bec2b880850ab2) (w 0x1e4a006c5210a9e 0x15d40fc834f0696 0x6e4419840f0b8e 0x962a085150a5a)) (q (w 0x1e2c1b5803d0001 0xd5427f83770003 0x6ac09283ef004a 0x1a3c275801d0a7a) (w 0x50c001800b001a 0x145405d80bd0022 0x342ad81230026 0x4c28a81430016))) (q (q (w 0x2006c0030022 0x13fc23d837701de 0x6c0b787d28003 0x17f40dc858b0b2e) (w 0x2ec05c84eb0002 0x75c109820d017a 0xc0a1800b001a 0x1454008853d0356)) (q (w 0x5d4010400b8026 0x540a08065000a 0x162c2cb82050092 0xd5400182250372) (w 0x51c0ff8702800b 0x49436984a10272 0x1ffc0e981cf0a76 0x83414c82950f0e)))))))) (q (q (q (q (q (w 0x14b400181d7000a 0x2f405d800106aa 0x4429e80130a2a 0x1ffc01140058356) (w 0x1dc424400d80d6 0xb426e81c104f2 0x14e437e8088802b 0xe34163853b0ec2)) (q (w 0x165c1d6843d084e 0x89410481b90b16 0x14b4002800d002a 0x2ec000810906aa) (w 0x14f40d58003017a 0x2c00985150022 0x13aa000c00b0052 0x4c28a80010056))) (q (q (w 0x1a42e540018016 0x14842a7857102d2 0x4c28a800b0002 0x1c09c40018006) (w 0x92400f86d50502 0x1bc05a85150922 0x15c42ac883100e2 0x72c161853c800b)) (q (w 0x14842a78004800f 0x400b84eb0a1a 0x8943748032800b 0x143412480050532) (w 0xadc424400b8002 0x1f9c27f834704f6 0x192c195832f049a 0x1fc00c874300da)))) (q (q (q (w 0x137429e87470dda 0x9240e481cb000e 0x400b850d0016 0x204424400b800a) (w 0xe4025832f0ff6 0x18c3a3874300da 0x504003853d004e 0x93412182990ade)) (q (w 0x9240028003044a 0x4286800b0e0e 0x5640a8807c800f 0x1400380330f32) (w 0x5c0998052800f 0x1ce4142400d8002 0x544004800d0f36 0x14019879902b2))) (q (q (w 0x2c383806900b2 0x2600380010a1a 0x50431682e50a79 0x93412182950ade) (w 0x9240038009044a 0xd2003c0010a1a 0x1bc1c3812307de 0x11ec1bb80ef00e2)) (q (w 0x205c29e400989fe 0x121415d82ff089e 0x150c1b7800b806e 0x1224033805d070e) (w 0xfbc05a8079006a 0x2c32b400d8246 0x4342a1400b86de 0xd9c0f08423071e))))) (q (q (q (w 0xbec16e853d02ce 0xd341a882570562 0x17400583870692 0x122424984c5096a) (w 0x1bc00680f50da6 0x502005c45d00e2 0x106c20e87fb0786 0x14f4345805d05f2)) (q (w 0x72c07580f90926 0x3c09280b7016a 0x14e4004800b024e 0x5c2758003000e) (w 0x42868249000a 0x8f401786168007 0xc2a086950ad6 0x5c275850d0492))) (q (q (w 0x131c10740038002 0x8b43ae852c800f 0x48c38380eb000e 0x145405c8009024e) (w 0x5c27580050006 0x10a1a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h64 h88 h94 h95 h107 h111 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u45 := (R (R (R Z4104 u39 39) u103 103) u109 109)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s1959322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1316 82),Z2795,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z384,Z1502,(R (R Z3224 u125 125) u128 128),Z384⟩,⟨(R (R Z666 u79 79) u109 109),(R u48 Z2029 48),Z3955,(R (R Z666 u79 79) u109 109)⟩,⟨Z1052,(R (R Z2377 u109 109) u112 112),Z1052,Z1052⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),Z2912,(R u65 Z128 65)⟩,⟨(R u65 Z443 65),(R (R (R Z1657 u88 88) u95 95) u128 128),Z3505,(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),Z2117,(R (R Z4053 u39 39) u103 103),(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143)⟩,⟨(R u18 Z1094 18),Z2630,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1423,Z2971,(R u1 Z212 1)⟩,⟨(R u107 Z542 107),(R u98 Z1828 98),Z3732,(R u107 Z542 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u111 (R u107 Z2207 107) 111),(R (R Z4112 u39 39) u103 103),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2690,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z289,Z1442,(R (R (R Z3092 u59 59) u64 64) u188 188),Z289⟩,⟨Z612,(R u34 Z1918 34),Z3914,Z612⟩,⟨(R Z967 u81 81),Z2265,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1262,(R (R Z2748 u119 119) u125 125),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1344,(R Z2805 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z402 u88 88),Z1513,Z3317,(R Z402 u88 88)⟩,⟨Z671,Z2056,Z3960,Z671⟩,⟨Z1059,(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z1059,Z1059⟩⟩,⟨⟨Z175,Z1398,(R (R (R Z2935 u59 59) u61 61) u185 185),Z175⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),Z3613,(R u65 Z452 65)⟩,⟨Z814,(R u98 Z2148 98),Z4063,Z814⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z2645 u119 119) u123 123),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨(R u65 Z227 65),Z1427,Z2995,(R u65 Z227 65)⟩,⟨(R u107 Z558 107),(R u98 Z1838 98),Z3823,(R u107 Z558 107)⟩,⟨Z948,Z2223,Z4157,Z948⟩,⟨Z1190,(R Z2694 u114 114),Z1190,Z1190⟩⟩,⟨⟨Z300,Z1455,Z3111,Z300⟩,⟨Z616,(R u98 Z1938 98),Z3925,Z616⟩,⟨(R u18 Z982 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1273,Z2755,Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u1 Z104 1)⟩,⟨(R u1 Z408 1),Z1606,Z3325,(R u1 Z408 1)⟩,⟨Z701,(R (R Z2062 u103 103) u112 112),Z4034,Z701⟩,⟨Z1069,Z2525,Z1069,Z1069⟩⟩,⟨⟨Z186,Z1403,Z2948,Z186⟩,⟨(R Z510 u66 66),(R (R (R Z1768 u33 33) u39 39) u43 43),Z3641,(R Z510 u66 66)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2158 98),Z4074,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2653,(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1432,Z3004,(R u65 Z237 65)⟩,⟨(R (R Z590 u16 16) u140 140),Z1850,Z3868,(R (R Z590 u16 16) u140 140)⟩,⟨Z952,(R u48 Z2241 48),Z4163,Z952⟩,⟨Z1199,(R Z2699 u114 114),Z1199,Z1199⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z3119 u123 123) u128 128),(R u15 Z317 15)⟩,⟨(R u45 Z628 45),(R u98 Z1948 98),Z3936,(R u45 Z628 45)⟩,⟨(R u82 Z1010 82),(R u48 (R u45 Z2330 45) 48),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1282 u81 81),Z2781,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1375,(R (R (R Z2907 u88 88) u119 119) u128 128),(R u65 Z118 65)⟩,⟨(R u1 Z421 1),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3488,(R u1 Z421 1)⟩,⟨(R Z721 u94 94),(R (R Z2088 u33 33) u43 43),Z4046,(R Z721 u94 94)⟩,⟨Z1076,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1076,Z1076⟩⟩,⟨⟨(R u1 Z205 1),Z1411,(R (R Z2961 u123 123) u125 125),(R u1 Z205 1)⟩,⟨(R u15 Z518 15),(R (R Z1795 u97 97) u103 103),Z3668,(R u15 Z518 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u111 (R u107 Z2197 107) 111),(R (R Z4108 u39 39) u103 103),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2679,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z276,Z1438,(R Z3016 u114 114),Z276⟩,⟨Z604,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3902,Z604⟩,⟨Z963,(R u107 Z2253 107),Z963,Z963⟩,⟨Z1236,Z2732,Z1236,Z1236⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z348 u79 79) u103 103)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2011,Z3944,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1023,(R u45 Z2339 45),Z1023,Z1023⟩,⟨(R u18 Z1293 18),Z2788,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1322 82),Z2799,(R u65 Z24 65)⟩,⟨Z388,Z1503,(R (R (R Z3225 u94 94) u125 125) u128 128),Z388⟩,⟨(R (R Z667 u79 79) u109 109),(R u48 Z2031 48),Z3956,(R (R Z667 u79 79) u109 109)⟩,⟨Z1053,(R (R Z2378 u109 109) u112 112),Z1053,Z1053⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),Z2920,(R u65 Z130 65)⟩,⟨(R u65 Z446 65),(R u34 Z1723 34),Z3559,(R u65 Z446 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2119 34),Z4059,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1108 82),Z2636,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1424,(R Z2989 u50 50),(R u1 Z213 1)⟩,⟨(R u107 Z547 107),(R u98 Z1829 98),Z3756,(R u107 Z547 107)⟩,⟨Z917,(R u111 (R u107 Z2209 107) 111),(R (R Z4113 u39 39) u103 103),Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2691,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z293,Z1444,(R (R (R Z3093 u59 59) u64 64) u188 188),Z293⟩,⟨Z613,(R u98 Z1932 98),Z3916,Z613⟩,⟨Z970,Z2269,Z970,Z970⟩,⟨Z1264,(R (R Z2750 u119 119) u125 125),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1349,Z2859,(R u1 Z89 1)⟩,⟨(R Z403 u88 88),Z1515,Z3318,(R Z403 u88 88)⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z2058 u103 103) u112 112),Z4019,(R (R Z694 u16 16) u142 142)⟩,⟨Z1063,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z1063,Z1063⟩⟩,⟨⟨Z176,Z1399,(R (R (R Z2938 u59 59) u61 61) u185 185),Z176⟩,⟨Z486,(R u98 Z1739 98),Z3632,Z486⟩,⟨Z815,(R u98 Z2151 98),Z4064,Z815⟩,⟨Z1129,(R (R Z2646 u119 119) u123 123),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z231 65),Z1428,Z2997,(R u65 Z231 65)⟩,⟨(R Z559 u79 79),(R u98 Z1839 98),Z3848,(R Z559 u79 79)⟩,⟨Z949,(R u48 Z2235 48),Z4160,Z949⟩,⟨Z1191,(R Z2695 u114 114),Z1191,Z1191⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1468 u31 31) u157 157),Z3112,(R u15 Z302 15)⟩,⟨Z618,(R u98 Z1942 98),(R (R Z3928 u39 39) u103 103),Z618⟩,⟨(R u82 Z998 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1274,Z2767,Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u65 Z115 65)⟩,⟨(R u1 Z411 1),Z1617,Z3327,(R u1 Z411 1)⟩,⟨(R Z718 u94 94),Z2064,Z4035,(R Z718 u94 94)⟩,⟨(R Z1070 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z189 u66 66),Z1404,Z2958,(R Z189 u66 66)⟩,⟨Z512,(R u107 Z1780 107),Z3644,Z512⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z2160 98),Z4075,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2670 u50 50),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1433,Z3010,(R u65 Z238 65)⟩,⟨Z597,(R u45 Z1872 45),Z3895,Z597⟩,⟨Z960,(R u48 Z2242 48),Z4164,Z960⟩,⟨Z1200,Z2700,Z1200,Z1200⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z3120 u123 123) u128 128),(R Z323 u39 39)⟩,⟨(R u15 Z630 15),(R u98 Z1949 98),Z3937,(R u15 Z630 15)⟩,⟨(R u82 Z1011 82),(R u48 (R u45 Z2331 45) 48),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),Z2782,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1381,(R (R (R Z2909 u88 88) u119 119) u128 128),(R u65 Z125 65)⟩,⟨(R u1 Z423 1),(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z3493,(R u1 Z423 1)⟩,⟨(R Z722 u94 94),(R u107 Z2093 107),Z4048,(R Z722 u94 94)⟩,⟨(R u18 Z1077 18),(R (R (R Z2616 u55 55) u59 59) u179 179),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1412,(R (R Z2964 u123 123) u125 125),(R u1 Z206 1)⟩,⟨(R u15 Z524 15),Z1799,Z3670,(R u15 Z524 15)⟩,⟨(R u82 Z906 82),(R u107 Z2200 107),(R (R Z4109 u39 39) u103 103),(R u82 Z906 82)⟩,⟨Z1167,Z2680,Z1167,Z1167⟩⟩,⟨⟨Z281,Z1439,(R Z3017 u114 114),Z281⟩,⟨Z607,Z1905,Z3903,Z607⟩,⟨(R Z964 u81 81),(R u107 Z2257 107),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1247,Z2733,Z1247,Z1247⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R Z352 u79 79) u103 103)⟩,⟨(R u45 (R u15 Z634 15) 45),(R u48 Z2025 48),Z3945,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1032,Z2374,Z1032,Z1032⟩,⟨(R u18 Z1299 18),Z2789,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R Z2802 u114 114),(R u65 Z25 65)⟩,⟨(R Z400 u88 88),Z1504,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z400 u88 88)⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2034 u39 39),Z3958,(R (R Z668 u79 79) u109 109)⟩,⟨Z1057,(R (R Z2379 u109 109) u112 112),Z1057,Z1057⟩⟩,⟨⟨Z139,Z1394,(R (R (R Z2933 u59 59) u61 61) u185 185),Z139⟩,⟨(R u65 Z449 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3560,(R u65 Z449 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2131 34),Z4060,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1109 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1425,Z2992,(R u65 Z225 65)⟩,⟨(R u107 Z548 107),(R u98 Z1836 98),Z3799,(R u107 Z548 107)⟩,⟨Z935,(R u111 (R u107 Z2214 107) 111),Z4155,Z935⟩,⟨Z1184,Z2692,Z1184,Z1184⟩⟩,⟨⟨(R Z296 u66 66),Z1446,(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z296 u66 66)⟩,⟨Z614,(R u98 Z1936 98),Z3923,Z614⟩,⟨(R u18 Z972 18),(R Z2275 u112 112),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1265,(R (R Z2752 u119 119) u125 125),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2875,(R u1 Z99 1)⟩,⟨(R Z404 u88 88),Z1516,Z3321,(R Z404 u88 88)⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z2059 u103 103) u112 112),(R (R Z4022 u39 39) u103 103),(R (R Z695 u16 16) u142 142)⟩,⟨Z1064,Z2488,Z1064,Z1064⟩⟩,⟨⟨Z177,Z1400,Z2946,Z177⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3633,Z498⟩,⟨Z817,(R u98 Z2154 98),(R (R Z4067 u39 39) u103 103),Z817⟩,⟨Z1132,Z2647,Z1132,Z1132⟩⟩,⟨⟨(R u65 Z232 65),Z1429,Z2998,(R u65 Z232 65)⟩,⟨Z565,(R u98 Z1840 98),Z3854,Z565⟩,⟨Z950,(R u48 Z2236 48),Z4161,Z950⟩,⟨Z1192,(R Z2696 u114 114),Z1192,Z1192⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z3113,(R u15 Z308 15)⟩,⟨(R u15 Z621 15),(R u98 Z1943 98),Z3934,(R u15 Z621 15)⟩,⟨(R u82 Z999 82),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1277,Z2768,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1369,(R (R (R Z2883 u55 55) u64 64) u184 184),(R u65 Z116 65)⟩,⟨(R u1 Z417 1),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3328,(R u1 Z417 1)⟩,⟨Z719,(R u45 Z2070 45),(R (R Z4038 u39 39) u103 103),Z719⟩,⟨(R Z1072 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1406,(R (R Z2959 u123 123) u125 125),(R Z190 u66 66)⟩,⟨(R u15 Z513 15),(R u107 Z1781 107),Z3651,(R u15 Z513 15)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z2161 98),Z4077,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2673 u50 50),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1436,(R Z3013 u114 114),(R u65 Z239 65)⟩,⟨Z600,(R (R Z1875 u33 33) u39 39),Z3900,Z600⟩,⟨Z961,(R Z2247 u43 43),Z4165,Z961⟩,⟨Z1202,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1202,Z1202⟩⟩,⟨⟨Z329,Z1490,(R (R Z3122 u123 123) u128 128),Z329⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1950 98),Z3938,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u82 Z1012 82),(R u48 (R u45 Z2332 45) 48),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1286 u81 81),Z2783,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1389 u95 95) u123 123),(R (R (R Z2910 u88 88) u119 119) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z437 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3495,(R u65 Z437 65)⟩,⟨(R Z723 u94 94),(R u107 Z2106 107),Z4049,(R Z723 u94 94)⟩,⟨(R u18 Z1081 18),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1413,Z2965,(R u1 Z207 1)⟩,⟨(R u15 Z529 15),(R u34 Z1810 34),Z3696,(R u15 Z529 15)⟩,⟨(R u82 Z907 82),(R u111 (R u107 Z2201 107) 111),(R (R Z4110 u39 39) u103 103),(R u82 Z907 82)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2681,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1440,Z3071,Z287⟩,⟨Z608,(R u34 Z1906 34),(R (R Z3906 u39 39) u103 103),Z608⟩,⟨(R Z965 u81 81),(R u107 Z2258 107),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1248,Z2745,Z1248,Z1248⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),(R (R (R Z3201 u61 61) u64 64) u190 190),Z353⟩,⟨Z650,(R u48 Z2026 48),Z3946,Z650⟩,⟨Z1038,Z2375,Z1038,Z1038⟩,⟨(R u18 Z1305 18),Z2793,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R Z2804 u114 114),(R u65 Z28 65)⟩,⟨Z401,Z1510,(R (R (R Z3227 u94 94) u125 125) u128 128),Z401⟩,⟨(R (R Z670 u79 79) u109 109),Z2053,Z3959,(R (R Z670 u79 79) u109 109)⟩,⟨Z1058,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z1058,Z1058⟩⟩,⟨⟨Z172,Z1395,(R (R (R Z2934 u59 59) u61 61) u185 185),Z172⟩,⟨(R u65 Z450 65),(R u98 Z1735 98),Z3602,(R u65 Z450 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z2132 34),Z4061,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1121 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1426,Z2994,(R u65 Z226 65)⟩,⟨(R u107 Z554 107),(R u98 Z1837 98),Z3816,(R u107 Z554 107)⟩,⟨(R Z940 u17 17),(R (R u107 Z2220 107) u123 123),Z4156,(R Z940 u17 17)⟩,⟨Z1187,Z2693,Z1187,Z1187⟩⟩,⟨⟨(R Z298 u66 66),Z1447,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z298 u66 66)⟩,⟨Z615,(R u98 Z1937 98),Z3924,Z615⟩,⟨(R u18 Z974 18),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1268,Z2753,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2878,(R u1 Z102 1)⟩,⟨(R Z405 u88 88),Z1525,Z3324,(R Z405 u88 88)⟩,⟨Z698,(R (R Z2061 u103 103) u112 112),Z4030,Z698⟩,⟨Z1065,Z2499,Z1065,Z1065⟩⟩,⟨⟨Z184,Z1401,Z2947,Z184⟩,⟨(R Z509 u66 66),Z1746,Z3639,(R Z509 u66 66)⟩,⟨Z820,(R u98 Z2157 98),Z4073,Z820⟩,⟨Z1135,Z2652,Z1135,Z1135⟩⟩,⟨⟨(R u65 Z233 65),Z1430,Z3003,(R u65 Z233 65)⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 Z1841 98),Z3866,(R (R Z588 u16 16) u140 140)⟩,⟨Z951,(R u48 Z2240 48),Z4162,Z951⟩,⟨Z1197,(R Z2697 u114 114),Z1197,Z1197⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z3118 u123 123) u128 128),(R u15 Z314 15)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1944 98),Z3935,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u82 Z1000 82),Z2329,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1280,(R Z2776 u50 50),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1370,Z2897,(R u65 Z117 65)⟩,⟨(R u1 Z420 1),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3385,(R u1 Z420 1)⟩,⟨(R Z720 u94 94),(R u45 Z2083 45),Z4045,(R Z720 u94 94)⟩,⟨(R Z1074 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1407,(R (R Z2960 u123 123) u125 125),(R Z191 u66 66)⟩,⟨(R u15 Z517 15),(R u107 Z1792 107),Z3661,(R u15 Z517 15)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z2163 98),Z4078,(R (R Z828 u79 79) u112 112)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2678,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z275,Z1437,(R Z3015 u114 114),Z275⟩,⟨Z603,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3901,Z603⟩,⟨Z962,(R u107 Z2252 107),Z4167,Z962⟩,⟨Z1235,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1235,Z1235⟩⟩,⟨⟨Z332,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3177,Z332⟩,⟨(R u15 Z632 15),Z1955,Z3939,(R u15 Z632 15)⟩,⟨(R Z1021 u88 88),(R u48 (R u45 Z2333 45) 48),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u18 Z1290 18),Z2787,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1390 u95 95) u123 123),(R (R Z2911 u88 88) u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z440 65),(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),Z3496,(R u65 Z440 65)⟩,⟨(R u15 Z735 15),(R (R Z2115 u97 97) u109 109),Z4050,(R u15 Z735 15)⟩,⟨(R u18 Z1087 18),Z2623,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1421,Z2966,(R u1 Z211 1)⟩,⟨Z541,(R u98 Z1826 98),Z3697,Z541⟩,⟨(R u82 Z910 82),(R u111 (R u107 Z2203 107) 111),(R (R Z4111 u39 39) u103 103),(R u82 Z910 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2682,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1441,Z3087,Z288⟩,⟨Z610,(R u34 Z1917 34),Z3912,Z610⟩,⟨(R Z966 u81 81),(R u107 Z2259 107),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1260 u17 17),(R (R Z2747 u119 119) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z381,Z1501,Z3220,Z381⟩,⟨Z652,(R u48 Z2028 48),(R (R Z3949 u39 39) u103 103),Z652⟩,⟨Z1051,(R (R Z2376 u109 109) u112 112),Z1051,Z1051⟩,⟨(R u18 Z1306 18),Z2794,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
