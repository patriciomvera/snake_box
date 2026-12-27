import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4353710855362368127014) (lf 139103053652125) (lf 10940022812)) (node (lf 114910844559497) (lf 68723839311901) (lf 16980484301) (lf 13087752250)) (node (lf 3394471143134332141580) (lf 14027399367) (lf 8121147447) (lf 16643981414)) (node (lf 12550774955) (lf 123709085524113) (lf 778303) (lf 12550774955))) (node (node (lf 11208351879) (lf 66524279136281) (lf 4722803383716452892704) (lf 1335342)) (node (lf 99516339626131) (lf 139100905906333) (lf 1958095) (lf 131954281152576)) (node (lf 1261710) (lf 7315628109) (lf 16712106216) (lf 1261710)) (node (lf 4058562945784431820814) (lf 1089988771729391762) (lf 3350935) (lf 4058562945784431820814))) (node (node (lf 10403045515) (lf 136902151184537) (lf 4353927053985891008550) (lf 16644333688)) (node (lf 12282159251) (lf 106115557171377) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 1400995) (lf 114912858300559) (lf 16846315707) (lf 1400995)) (node (lf 864788446778294416) (lf 118211661586583) (lf 85771570872336) (lf 864788446778294416))) (node (node (lf 25839664226311) (lf 138001260109979) (lf 15906463915) (lf 16912449582)) (node (lf 828746454143238280) (lf 1745091) (lf 68727597867061) (lf 15033172058)) (node (lf 92370185240710) (lf 62128917192781) (lf 1139548160517701820) (lf 92370185240710)) (node (lf 133602945163411) (lf 4501428942933745877066) (lf 85772107743256) (lf 133602945163411)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 1135030266232406172) (lf 105563585773596)) (node (lf 936845489248256136) (lf 139101174472891) (lf 132507057627309) (lf 123157785346106)) (node (lf 121508719730843) (lf 14027399305) (lf 7986798679) (lf 138554572243056)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 8658067577) (lf 11879686315))) (node (node (lf 13356032135) (lf 136901614297269) (lf 1843408) (lf 12886237248)) (node (lf 954862087519248530) (lf 4362592315) (lf 4722875450107926216752) (lf 13826023502)) (node (lf 35736342732825) (lf 14832771277) (lf 136905574121656) (lf 35736342732825)) (node (lf 35737416622121) (lf 14295916693) (lf 3178821) (lf 35737416622121))) (node (node (lf 13624369291) (lf 9150449853405299277976) (lf 66528037642281) (lf 12885426222)) (node (lf 14429642887) (lf 12953551024) (lf 138005152948403) (lf 131955220676686)) (node (lf 1384611) (lf 131405532684431) (lf 4722929499901061333052) (lf 1384611)) (node (lf 1080969475564830864) (lf 118211594469526) (lf 102264245534736) (lf 1080969475564830864))) (node (node (lf 9731956871) (lf 1126003273486450842) (lf 1126030764565872810) (lf 13087719478)) (node (lf 50031738724379) (lf 116561924391106) (lf 139104664576213) (lf 16643981402)) (node (lf 11342766217) (lf 132505178595533) (lf 1056879) (lf 11342766217)) (node (lf 8929061900174174208146) (lf 53332555817045) (lf 102264782405656) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 101167352135846) (lf 6510338127) (lf 10469720092)) (node (lf 10403111059) (lf 139100906021037) (lf 7584211047) (lf 136351925076026)) (node (lf 990878240020267148) (lf 50033081278475) (lf 66528440393785) (lf 990878240020267148)) (node (lf 11879686285) (lf 63228026216531) (lf 8658034801) (lf 11879686285))) (node (node (lf 110512261243017) (lf 101717107875993) (lf 133056142262434) (lf 14362632278)) (node (lf 100615582834835) (lf 4228341807) (lf 132507057856721) (lf 15033983072)) (node (lf 53330676293661) (lf 14832738445) (lf 8389615675) (lf 53330676293661)) (node (lf 62126769446929) (lf 1761367) (lf 3162443) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 4501284810151336230938) (lf 136904835670185) (lf 14362001454)) (node (lf 1253401) (lf 811075) (lf 133605898215603) (lf 14362034262)) (node (lf 1482921) (lf 1071971074416623758) (lf 139105067180221) (lf 1482921)) (node (lf 63225878470707) (lf 53332287348809) (lf 117657408552976) (lf 63225878470707))) (node (node (lf 13892706439) (lf 1548349) (lf 1126030763894587562) (lf 123157516910646)) (node (lf 12550643867) (lf 118211393167559) (lf 136905641074869) (lf 133055940280416)) (node (lf 15637815465) (lf 114912858284177) (lf 1007727) (lf 15637815465)) (node (lf 12148170901) (lf 68725987057749) (lf 117657945423896) (lf 12148170901)))) (node (node (node (lf 9597689991) (lf 100617260679318) (lf 1843297) (lf 133051376877596)) (node (lf 14161240211) (lf 106115557073053) (lf 7449927727) (lf 117660629778496)) (node (lf 10403111055) (lf 13893197963) (lf 4722911483303528562744) (lf 10403111055)) (node (lf 15906218125) (lf 133604958691475) (lf 8657969217) (lf 15906218125))) (node (node (lf 9597722763) (lf 136902151184565) (lf 57731273252903) (lf 16107044899)) (node (lf 14429659287) (lf 4722659250934311747632) (lf 1085498367919587536) (lf 16241942642)) (node (lf 53330676293649) (lf 4058707078566841499662) (lf 16980599027) (lf 53330676293649)) (node (lf 106114751733905) (lf 3468384250458863616022) (lf 3244397) (lf 106114751733905))) (node (node (lf 112711552868493) (lf 138001394393267) (lf 16040960203) (lf 835630)) (node (lf 101715094462601) (lf 1859779) (lf 9224471048769685307570) (lf 131955757547606)) (node (lf 30239724216359) (lf 44535523123217) (lf 139104127525053) (lf 30239724216359)) (node (lf 102816485367955) (lf 66526963769429) (lf 131951059927056) (lf 102816485367955))) (node (node (lf 97316511015049) (lf 68723570860077) (lf 13429788191944442740780) (lf 133053121708086)) (node (lf 12550627467) (lf 927851487757353094) (lf 1135043461982617780) (lf 16241279077)) (node (lf 1400875) (lf 132506252353741) (lf 974943) (lf 1400875)) (node (lf 16443187381) (lf 139103322218701) (lf 131951596797976) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 4353710855362368126998) (lf 1135030266232471756) (lf 10469359644)) (node (lf 792713258540826760) (lf 106115557187765) (lf 16980484269) (lf 113262180548666)) (node (lf 103914386186389) (lf 15638012103) (lf 7986896999) (lf 16912449638)) (node (lf 12550758539) (lf 132505178546321) (lf 4722915986902753198142) (lf 12550758539))) (node (node (lf 13355835527) (lf 66524816023577) (lf 15101296848) (lf 12214255651)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 1974385) (lf 133053792796736)) (node (lf 1228942) (lf 14027432139) (lf 136905574121656) (lf 1228942)) (node (lf 4058562945234340462606) (lf 1744981) (lf 3178789) (lf 4058562945234340462606))) (node (node (lf 11476787339) (lf 7084382990303170461848) (lf 1908841) (lf 16912769148)) (node (lf 14429642899) (lf 106115490054320) (lf 1990771) (lf 13825163342)) (node (lf 1466531) (lf 131405666967751) (lf 2056379) (lf 1466531)) (node (lf 1080969475564863656) (lf 14430126278) (lf 10939924496) (lf 1080969475564863656))) (node (node (lf 43433863553039) (lf 138001260044443) (lf 16040878251) (lf 102266795671606)) (node (lf 101165338640520) (lf 1679561) (lf 139104933028083) (lf 835674)) (node (lf 1384489) (lf 62128917192777) (lf 1139544861982818492) (lf 1384489)) (node (lf 133603213598867) (lf 4501428942933745877018) (lf 10939990040) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 1135028616360984732) (lf 13087506460)) (node (lf 936845489248239752) (lf 103916399665309) (lf 139104127393965) (lf 12483084346)) (node (lf 121506572181645) (lf 15638012041) (lf 7986798647) (lf 136355683172466)) (node (lf 12684992683) (lf 8855446076609772716176) (lf 8658067569) (lf 12684992683))) (node (node (lf 84122371432583) (lf 106115288719529) (lf 1859683) (lf 1597603)) (node (lf 1237015) (lf 4362592311) (lf 4722875450107926020144) (lf 14362001475)) (node (lf 53328528777241) (lf 15906513101) (lf 2056315) (lf 53328528777241)) (node (lf 35737416622097) (lf 16443482325) (lf 3227973) (lf 35737416622097))) (node (node (lf 13624500363) (lf 1531963) (lf 136905372803273) (lf 548910)) (node (lf 14429905047) (lf 12953518256) (lf 134706483716307) (lf 133054732320846)) (node (lf 1417379) (lf 1071971074416656582) (lf 4722929499901061201980) (lf 1417379)) (node (lf 1466419) (lf 14430027926) (lf 105562780467216) (lf 1466419))) (node (node (lf 113809185431687) (lf 1126003273486385306) (lf 1071986468854513834) (lf 113261912113206)) (node (lf 50031738707987) (lf 1630279) (lf 139104664576181) (lf 16912449626)) (node (lf 15637749927) (lf 114912858316945) (lf 1056863) (lf 15637749927)) (node (lf 1482805) (lf 68725987057755) (lf 105563317338136) (lf 1482805)))) (node (node (node (lf 1597587) (lf 101167352135830) (lf 6376087639) (lf 123155772080156)) (node (lf 12013723795) (lf 139100906021021) (lf 7584211023) (lf 138550948364346)) (node (lf 990895282651873428) (lf 12175202411205714526218) (lf 66528440295513) (lf 990895282651873428)) (node (lf 15906250925) (lf 50033618214931) (lf 8658034785) (lf 15906250925))) (node (node (lf 900812294115631238) (lf 136901614297257) (lf 827491) (lf 1335386)) (node (lf 118207768879251) (lf 4228309039) (lf 132507057856689) (lf 1597542)) (node (lf 35736342700049) (lf 15906480269) (lf 8255332443) (lf 35736342700049)) (node (lf 106114751766673) (lf 65426915254355) (lf 3318163) (lf 106114751766673))) (node (node (lf 112709673787531) (lf 4501284810151336165402) (lf 131957033337000) (lf 737326)) (node (lf 48930482233367) (lf 1630403) (lf 1126034063570518226) (lf 123159664394326)) (node (lf 1482925) (lf 1071970524325265550) (lf 139104664527069) (lf 1482925)) (node (lf 102816619602099) (lf 66526963769431) (lf 9664413712) (lf 102816619602099))) (node (node (lf 927820697673220230) (lf 35738222026781) (lf 1941613) (lf 12214640694)) (node (lf 102814874558611) (lf 113812943986823) (lf 1135043461982863540) (lf 136354475212896)) (node (lf 12416524425) (lf 132506252353743) (lf 1007711) (lf 12416524425)) (node (lf 16443154611) (lf 68725987057693) (lf 10201284632) (lf 16443154611)))) (node (node (node (lf 10134560903) (lf 1515577) (lf 4722803383716721393744) (lf 136349911810076)) (node (lf 14161436819) (lf 139101174472877) (lf 7449731119) (lf 12885639232)) (node (lf 10335993998) (lf 927853687049044106) (lf 4722911483303528431672) (lf 10335993998)) (node (lf 8707709976289488486540) (lf 133605092909203) (lf 8657838145) (lf 8707709976289488486540))) (node (node (lf 10403029131) (lf 136901614280857) (lf 4353927054535982596166) (lf 16107462768)) (node (lf 100615582834823) (lf 4722659250934311747616) (lf 1085498367919587504) (lf 16643981379)) (node (lf 417827) (lf 4058707078566841466894) (lf 2072827) (lf 417827)) (node (lf 132504104607913) (lf 4353854988144777773078) (lf 3252619) (lf 132504104607913))) (node (node (lf 918828891648401546) (lf 103916399583387) (lf 16040960171) (lf 16107044910)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 1126033512673722546) (lf 133055269191766)) (node (lf 30239724199943) (lf 62128917192783) (lf 1139548161054703836) (lf 30239724199943)) (node (lf 133603213615283) (lf 66526963769417) (lf 133050571571216) (lf 133603213615283))) (node (node (lf 114908697059465) (lf 68723570860061) (lf 16980517101) (lf 136351656640566)) (node (lf 837755303000948874) (lf 963880284776317062) (lf 8121147507) (lf 16643981413)) (node (lf 32438747504683) (lf 123709085556881) (lf 974911) (lf 32438747504683)) (node (lf 12685058197) (lf 123709890863261) (lf 133051108442136) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 4353710855362368028694) (lf 1008927826794610844) (lf 100066027552796)) (node (lf 936828446616682632) (lf 106115557187757) (lf 139104396091597) (lf 117660227125306)) (node (lf 121506572230805) (lf 13490512009) (lf 7986896983) (lf 133057014022256)) (node (lf 837764100167843978) (lf 132506252353681) (lf 2056431) (lf 837764100167843978))) (node (node (lf 11208417415) (lf 106115288719541) (lf 1843420) (lf 12215148598)) (node (lf 117108525703317) (lf 9298010295745849426076) (lf 62129856716849) (lf 136352327729216)) (node (lf 10335993998) (lf 14832738507) (lf 16712106168) (lf 10335993998)) (node (lf 1450033) (lf 14832804051) (lf 3227941) (lf 1450033))) (node (node (lf 13624270987) (lf 9150449853405433594024) (lf 66528037642343) (lf 12214255662)) (node (lf 118209782145171) (lf 106115490054320) (lf 4501537042520553046066) (lf 123159127523406)) (node (lf 1859747) (lf 114912858267791) (lf 2072701) (lf 1859747)) (node (lf 1080961228892078224) (lf 118211594469526) (lf 9664053264) (lf 1080961228892078224))) (node (node (lf 9731956875) (lf 846779546229620890) (lf 15235375275) (lf 105565330604086)) (node (lf 101165338624136) (lf 1745097) (lf 136905641320661) (lf 16107044954)) (node (lf 11879653543) (lf 62128917192721) (lf 1056891) (lf 11879653543)) (node (lf 6863008549520194945170) (lf 4501428942933745811482) (lf 10200924184) (lf 6863008549520194945170)))) (node (node (node (lf 1335435) (lf 100617327796375) (lf 6510338139) (lf 113260167282716)) (node (lf 10134659219) (lf 139100906021045) (lf 1135039063399170220) (lf 131953878499386)) (node (lf 121508719730837) (lf 1663051) (lf 7986667575) (lf 138554706460786)) (node (lf 15906218155) (lf 1728595) (lf 8658067553) (lf 15906218155))) (node (node (lf 92919001325703) (lf 106115288719513) (lf 13060754226330580041762) (lf 13825761358)) (node (lf 47832447000599) (lf 4362592303) (lf 4722875450107657584688) (lf 14362894422)) (node (lf 35736342732817) (lf 14027432077) (lf 8389615731) (lf 35736342732817)) (node (lf 62126769446959) (lf 14832803989) (lf 3293509) (lf 62126769446959))) (node (node (lf 15944059559947) (lf 33539064487979) (lf 136905372803241) (lf 1597486)) (node (lf 118209782145159) (lf 614467) (lf 134706483716275) (lf 136353267253326)) (node (lf 1482915) (lf 936862535504150670) (lf 4722929499900524331068) (lf 1482915)) (node (lf 32439284441139) (lf 118211594469526) (lf 13087408144) (lf 32439284441139))) (node (node (lf 13892722831) (lf 9224218816401005428890) (lf 1126030764565676202) (lf 117659958689846)) (node (lf 10537361555) (lf 56630151028807) (lf 139104933028053) (lf 15033221216)) (node (lf 12416589993) (lf 123709085573321) (lf 1056831) (lf 12416589993)) (node (lf 12416622771) (lf 53332555816989) (lf 13087473688) (lf 12416622771)))) (node (node (node (lf 873787397950750854) (lf 828762948696850582) (lf 6376087631) (lf 10469818396)) (node (lf 14161207443) (lf 106115557138589) (lf 7584210991) (lf 13087801408)) (node (lf 990895282651873420) (lf 13893214411) (lf 66527500640313) (lf 990895282651873420)) (node (lf 12684992653) (lf 133605092925651) (lf 8658034753) (lf 12684992653))) (node (node (lf 900812294652502150) (lf 136901614297241) (lf 860261) (lf 15033720928)) (node (lf 10268893319) (lf 1581121) (lf 132507057660081) (lf 16107044931)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 8255332411) (lf 53328528744465)) (node (lf 132504104607917) (lf 52232641470487) (lf 3309923) (lf 132504104607917))) (node (node (lf 95118293049483) (lf 103916399648939) (lf 136355079848104) (lf 15033172014)) (node (lf 48932092911641) (lf 1663171) (lf 1126034063570518194) (lf 14362124374)) (node (lf 98967590600866) (lf 1712209) (lf 139104664527037) (lf 98967590600866)) (node (lf 100617462112403) (lf 53332287348761) (lf 123154966773776) (lf 100617462112403))) (node (node (lf 1187857) (lf 68723839311931) (lf 68727060930637) (lf 12214648886)) (node (lf 102814874558603) (lf 118210990497927) (lf 1117027414004367540) (lf 138553498501216)) (node (lf 15637881001) (lf 123709085573265) (lf 1007679) (lf 15637881001)) (node (lf 12685090997) (lf 139103322218709) (lf 123155503644696) (lf 12685090997)))) (node (node (node (lf 13355786375) (lf 35737953558553) (lf 4722803383716721393696) (lf 138548935098396)) (node (lf 86321931657363) (lf 139101174472861) (lf 1974511) (lf 123158187999296)) (node (lf 10335993998) (lf 1679437) (lf 4722911483302723125304) (lf 10335993998)) (node (lf 4058562945784431853606) (lf 963886882651390098) (lf 3162371) (lf 4058562945784431853606))) (node (node (lf 11476770955) (lf 106115288604825) (lf 4353927054535982596134) (lf 16241279011)) (node (lf 118207768879239) (lf 4722659250934311682080) (lf 1085498367919390896) (lf 16644595832)) (node (lf 811043) (lf 4058707078016750108686) (lf 16980598971) (lf 811043)) (node (lf 132503030800529) (lf 4353854988144777674774) (lf 3187075) (lf 132503030800529))) (node (node (lf 918828892453707914) (lf 138001394393243) (lf 15906660555) (lf 16241279022)) (node (lf 84122707067016) (lf 1646787) (lf 2007157) (lf 136353804124246)) (node (lf 56628540203047) (lf 53331750412305) (lf 1139548161054703804) (lf 56628540203047)) (node (lf 102816619585683) (lf 66526963769369) (lf 136349106503696) (lf 102816619585683))) (node (node (lf 114910844559503) (lf 35738221977629) (lf 16175177933) (lf 138550679928886)) (node (lf 1286173) (lf 1646665) (lf 8121147495) (lf 16107044966)) (node (lf 32438747488267) (lf 132505178579089) (lf 909407) (lf 32438747488267)) (node (lf 16443220149) (lf 139103322218653) (lf 136349643374616) (lf 16443220149))))) (node (node (node (node (lf 1335431) (lf 4353710854812276670486) (lf 1135030266232471708) (lf 102265050841116)) (node (lf 936845489248256140) (lf 106115557187741) (lf 139104396091565) (lf 12482986042)) (node (lf 103914386186381) (lf 15638077641) (lf 7986896951) (lf 136355548954736)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 2048238) (lf 7315267629))) (node (node (lf 13355901063) (lf 101717107974297) (lf 15101296848) (lf 12483584058)) (node (lf 954862087250813074) (lf 9298023808193998979228) (lf 4722875450107926216784) (lf 138551351017536)) (node (lf 18143888220177) (lf 15906480331) (lf 16712007864) (lf 18143888220177)) (node (lf 35737416622125) (lf 16443416787) (lf 3326245) (lf 35737416622125))) (node (node (lf 11476885643) (lf 9150418326558640242840) (lf 66528037642313) (lf 12482723886)) (node (lf 12282159239) (lf 12953551032) (lf 4501537042520552914994) (lf 13825261646)) (node (lf 10773348927599370633250) (lf 131405666967695) (lf 4722929499901061333084) (lf 10773348927599370633250)) (node (lf 1080969475564863632) (lf 14430126230) (lf 100065222246416) (lf 1080969475564863632))) (node (node (lf 113809185431691) (lf 1126003273486450858) (lf 1126030764565872842) (lf 12214362166)) (node (lf 1269787) (lf 1745101) (lf 136905641320629) (lf 16241279066)) (node (lf 12416524455) (lf 123709085573325) (lf 1056887) (lf 12416524455)) (node (lf 8929043885775664726162) (lf 1810525) (lf 100065759117336) (lf 8929043885775664726162)))) (node (node (node (lf 1597579) (lf 828762948696850582) (lf 6510338135) (lf 117658213859356)) (node (lf 10403094675) (lf 103916399599773) (lf 1957999) (lf 133053390143546)) (node (lf 846763051944411276) (lf 50033081294923) (lf 2039929) (lf 138555109113976)) (node (lf 12685025453) (lf 50033618231379) (lf 8658067521) (lf 12685025453))) (node (node (lf 110511187435657) (lf 136902151184567) (lf 13060808269526108487714) (lf 14362001443)) (node (lf 10268893331) (lf 4228341815) (lf 132507192074449) (lf 1597530)) (node (lf 53328528777233) (lf 15906611405) (lf 8389615707) (lf 53328528777233)) (node (lf 62125695688721) (lf 1098999269653364884) (lf 3342661) (lf 62125695688721))) (node (node (lf 24740957921293) (lf 4501284810151336230954) (lf 132506789159081) (lf 13825065006)) (node (lf 7896026202252887867526) (lf 680003) (lf 134706483585203) (lf 138552290541646)) (node (lf 1417385) (lf 1071971074416656526) (lf 139105067245789) (lf 1417385)) (node (lf 32439284424723) (lf 53332287348821) (lf 113259361976336) (lf 32439284424723))) (node (node (lf 13892706443) (lf 1126002723126591642) (lf 1126029664382959786) (lf 12214550582)) (node (lf 10537361547) (lf 56630687948871) (lf 139104933028021) (lf 131956428636256)) (node (lf 11879653513) (lf 132505178595529) (lf 1007735) (lf 11879653513)) (node (lf 12685058227) (lf 68725718605853) (lf 113259898847256) (lf 12685058227)))) (node (node (node (lf 1105927) (lf 101167352037526) (lf 6376054863) (lf 131951865233436)) (node (lf 12013756563) (lf 139101174472885) (lf 7449927759) (lf 113262583201856)) (node (lf 990895282651824268) (lf 113813212455051) (lf 4722911483303528562776) (lf 990895282651824268)) (node (lf 15906349229) (lf 118211795902611) (lf 8657969249) (lf 15906349229))) (node (node (lf 5033385995) (lf 106115288703129) (lf 65427989127207) (lf 1335398)) (node (lf 12282175639) (lf 35738356260921) (lf 132506789224625) (lf 16107724912)) (node (lf 53330676293657) (lf 1695823) (lf 8255135803) (lf 53330676293657)) (node (lf 132503030833297) (lf 4353854988144777773126) (lf 3342691) (lf 132503030833297))) (node (node (lf 95118293082253) (lf 103916399648923) (lf 16040960227) (lf 827438)) (node (lf 101715094462613) (lf 1728707) (lf 1126034063570387122) (lf 14362132566)) (node (lf 1368103) (lf 53331750412361) (lf 139104664395965) (lf 1368103)) (node (lf 133602945179827) (lf 66526426882073) (lf 9664512016) (lf 133602945179827))) (node (node (lf 97316511015053) (lf 68723570860085) (lf 68727060930605) (lf 131953610063926)) (node (lf 12550627475) (lf 118211393151111) (lf 1135041812513849524) (lf 16107044965)) (node (lf 15637749897) (lf 132505178595473) (lf 974959) (lf 15637749897)) (node (lf 12416622741) (lf 123709890928797) (lf 10201382936) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 66524816023607) (lf 4722803383716721328160) (lf 376867)) (node (lf 117108257235091) (lf 139100905971869) (lf 16175194319) (lf 12885737536)) (node (lf 1261718) (lf 7315497035) (lf 136905641238713) (lf 1261718)) (node (lf 4058562945784431853582) (lf 1089987672217763986) (lf 3293443) (lf 4058562945784431853582))) (node (node (lf 13624254603) (lf 136902151184553) (lf 4353927054535982366758) (lf 16241680498)) (node (lf 118209782161559) (lf 4722659250934043246624) (lf 1085498367650955440) (lf 16913031292)) (node (lf 1368227) (lf 114912858300615) (lf 2056435) (lf 1368227)) (node (lf 132504104607889) (lf 4353854987594686316566) (lf 83572547584016) (lf 132504104607889))) (node (node (lf 1171471) (lf 102816351084699) (lf 15906660523) (lf 16643981358)) (node (lf 101165338640532) (lf 1679555) (lf 68727597867123) (lf 138552827412566)) (node (lf 100616656707719) (lf 62127843434513) (lf 1139548161054572732) (lf 100616656707719)) (node (lf 133603213631667) (lf 67626206978131) (lf 138548129792016) (lf 133603213631667))) (node (node (lf 97316510998665) (lf 35738221912093) (lf 16175177901) (lf 105565599039546)) (node (lf 33537319477275) (lf 7047028807) (lf 8121147479) (lf 16241279078)) (node (lf 102815948431499) (lf 132506252353737) (lf 909375) (lf 102815948431499)) (node (lf 1499191) (lf 139103053717661) (lf 138548666662936) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c460d781b10c91 0x1c442e281ad0b95 0x124424986c68e23 0x1c5627e843a8e27) (w 0x196238bc7110959 0x196a38cc6fd092a 0x1c6638c84910932 0x110238dc1ab057d)) (q (w 0x1114379444182ba 0xf742fb471d8dda 0x1c861b5834e8e3f 0x1c7e380871f0dd9) (w 0x145a391c1b1057d 0x1912392c44509fa 0x12b2393c2ad0556 0x14dc2c147298362))) (q (q (w 0x1bf41b285d68e57 0x1cbe0b382128e5b 0x13f4398c4910b05 0xaac10f82008e67) (w 0xb5416c84668e6b 0x1ce610d82128e6f 0x5239dc01f06a1 0xbc417b82e9062e)) (q (w 0xdac1b882e8862f 0x16e62dd85b886e3 0x16aa2d2c4790b4a 0x11e616d84790b72) (w 0xafa2d5c15d0339 0xfb430b45b9835a 0x9cc30b45bb8dca 0x1cfe05a81228e7b)))) (q (q (q (w 0x1d061b281350841 0xf2a3a1c2b10c91 0xaac3314745817a 0x13fc36b47478552) (w 0x103c368474989fa 0x142436e474b881a 0x1b823a6c7490e02 0x1d2e3a586d30826)) (q (w 0x1d3e27f850d0cf5 0x1d3c36e85010cd9 0x13f428086748ea3 0x19ec28587008ea7) (w 0x111438b47538ea6 0xab415486468e2f 0x50c0f180148eab 0x1d6606581248eaf))) (q (q (w 0x13e23adc2750571 0x6b40ce475d83f2 0x1d8618083ca8ebf 0x14723b1c445087d) (w 0xda41744765888a 0x7923b3c30105f2 0x11ec25c476983da 0x1db623d84668ed7)) (q (w 0x10a23b7c23702a9 0x2e4091477186e6 0x1dd605c811e8ee7 0x2e433647778ca2) (w 0x523bcc11f016e 0x3723bdc6ad0c62 0xaa415e477d8172 0x1e060dd82ca8eff))))) (q (q (q (q (w 0x1a4a3c1c37f0851 0x1a223c2c6870a5e 0x1bd23c3c67f0b36 0x18cc00a47898b1e) (w 0x3cc07a86338d5e 0x1afc00a478b8d0e 0x18a400a478d8c86 0x1ac400a478f8d2a)) (q (w 0x189c00a46358c6a 0x3b407786278d02 0x1e4e0c782a48f23 0x16ba3cac2c70596) (w 0x16be2d382db0b42 0xfe41fa836d05d1 0xba23cbc4250852 0xb223ccc3f907ea))) (q (q (w 0xa6c2b0879b8326 0x1dbe11e876e8f3b 0x1e7e20a84170da1 0x1e86319806f0d85) (w 0x1e8e31a806f0d89 0x8123d2c06f0029 0xd9c17447a78436 0x19ba3d5c6970f53)) (q (w 0x9423d6c66d0826 0x143433247af8396 0x189400a47b18d32 0x2dc06d47b38cd2) (w 0x87c36e47b5845a 0x19ea3dbc6990cda 0x1ee6338866d07a6 0x19c434e821f0de5)))) (q (q (q (w 0x1ef611a82128f77 0x3e43dfc06f0241 0x19ac3cb867c8f83 0x190c3b747c38cd2) (w 0x1dba3e2c2850512 0x1f1e3318625050a 0x191a3e4c0f90029 0x523e5c6630566)) (q (w 0x19a4312866b0f82 0x1f3e296854a8f9b 0xb6a3e8c63102a9 0x50c13347d38b52) (w 0x1dbe29e876f0282 0x1dbc321c64302a9 0x19823eac237047a 0x169a3ebc67d0566))) (q (q (w 0x47a2d0c1470b42 0x1f6607b85a7815e 0x161a3edc4e30a49 0x1ab43e447dd8a7a) (w 0xa2413446318c62 0x1f7e021826e8f93 0x1f6400a47e18242 0x189633186690c4a)) (q (w 0x193a3f1c06f0f1d 0x50c10c47e580de 0x3dc31947e7827e 0x1f8c34b47e981f2) (w 0xb4c16b83cc8fc7 0x199415986488fd7 0x1a8a3f7c7270fdb 0x51a3f8c6990a0a)))))) (q (q (q (q (q (w 0x123c2c345a58b4a 0x1fd627184d48fe7 0x1fde2c785890d49 0x1fe636783730e11) (w 0x1a923fdc4e30a41 0x1bca3fec5910b32 0x1bca3ffc58d0b12 0x1a92400c5910b2e)) (q (w 0x1bca401c69d0b26 0x200e401859b0b2a 0x149c0fe817102a9 0xb22402c18f0a4a) (w 0x202614d8807836a 0x202e2ff858b0bf1 0x201409f81430421 0x201611682c70596))) (q (q (w 0x7ec1d6810d0151 0x203e16982fa901b 0x204635984910d6d 0x1094409c08d1019) (w 0x8b416380e501c6 0x1bfc1c886e2902b 0x9d4139861c902f 0x206e29685829033)) (q (w 0x207634582730c29 0x207e30182810cc1 0x1924410c49b0d2d 0x188432680149047) (w 0x1a64209869a904b 0x1fac3f38014904f 0xeb408280a88fcf 0x18b400a4829811e)))) (q (q (q (w 0xe5c1e3462d8d52 0x58609f81609057 0x12f425d830708a9 0x7cc26481e8905b) (w 0x142428186da8993 0x1bbc2c98706905f 0x77410948019002 0x197a419c0b11063)) (q (w 0x1b8241ac65107a6 0x20de30986f507de 0x20e60c5819708d9 0xe2a41dc32b0919) (w 0x146a41ec2e505ce 0xa0415d483f89be 0x53c0a982469083 0x21161eb851a9087))) (q (q (w 0x912423c1d104a1 0x3ea424c14f02a6 0x574371484b800a 0x744262484d8cde) (w 0x214620687a0909f 0x67a429c1f50549 0x30c00a4855834a 0x7d413448578192)) (q (w 0x744103485983da 0x1b1420a86e090b7 0x16762de859c90bb 0x168e0a380010b46) (w 0x217e3f480690ba5 0x80a262c5730989 0x16042b984c7076a 0x21860d281a0876b))))) (q (q (q (q (w 0x67a431c07901b5 0x9ec3e748658356 0x21a6180880e90cf 0x812435c02706a1) (w 0x874102486d8442 0xd4c434834e90df 0x21c60e5820290d3 0xafa439c2710575)) (q (w 0x87c2fe4875834a 0xa941624877843a 0x53c0a881bb10f3 0x103420886c290f7) (w 0x574102485d90ba 0x21fe110851a90fb 0x152a440c36f05d1 0x514218488384f6))) (q (q (w 0x221603881228863 0x221e023804908e1 0x2226021804508e1 0xafa1dac4df0769) (w 0x11ec234488b843e 0x223e0ae8200911b 0x16042b582730575 0x224e0e882009123)) (q (w 0x12b244ac47b0ab5 0x67a44bc445035a 0x11cc255489980be 0x11c02181209137) (w 0x227e0ae81a0913b 0x157a450c1d10405 0x6e404148a383e6 0x229e1b78350914b)))) (q (q (q (w 0x1b8a454c2710579 0x1e8a455c6ed081a 0x217419b807110a2 0x1a1c206868890a3) (w 0xeac2b048ad81ee 0x16c62de85b0915f 0x1b3a2dec0ad0405 0xdcc21148b189be)) (q (w 0x22d603888249167 0x1c8e2c0856b0e45 0x176245bc2890abd 0x147245cc65b0356) (w 0x6b445c48bb87ae 0x22e638888b8917b 0x12b435284430a41 0x88435248bf8e2e))) (q (q (w 0x230e18a82e89183 0x1a6a462c099078d 0x103434d48c7882a 0x232e17883ca9193) (w 0xe94211833f0795 0x233646583c705d2 0x1a72467c0290795 0x32c1e348c99192)) (q (w 0x1cbe397816091a3 0x1eaa469c4a1069d 0x1eae34b869506da 0x146246ac27b0c11) (w 0x1c43f148d7888a 0x5c422a47e38d2e 0x1a6246cc4b9097a 0x15e443648db879a))))))) (q (q (q (q (q (q (w 0x53c12448dd8b02 0x2386239854691bf 0x13da471c3a505d1 0x2396290852703f2) (w 0x47a473c4df0a31 0x23ae10c88e9812e 0x71e0e4814f038d 0x1c442be856b117d)) (q (w 0xdd434f86a106aa 0xf1c1d3842906e6 0x209c21486970f56 0x10f20e4c8c9118e) (w 0x74426348bf82ba 0x232610d8202918f 0x1a72476c33f0785 0x2372477c40d0846))) (q (q (w 0x23c60ae81c90156 0x1a942908443087d 0xeac324815d11e2 0x15f42bc834f062e) (w 0x2e42f580cb0cca 0x72431480c30fc6 0x105434b869f05d6 0xc5e34d88ef0d2a)) (q (w 0x10fc10d84430a4d 0x16042be8579040a 0x12a622284a891df 0x105434b84a1062d) (w 0x57446e43178d36 0xc5c18c834c91bb 0x18a434a88570d2e 0x1a6c06184150fc6)))) (q (q (q (w 0x5d422943178392 0x1a94314c5210a4a 0xe9c324869f11ba 0x32c33280ab0786) (w 0xdb40e480b90bd6 0x1a5c18b83730f56 0x1a6c206869d082a 0x15f42b584ac862f)) (q (w 0x72405588ee8f57 0x23c60b8852691df 0x57447748f382da 0x69425648ef8c92) (w 0x1a9446e864891eb 0x17ac0e480ab11de 0x199418b82eb0d3e 0x209c0e480cb0172))) (q (q (w 0xc5e1b687a88393 0x1e6e41d81970f35 0x1ea624f83730695 0xf0a413c54308cd) (w 0x104c356883b85a6 0x104c3bd48dd8d5e 0x59c0b048ef8c66 0x23e6397821891ef)) (q (w 0x30408f88fb812e 0x17b42f1801491fb 0x237616b88dc8bc7 0xd0c18b83a50785) (w 0x18b446e8429084a 0x23fe0618633082a 0x24061b6836711c5 0x240e1e0834d084a))))) (q (q (q (q (w 0xd0e21483430785 0x1bc09080491206 0x7d41644903801e 0x54c0e289058596) (w 0xd4042490782a2 0x242603280870372 0xb6c000859d0b51 0xf0c18082f88b3b)) (q (w 0x23fc481800f0852 0x7940f782c68b53 0x73c2d1490b8ed2 0x111445f41cd839a) (w 0x10ac32986e3039f 0x15f42bc890b09aa 0x22fe20a866f0b0a 0x24362ab81fd09f1))) (q (q (w 0x210c0fc816d02a9 0x243e48682c9058e 0x43a45fc50f117e 0x55407780550532) (w 0x139c11f840b014e 0x34290852709c6 0x1b3420a86e880ab 0x5b442181c49223)) (q (w 0x102a489c2c9058e 0x73a48ac289050e 0x193c363857d0af2 0x1b920e7c66b0d92) (w 0x10ac0e78415117e 0x244c48a890b09aa 0xdfc02a8911121e 0xe7c1748381060e)))) (q (q (q (w 0x10a421283a50652 0x3400789030b52 0x32c05c80c311fe 0xe9421240558b0a) (w 0xba42d4c3c7039f 0x52400a48bf8fd6 0x22fc1bd80728293 0xd1e02083470ec2)) (q (w 0x22fe31984150c59 0x48c08f83470851 0x58410c405580aa 0x5b412343478456) (w 0xba247fc2c9058e 0x194090490386fe 0x19bc20a866a921f 0x17bc20a85f2922f))) (q (q (w 0x246e0ef82189233 0x48c48ec0230795 0x154490c0c9123f 0x10a4194842480ab) (w 0x1b0c20986c09247 0x15425089258f3e 0x249e22284ac80ab 0x1744494c1af0341)) (q (w 0x48404881229257 0x24be0ef826e925b 0x8ac16349318b0a 0x1614142826a9267) (w 0x51e2d78146926b 0xb2c2d7c18f058d 0x24e61af84aa926f 0x71249dc4dd0a95)))))) (q (q (q (q (q (w 0x194249ec93702e2 0x81a49fc64f082e 0x104c343494182ba 0x3a430749438d0a) (w 0x15ac15f49458da2 0x104c37149478b02 0x104c32949498dae 0x104c2f9494b8ca2)) (q (w 0x104c372494d8be2 0x7f4153494f8db2 0x166c35349518aae 0xb9c20449538b1a) (w 0xd942104407880e 0x255603781228813 0x14824abc2730efd 0x5d4292495988a2))) (q (q (w 0x157c330495b8a42 0x257e29b86e492bb 0x25862a081df09b5 0x160a4b1c1d50425) (w 0x16342c1496589f6 0xf8a4b4c40d12cf 0x25b629b896b8722 0x25be18783110b39)) (q (w 0x13d2420c58f1081 0xaea4b8c1f3099e 0x16642c149738b2a 0x145a4bbc72712eb) (w 0x6ec25d497989ba 0x74182803492f7 0xe4c1c7859c92fb 0x240e1bc89028b3b)))) (q (q (q (w 0x25fe0f981fd04cd 0x260622283dd0a39 0x156a4c1c5410b0d 0x6401a49858a72) (w 0xd3a4c3c08b010e 0x160a4c4c0490082 0x5cc019498b8936 0x263e111851c931b)) (q (w 0x119a4c8c4fd0b05 0xd424c9c3150902 0x1b4091499580da 0x26660ef84d4932f) (w 0x129a4cdc52f0ca5 0x19408d499d86b6 0x268623d8660933f 0x7b44d1c47f02a9))) (q (q (w 0x2696292895b0c52 0x16442c489a10cb5 0x269e1f6841c9343 0x26a609580ef0c05) (w 0x24ba4d5c52f0cc1 0x1072497c53f0306 0x6e416549ad87d6 0x26c60b28160935f)) (q (w 0xef24d9c29d058d 0xfac2a349b585de 0x26e61f9841c936f 0x19644ddc4970b05) (w 0x19841498602937b 0x19824dfc3eb07da 0x26ac26e84e9136e 0xa1c16349ab89d2))))) (q (q (q (q (w 0x27062988582936f 0x12844e1c53f0b0d 0x271e2508586938b 0x1c644e4c4450e29) (w 0x268c31449cb8cb6 0x36404149a392b6 0x272e4e58658939b 0x107a4e7c06f0249)) (q (w 0x12c429049d186aa 0x125c222899c93a7 0x1054393858293ab 0x276622b858693af) (w 0x14bc2c149db89a6 0x26ac29f89da93bb 0x60c3ab49ab88e6 0x27861d5842493bf))) (q (q (w 0x26ac32a853f13b6 0x3a412849ab8ca6 0x9c1e349db84f6 0x8c1a549e38786) (w 0xd5420d49e5869e 0x27a611a852493cf 0x272a4f5c21b0a31 0x16cc17585b5085e)) (q (w 0xb6c03585ad06a2 0xd8c1b283610b8a 0x195c30f864b06aa 0xd8610d82ca80d7) (w 0x129a1b1c1750595 0x6406e49ed86aa 0x2d44f8c12313df 0x13944d284d693e7)))) (q (q (q (w 0x18844d589a10cbe 0xbe41e149a58a7e 0x13742a349ab93c6 0x162c29f84d313eb) (w 0x279417d49f78cc2 0x27943d242fb8696 0x1e963268621069e 0x11cc29f89d913ed)) (q (w 0xfac297847d0cb6 0x269417484810cc2 0xd6c25549e58c9a 0x27e6284858293ef) (w 0xcac4f284270ca9 0x269432682e9065e 0x27960128160934b 0x27924fdc2110426))) (q (q (w 0x2796108821302a2 0x26724d2c9a50ca5 0x133c31449fd8b16 0x27d62cb89f493ff) (w 0x161c22b89ff09a9 0x2694239853f13ea 0xe6c3d249f58cb6 0x27d23d2c64d05f6)) (q (w 0x1204330852f07d6 0x27fe1d3862893eb 0x19344fa8a0185d2 0x27f432749f5934a) (w 0x27f2501c4a113fb 0xcac3308a030f4a 0x1c644d284730902 0x19544fa865f088a)))))))) (q (q (q (q (q (q (q (w 0x26723d2c6590cb6 0x27b417d499d8b2e 0xe544ce864f0942 0x197c22287a505d2) (w 0x196c38c859713ea 0x19644d284730c9a 0x125c4eb47a58caa 0x8e4114864f0c92)) (q (w 0x274c29289a305f6 0x163424e864d0c42 0x142423d86610a5e 0x279a4d1c6590ca2) (w 0x275e1f5858d081a 0x193c4fac2ef076d 0x268c41a89d705f6 0xe541d386510a12))) (q (q (w 0x11ec23e866105d2 0xe3432687a5093a 0x19542068659134a 0x268e4ff89a48f4b) (w 0x54253806b0cb5 0x11144ce864f0632 0x1c642cb89a30cbe 0x11cc26186210cb6)) (q (w 0xba41cc83a308b2 0x19644d2864d064e 0x14bc1f583e080d7 0xc34035847b0cc2) (w 0x26941c6840d0f4a 0x128417d406b8caa 0x1ae03586528733 0xcae197832b0845)))) (q (q (q (w 0x19344d2806b1402 0xe944e9842288b3 0x116423e82e9074e 0x116603589a50c9a) (w 0xf82195c32b00d5 0xe9421147a5861a 0x1ac195864d05d2 0x1c6422289ed134a)) (q (w 0x197c4d084730cb6 0x161a035c65908b2 0x14fc035832b893a 0x11661ad841a80d7) (w 0x26aa4cec3e70835 0x26124d0c4a10c9a 0x188442b49a389c6 0x26844e146218c9a))) (q (q (w 0x26864e389aa90af 0x198432a87991345 0x2696326858b0b2e 0x274e1ad840f0835) (w 0x149c165817108a5 0x274c1ea85e50482 0x271c32789770c92 0x196428487190cb6)) (q (w 0x14bc1f58651081e 0xc5417d49778ca6 0x275e17484a1062e 0x10a24f6c7190b05) (w 0x248c17449fd8652 0x25dc501c6551403 0x269442b864d0a7e 0x18a24bbc06b0cb6))))) (q (q (q (q (w 0x25dc502c66109c6 0x5ae0b5845292ef 0x2dc10b8a078a4e 0x274c1ea85e5046a) (w 0x196c4d289c50c9e 0x194c1f5865100d6 0x1934501897710ae 0x5ac10b4977940a)) (q (w 0xb6e2d682da934b 0x16b61ad85910835 0x13e24e9c3eb0ca5 0x280e26984db03e6) (w 0x193c18a89e70731 0x193441a83eb0b5a 0x1944209865f0b22 0x16b617787148733))) (q (q (w 0xe6432a89d70c9e 0x111438c864d05d2 0x10ac32c865b0cbe 0x14fc4bb85451406) (w 0xe6632988570ca2 0x10ac38a82eb0785 0x14fc250831508ce 0x197c32682e900d6)) (q (w 0x10ac4bc84d28e2b 0x111427e85910a7e 0x26aa42bc65b0cb2 0x111438c864d0e2a) (w 0x196432d89770cbe 0x25e609482ba8e2b 0x193c17788571395 0x197c32c8835138e)))) (q (q (q (w 0x145a42bc53f0ca2 0x145e22284fd0b22 0x19544ebc7990849 0xe64330871510ae) (w 0x11e21ccc9770c9a 0x26742b04187830e 0x11e44df841a88f3 0x1c564fc865088f3)) (q (w 0xe6442bc49d1385 0xf1c05985e48733 0x163c2c1497787ba 0x28161f5841e93f3) (w 0x18a2504c5930835 0x282e4e184e5093a 0xe62506c32b0c51 0xbbc21d4a0b9416))) (q (q (w 0x283e24e88d88877 0x282439283550cb6 0xfac4e289ab106a 0x197c32c806b0c9a) (w 0x13a433084dd1416 0x1952392c6530732 0xe641d58725084a 0x252c32689a08e4b)) (q (w 0x191a392c53f0e4a 0x11142d649a1855e 0x193c4d5865b0ca2 0x193424784a1093a) (w 0x10ac505865f0cb2 0x16b629f872509a6 0x161a1d7c0a5075d 0x24fa2d6c53f0b5a)))))) (q (q (q (q (q (w 0x1c9a392c64d1356 0xe2a49fc75503be 0x12c18d438b80da 0x1c9a508c46908ce) (w 0xbac4e54a138196 0x13a41fa8984942b 0x164c3308655142f 0x282c32f85ad0b12)) (q (w 0x9a21ccc06b0732 0x12ea2d6c0f1050e 0x27f41744a0b8886 0x28662c5858293fb) (w 0x47c50dc0410245 0x73e0e78398943b 0xe7404a8099023d 0x73e1cc864d039e))) (q (q (w 0x27f250fc22312e5 0x19341cc81cf072a 0x27f6175833a839f 0x1092510c21d057d) (w 0x9410841cf839e 0x8bc2924a238426 0x10c616c8430944b 0xe720f4c14303d1)) (q (w 0x50c0f3439d85ae 0xe7e16b839e83cf 0xc6a0c2c1410309 0xb5c1d0431b85aa) (w 0xbe616982f88743 0x1da20f2c14303c9 0x50c26447698286 0x22e615a88b88993)))) (q (q (q (w 0x243245ac06f1169 0xb34189490d8756 0x10b609e842c8627 0x1f1a09ec13d085d) (w 0x2cc415442f845a 0x1d062cb87408f8f 0x1d6a3b3c2d30ecd 0x1f143ea475b8552)) (q (w 0x1f5611687ca8f8b 0x1022485c1431215 0x13fc1da4a278b2e 0x131628384c4876b) (w 0x1c5a4b4c52f12d1 0xabc10347178922 0x28ae20783bc9453 0x1072166c2cd12dd))) (q (q (w 0x1044210496f8b36 0x26b620689ac945b 0x2752167c2cf0b39 0x10341f1459d8b2e) (w 0x206e2c7881a93ab 0x2602466c7eb1199 0x14342c149818b26 0x28261e98a08945f)) (q (w 0x62d9859f0001 0x5216dc5b305b5 0x53400a413f827e 0x5160a28014829b) (w 0x520a0c1410029 0x52c00a41438286 0x167e31b80148297 0x522d9c63f0029))))) (q (q (q (q (w 0x180400a46378c76 0x18ee32080148c03 0x55200ac5c30029 0x340aa4007800e) (w 0x460088154801b 0x10b20aac62b02a9 0xb4409e442d85a2 0xb46219842c827b)) (q (w 0x25c209ec4330279 0xb640a2442d874e 0x10ce359859e828b 0x18da2cfc6b90b65) (w 0x182c30045b38d6e 0x180635e863a8b87 0x1d6a00ac5cd0029 0x140439a462b8b1e))) (q (q (w 0x18ee144876e8c6f 0x26b231fc5910e2d 0x104c4b646418b1a 0x1cd627e89808e2f) (w 0xd2a3adc4171411 0x8bc322476f85d6 0x19124b6c2af0c92 0x1da24b8c2af0196)) (q (w 0x14e42c349818416 0x28c601182f89413 0x50a519c0210431 0x12f251ac00d000e) (w 0x31c4d84a37865e 0x8624d8c2130422 0x25447c4a3991ee 0x9d43bf4a3b800a)))) (q (q (q (w 0x28fe24288d8947b 0x290626a83a709b5 0x194a521c2230575 0x9a2522c64f082a) (w 0xe40884a4781e2 0x512524c0ef0242 0xb22525c0c70182 0x26c1ce4a4d8532)) (q (w 0x2340fd80a6949f 0x294608f8111022a 0x12f2529c2810579 0x14042c1487590ea) (w 0x44003882494ab 0x8dc0da8a57801a 0x296616382c9047a 0x72c52dc38d09ad))) (q (q (w 0x784060821294bb 0x1ce60e5873894bf 0x27ac165808101c9 0xe2428b83d70bca) (w 0x128432d844509f6 0x27ae26f85870cb2 0x19444d583430b0d 0x19841d283ad13d6)) (q (w 0x197432682e907ea 0x207c2a549eb839e 0xfdc1f389eb0c92 0x197426f86530a66) (w 0xba41fa8661039e 0x9c416449eb8c9a 0xcac4f54a61834a 0x238446c49eb8cbe))))))) (q (q (q (q (q (q (w 0x298e24f858691c3 0x18a24f5c9eb0851 0x19341748a658756 0x295a4f5c32b13d6) (w 0x12f2533c239047e 0xd82534c54d08e6 0x150c3234a6b834a 0x180c1f3854b04f6)) (q (w 0x27ac329853307ee 0x73c32e865f09be 0x193417483f50cc2 0x25c64b8864694db) (w 0x25b6323875512d9 0x191c537c0e907c5 0xf9c2a183910a66 0x203c1a84a718c06))) (q (q (w 0xfdc538865094e7 0x27ac0e7865d0ca6 0x160a538c64d05d2 0x1dc44d54a758a66) (w 0x29b41d28a710c52 0x29c632682e90756 0x209453bc319069d 0x18a41b980c3116a)) (q (w 0x252c39283c713c6 0x27ac2c28a6d14e2 0x193417483a50756 0x27ae23984a68e4b) (w 0x152a536c7c5058d 0x137c29983ef0502 0x31c060882494e3 0x29ee078864694f3)))) (q (q (q (w 0x109253ec4930b05 0x32c1e547258e4a 0x2a06299896494ff 0x27d2541c2230ec9) (w 0x1bc53949f58722 0x1a40914a738006 0x2a1e0248824950b 0xd4a544c5350b05)) (q (w 0x48c1e080c9150e 0x1c8a543c8b50242 0xfbc43347238446 0x11dc23a814690cf) (w 0xb1c0c781c488eb 0x2ac08f44778596 0x2a3609982be9517 0xb22547ca7d0cb5))) (q (q (w 0x1962548c1b5050a 0x14142c14a93892e 0x2a5e26e8524952b 0x71254cc2730579) (w 0x248c3924a9b8456 0x28ee04d8a3a953b 0x7f42b04a9f873e 0x2a8e11682c69543)) (q (w 0x45c08a808f014d 0x63c0b781c4954b 0x205411682c70596 0x2aa61928466954f) (w 0x295a555c13112dd 0xca444a4aad831e 0x2abe24e84cb11b2 0x26fe1f389bf0ac1))))) (q (q (q (q (w 0x236222cc4590cb5 0x193450884670646 0x1792558c49d00d6 0xf1a559c3c70172) (w 0x10041744ab58172 0x13f432c4ab787fe 0x28c651881229573 0xe541d74abb8796)) (q (w 0x4dc2f243af89d2 0xf0c04a839e957b 0x10c45084abf8796 0x39c1c683e29583) (w 0x2b160df82c89587 0x12e2563c2e31421 0x12ea564c3030602 0xf2a565c4bd060e))) (q (q (w 0x2ae44de4acd8172 0xe542694acf8cbe 0x1352568c53909d2 0x12743b54ad389d6) (w 0x12b419081868ed7 0x152a0c3c445094e 0xd6c210432184ea 0x24c64988982894f)) (q (w 0x2ab256ac28904d5 0x158456584eb089e 0x196c23d88950ed6 0x2792556c35506b6) (w 0x1d6a4f2c4f90eba 0x127423d89bf155a 0xf7c20d475b8ca6 0xd6c32c82ef076e)))) (q (q (q (w 0x14ac1cc875b0cb6 0x197429b86470ade 0x194c29786610a66 0x1d6e2b783b687bf) (w 0xe343ad82ef0cb1 0x1944567865f07be 0x2b1c55843df906a 0x193423d88950996)) (q (w 0x14ac19584588eb7 0xf7c1f38acf106a 0x2ab60f781e687bf 0x2b5e1378ac784d6) (w 0x127423d8ac90785 0x2b6e110873495b3 0x61e20d83e9030d 0xd6c0c383dd1565))) (q (q (w 0xbf456c86590cb6 0x194c32586570732 0x1d6a1f4c65d0cc2 0x14ac23c475b893a) (w 0x14bc33085370c8e 0x28541e5447986b6 0x17942da813d0172 0xf6c1ec83dd05b6)) (q (w 0x1ac174831d08f2 0xe5432586570c9a 0xf7c1f4875b0cb6 0x14bc330865f0ae2) (w 0x14ac32985330cba 0x1792035c337159e 0x9ba23cc3dd159a 0x132c267846f0092)))))) (q (q (q (q (q (w 0x209423989850306 0x61c23c82f50b3a 0xd6c03582fd0cb2 0xfa41cd875b0cb6) (w 0x197c19b864b0cae 0x191c1ef85710a56 0x1984299865d0a6e 0x1ae56786530a5e)) (q (w 0x2ac41ca8aaf05d1 0x61e23d864d0732 0xa4c1f4c4cb0ab9 0xb9456c84051422) (w 0x127423d818705c6 0x11e420d41878c9a 0x9aa23cc3e70cbe 0x272a2cec18301ea))) (q (q (w 0xc7416d85b5027a 0x116417483db07b2 0x195c3268399072a 0x14cc32e865f0c96) (w 0xb6e149859c827b 0xb6c412839b12ed 0xb9417a840508b2 0x11e4175813d05c6)) (q (w 0xcdc0c3865b06b6 0x191c29584190cbe 0x197429786610a6e 0xf7c56786530a66) (w 0x2842035c06b07ce 0x25c109413d87d2 0xb6e4818426830f 0x3921efc0e70f5d)))) (q (q (q (w 0xfa616380e31026 0x1166142818104d5 0x11e61728301157d 0x1ac32a87831539) (w 0x14b43d7ca8f0eb7 0x198432f865d09f6 0x196424989909027 0x197c3c1865b1336)) (q (w 0x195440981cf0cc2 0x1e0c547481380d6 0x197c27d806b0caa 0x10943cc86530a66) (w 0x1ac32a88130c9a 0x127456048138cba 0x8424bbc53b08f6 0x23d416449cb83be))) (q (q (w 0x1964222863f122a 0xb9417183550702 0x196c24981cf084a 0x1ebc29b86470852) (w 0x195440986530cbe 0x197c55c875b00d6 0x39404680a880d7 0xa4452b463f81c6)) (q (w 0x1ebe45c82be8eb7 0xb2a409c3f3083d 0xd6c20f48f5837e 0x19409a85c49423) (w 0x1ddc09086210bca 0xf2a50ac651023e 0x140c4dd4a8f85ea 0x8bc16249bb8cb2))))) (q (q (q (q (w 0x85c0f681e8953b 0x30c4124aaf8432 0x27f24f1c9e3078e 0x27f609283cb00be) (w 0x106a558c44b05d1 0xb2a1e7c3f1079e 0xeac47243f18482 0xb9422588e49567)) (q (w 0x2b0647189aa9573 0x1492567c47d0971 0x5b452b4add89ee 0x2b860fa8a5695bf) (w 0x1582571c2410a4d 0x157a572c4830522 0x79a573c4ef051a 0x2ba6133826b012e))) (q (q (w 0x2392575c5030cb1 0x2bb617288e5860e 0x27f2577ca750cb9 0x2b0e06583c71586) (w 0x1492578c1dd0431 0x7f427b4af38452 0x120c150856095eb 0x8cc2934af78a76)) (q (w 0x12ec0b6852695f3 0x2bee23d849d089a 0x192257ec4ef14ad 0x14cc4dd4abd957a) (w 0x7024ddc65d0ca6 0xb9c3924aff8312 0x114452b4b0185ca 0x2c0e24084830e4a)))) (q (q (q (w 0x26fa582c9030ed5 0xa8452b49bf8a7a 0x150c2c34b07853e 0x2c2e29d85869613) (w 0xf9c1f68af70c05 0x27d628189f4961b 0xf0a567c903159d 0x2bca587c3990606)) (q (w 0x6dc2e24af389ce 0x2c461aa835d097a 0x127432d835b1585 0xfac2b785771386) (w 0x196428586450cc2 0x14243284ac39376 0x195432986591586 0xe5417184049587))) (q (q (w 0x12741508b0f0c52 0x120c4d189c30aba 0x148429f8af314ae 0x194432284e312b6) (w 0x2b0c32c85090a16 0x25ba561c06b1376 0x6dc2604b0f826e 0xa6c09886489627)) (q (w 0x7d45838a570c06 0x2c560c88116960f 0x26f258bc1df04d1 0x26f63298ac30a5e) (w 0x2c6627381db09ad 0x2af24dec9bd0cc1 0x2af652b8a670476 0x12e425f847f15bd))))))))) (q (q (q (q (q (q (q (q (w 0xa4c2024adf893a 0x14e427189a30aba 0xb8c17289eb1637 0x194c29b86470c52) (w 0x128c27185210886 0x2b0c32a835b0b06 0x1ac4de89bb1526 0x2b0e243855c93d7)) (q (w 0x1d6a583cabd160e 0x2c44570475b83ea 0x107c23d849d0aba 0x19544f5865b160e) (w 0x138c292895b0a72 0x27ae03589bb137a 0x268c2af819715c1 0x256c29289eb07ce))) (q (q (w 0x26ec4de84e30a72 0x29fc32249bd80d6 0x27ae284850b0ca2 0x293e2698a4f09a9) (w 0x27ea570c2850589 0x27ac32c4b0783be 0x2c46180842893d7 0x26f44dd81cf13d6)) (q (w 0x19844cd84930b06 0x27ae28585829337 0x139c56f4b1d8c8a 0x240c22585210a4e) (w 0x2c04326899b0cb6 0x1ac4de89bb039e 0x14841818a7e9337 0x73c4cd84e314ff)))) (q (q (q (w 0x2c7403589bb137a 0x2a4c38a86591526 0x276426a47158cb2 0x1d6c2ae8b0303da) (w 0x14e438a85370c8e 0x1484329895b0a4a 0x26f403589bb09c6 0xc343b7406b9336)) (q (w 0x62402181848e2b 0x11f425e882708d6 0x12841a784310e32 0x1b4090475b862a) (w 0xedc38a83e08edf 0x1b431081228e2b 0x4d450a85c51352 0x2bac32e46218762))) (q (q (w 0x22d4061882a9337 0xd2c1a782f105d2 0xe344f148b58c9a 0x6340c249a987c2) (w 0x1ac45a864e9377 0x13c429248b5891e 0xc3418c89a889e3 0x1d6c32e8533116a)) (q (w 0xf2a3adc06b0c9e 0x2bba39dc2f70e76 0x13b4314475b8eb6 0x2b8c32448b585ca) (w 0x123c58549a98bca 0x27664cd8aee937b 0x4e42f283f10c91 0x171425b89d10c42))))) (q (q (q (q (w 0x278e035864f06ee 0x274431081391351 0x1c641bb85c513c6 0x1ac327899b0eb6) (w 0xc4a3adc9d90caa 0xefa189c7d30b62 0x39c1a582eb1516 0x4e402b85c48b63)) (q (w 0x2af40528649021e 0x14944ad86030482 0xba426e827101fe 0x198457685470a9a) (w 0xba207fc0e70c9a 0xc342d8454789da 0x14cc32783e107c6 0x1536035848f0722))) (q (q (w 0x3fa2d8c4830ab9 0xdc189831d063e 0xf541f083e30bca 0xf3c20f841b07a2) (w 0x195432586570cc2 0xd5432e83910a66 0x123c32e854d1616 0x266c3ad865115de)) (q (w 0xc1c290403780d6 0xd94097841e81ff 0xde01b86528627 0x27b218fc09304d1) (w 0x197c27d83cf8a66 0xf46329865d006e 0x153617282f1157d 0x1ac32784a111c1)))) (q (q (q (w 0x14ec33084df0a66 0x2ad2325c65d0cbe 0x18842f287c7150e 0x192c1b482e913a2) (w 0x1ac32784a10c9a 0x192e021834e8c43 0x12842a686210b0d 0x1536329806b0c9e)) (q (w 0xe444f384a10e29 0xf442a68651106a 0x13ec32a86530a66 0x193c32e80370cbe) (w 0x137c3e7403780d6 0xa6c14b8a5687a3 0x188617284048a9b 0x1ac32789c5006d))) (q (q (w 0x1c5611782c6806f 0x1f123adc241058d 0xa2416382c90366 0x1f4e181834a8f8f) (w 0x23861cd80c5078d 0x2202390c3150e41 0xe6c1e3488186d2 0x276602481209353)) (q (w 0x9ba4f1c1ef03c9 0xc9447149e783c6 0x19544e9866091c7 0xc640c24a15806e) (w 0x2c344df846708d2 0xf3c24f853b08f6 0x194c4cd865d0862 0x193c01b8a150caa)))))) (q (q (q (q (q (w 0x128450a8a0900d6 0xeea01bc06b0c9e 0x3b408e43cf8722 0x266e3a68582823b) (w 0x21fa50ac0c1023d 0xc5c214487f89be 0x193c01b8b01150f 0x152a01bc64d00d6)) (q (w 0x1534163406b87de 0x154453382c69517 0x13bc2924551890e 0x6d452b8a671527) (w 0x154425e84b902e2 0x197c2cd8649157b 0x19842cb865b0b26 0x12142a34adf8b1a))) (q (q (w 0x11342a685610abe 0x14a2242c64d0896 0x6ec5338a5709de 0x151e25c84bf090e) (w 0x12f42ae81b515f9 0x299c1624aeb8a9a 0x153457584870966 0x2b7c259c547089a)) (q (w 0x164c32f859b0c92 0x163433085970cb6 0x11342a682c88a8f 0x6d45334adf896e) (w 0x154456f84bb0a4e 0x2bae1d582e895bf 0x12142a683290aba 0x193418384b1089a)))) (q (q (q (w 0x295c277855c890b 0x12ec4bd81b50a9a 0x14a42aa82c495df 0x2bbc25a848714ce) (w 0x19242a38adf090a 0x196c2c9865f0b36 0x19542c686610b2e 0x19542cb865b093a)) (q (w 0x2b7e01b84290a8f 0x191c57ec0e90e2d 0x299c4d582850ca2 0x180c32682c90596) (w 0x10941f383f7074a 0x163c3248653096e 0x162432f864d1206 0x2b7c1bf81cf0cba))) (q (q (w 0x19842c5865b0a8e 0x27842904b03806e 0xdc2c4865f13c3 0x196c56f89031606) (w 0x151c32686610b16 0x157a581cb0b006e 0x13ac2ae4b0d89d6 0x12c429d855a963b)) (q (w 0x193448184ed07ea 0x193448184ed0a42 0x240c25789e08963 0x162c2c4865b0cbe) (w 0x3fa2adc0370c9a 0x151a4f0c1cf09c6 0x11ba58fc037084a 0x16142b284310f4a))))) (q (q (q (q (w 0x624329865d0722 0x154c2ab8a670592 0x11e429085270ca2 0x2c7c1f38799060e) (w 0x196c2cc864913c2 0x156c330864d0962 0xdc2a38b0315be 0x240c1fa84248963)) (q (w 0x12c432f85910cb6 0x2c0c56f855b0cc2 0x12c601b864d0a8e 0x158a259cabd0965) (w 0x151e2a8895b0a9a 0x157c294823f0a99 0x80a2a3c547090a 0x19422a8c3c70156))) (q (q (w 0x19140e885510e2e 0x191c10d822f01d2 0x14e429e85250cba 0x121c533455387ce) (w 0x154c2428aef0a52 0x151c1ff83a50c06 0xda41b782e909da 0x196c330849f0966)) (q (w 0x165c2c686490cbe 0x159c326859b0b26 0xdbe2588653006e 0x12c42c587710cb5) (w 0xdbc32a80370cc2 0x1954258864d0f2e 0x64c2ae403786de 0xb1c1d58af486df)))) (q (q (q (w 0x3040f444858a4a 0x48a258c211042e 0x151e32284b3816e 0x20fa2a9c42b0879) (w 0x19122adc57b0ada 0x191c52b82af0456 0x1c5e0fa82870532 0x17923d2c56d07a1)) (q (w 0xabc036812b0a8e 0xa0c14a86470c06 0x193c2e281b914ae 0x107420d835b06ca) (w 0xb1c165818f0ada 0x23c452b4547806e 0xb2c0c7852503fa 0x1e423b483f858e))) (q (q (w 0x2786071812302de 0x20d41ee85e50172 0x274c2a3883f0cbe 0x19422a3c65b0596) (w 0x151c32a483f87aa 0x29ec30145478cc2 0x1794322812b055e 0x48452b8237044a)) (q (w 0x193c2e2806d0366 0x107420d835b06ca 0xdc2b682c902da 0x25b41428a6694f7) (w 0x295c0ca8086957b 0x1794327823d00da 0x4ac1aa835b0b8a 0x180c20e841b025e))))))) (q (q (q (q (q (q (w 0x29ec16081f50e2e 0x196c4e980370ada 0xd9409a841e8e2f 0x9040d985e50b8a) (w 0x29ee01b856d14ce 0xf1406e83a90151 0x3e441280230032 0x1ddc3ec812301e2)) (q (w 0x191415786470172 0xf4c2f28237045a 0xf1632f883507ba 0x2af416489d314f5) (w 0x196c01b8717078a 0xf1632a86610a8e 0x151e0128095027d 0xf2a38bc0c90249))) (q (q (w 0xfac4b7477785ee 0x29ee1f6896e93a7 0x25ba56fc0ed0f65 0x88c33d4aef87e6) (w 0x111c224847495eb 0x11260778ade888f 0xaf223ac5310cc5 0xfdc1744adf835a)) (q (w 0xfb45554b0387f6 0x2a262818a889557 0x2c7e008800d0f65 0x2c7a590c4970ce9) (w 0x124433a4b1f800e 0x12643224b238cee 0x14f42b04b258cea 0x2ca6590866a964f)))) (q (q (q (w 0x482595c53b1129 0x157c33e4b2d81e2 0x2cc60ed8266965f 0x2cbe1f383ef165d) (w 0x2cce07c80f70f65 0x6e459ac23d0595 0x2ce611b82c6966f 0x6cc5264b3b852a)) (q (w 0x2cf61588582949b 0x78c1344b3f892a 0x2d0e14a82c69683 0x2d1614c8295163d) (w 0x22c0bb830b130d 0x287448f8624930f 0x160c32282b10172 0x10643dc83dd0bce))) (q (q (w 0x1d4c208848f0b2e 0x10441ad841b0cf6 0x15ec28d46258b2e 0x19dc3b28674968f) (w 0x2d2633d857b093a 0x2d2e1428283163d 0x2d36135809704cd 0xf3a5a7c18f0979)) (q (w 0x8f458f43cf8a0a 0x55c0d04b51846e 0x2ace559852096a7 0x16e25aac1f303cd) (w 0x7c0a14b578446 0x110c2564b598126 0x15ac10e82ba96b7 0x7bc1534b5d8b02))))) (q (q (q (q (w 0x2d761398b5c96bf 0x1d2c5b0c0c90c69 0x48c09088ad01f2 0x24c0a14b638d12) (w 0x134c0f981e496cb 0x3bc0904b6789b6 0x16042b58a2096d3 0x15e42c0886e96d7)) (q (w 0x324061863290df 0x1b941bb85d296db 0x17ca5b7c1ad0356 0x1c447d4b71826e) (w 0x32c091811f10a2 0x47a47dc74b10ba 0x21445b68b73918a 0x2dd63a5885d00de))) (q (q (w 0x28a40e889c50dcd 0x2ac06487e90d0e 0x5745ba81230242 0x194c45588fb0cde) (w 0x23ee3a5885d0af2 0x2dd60e889c50de1 0x2d8c42e85791452 0x30c3d188fb081a)) (q (w 0x217419b874b0192 0x23ec206865502ba 0x22b45ba820696ef 0x2ddc091811f10a2) (w 0x57442e85790b02 0x2dde47d840d0caa 0x15cc2c08b7504a1 0x8040e886f096eb)))) (q (q (q (w 0xb1c37a821b0a72 0x161c5ba827104f6 0x26430983cd0692 0x214407388ad01da) (w 0x2ddc0558123023e 0x21742bc858102ba 0x23ec20686550e96 0xf3606481228403)) (q (w 0x1c404b83470425 0x32c091811f10a2 0x19c21a3c74b10ba 0x103445583470402) (w 0x4a45ae420191f6 0x19c40778613068f 0x2e406586350bea 0x48c0908b630192))) (q (q (w 0x23ec206874b10a2 0x255a428c2010392 0x184c0d588ab825a 0x1b445680ed0baa) (w 0x21440618123023e 0x19543a5885d0ad6 0x8040e488fb081a 0x6ac09989468403)) (q (w 0x1bbc1bb85d48e97 0xb1a428c1ad0356 0x119a42ec1c502da 0x47a456c4711376) (w 0x30c2f148fb8186 0x7a410949578be2 0x2abc0b0815102ce 0x2d762508b0a9377)))))) (q (q (q (q (q (w 0x157c2ae832f0809 0x2dd60d6877e96c7 0x239a5bbc1af0b91 0x128458448e78e3a) (w 0x2dee0d68a2096f3 0x2b825bec15d087d 0xc0c1e54b7f836a 0x2e0e03181a09703)) (q (w 0x14925c2c49d1159 0x845574b878436 0x10b42ae4b899376 0x10b6135826908b6) (w 0xf1a5c5c1ad033d 0x78447c4b8d8136 0x31c060877a971f 0xc00580ce9723))) (q (q (w 0x2e565c881249727 0x85c10880c716c9 0x2e660ae86ec972f 0xbce24f82f3114d) (w 0x5440a7816510f1 0x84c10880c702c2 0x229e0998b6a90f3 0x2dae21483f7062d)) (q (w 0x2e6e05780b50c65 0x80406f80a5150d 0x294a052cb9b0d5e 0x1bac0528611025a) (w 0x15ac45385f30f2e 0x1abc49282010b02 0x2e6c09140a58826 0x21ba5cfc06d173b)))) (q (q (q (w 0x174c5cf894d015a 0x2962098925014a 0x2241a8817712f9 0x1b45cf849f097e) (w 0x6b45b785d3129e 0x249405281a50356 0x24447740a58826 0x48c0908351004e)) (q (w 0x21be1008055124a 0x1604437805f0341 0x25f616581a50afa 0xa92436c0ad10d9) (w 0x1e5c21283f70a86 0xb1c0c780550b0e 0x104c35783170596 0x11dc0a889250402))) (q (q (w 0x1a6c4be837306ea 0x104c4928201014a 0x2940ae8948814b 0x25264e28924814b) (w 0x84a4bec1ab0579 0x1582474c0c111d2 0x94091448b8916 0x2e5c474863300e2)) (q (w 0x1abc49280a50cde 0x30447740a58826 0x4b444848ef818e 0x25c51c80a49123) (w 0x104c3cf87a1023e 0x2494477812300e2 0x250c44886109473 0x1c43d087e901da))))) (q (q (q (q (w 0x24943cf8123023e 0x1b9c0e889428f3f 0x224649289c516f2 0x1e7c5cd88a71299) (w 0x29410d84130356 0x1e7e0e48a390f5a 0x174c453c3750851 0x104c49282010f3e)) (q (w 0x1b41ba886e8f3f 0x1baa437c9250402 0x14ec44886e7076a 0xed62098925138a) (w 0xed43748b5b0a41 0x253c0d784250756 0x15ac1aa8373062e 0x1eb410d86af0afa))) (q (q (w 0x104c10080550b0e 0x21bc2e98429124a 0x29420982010f3e 0x109410040a59472) (w 0xd4c1b6880e876b 0x128418c8201069e 0xc0c407479f8006 0x2494037879e8f5b)) (q (w 0x168a052c94b014a 0x2662026c04d009e 0x12e2027c53d09c6 0xa442ae45a38896) (w 0x1da40f68a350906 0xb5c04d852512b6 0x1e7e27184d509a6 0xc9e234832708e1)))) (q (q (q (w 0x124c2cc835f0e51 0x21be2c589c08e53 0x12b2448c2ef0675 0x190434d494386be) (w 0x253e5cc86709297 0x81a253c597094d 0x3c408f4a39815a 0x127423f846896b7)) (q (w 0x2e662cc870896df 0x50a5cfc0490635 0x65c13580f90192 0x2e41214ba18ed2) (w 0x2e045d0819b050a 0x1da40c08b6f0c52 0x256c29281ed146a 0x135426982d70136))) (q (q (w 0x2e7c135419b8a42 0x6040c9818f08de 0x11bc01f831a973f 0x12845cf819b0332) (w 0x2dbc2c3862905c6 0x7b451a87690302 0xb5c04d895b0a4a 0xb9452784d509a6)) (q (w 0x28d40c08b6f0c52 0x14944ad876903da 0x1354269809b05ae 0x34003859e807f) (w 0x3400386268337 0x2e7e1598a56949f 0x8dc11e822d163e 0x3400386329743)))))))) (q (q (q (q (q (q (q (w 0x268615989a09747 0x10bc5d2c2b10c89 0xf92217c22d1342 0x219a5d3c5810aea) (w 0xa142174ba989be 0x2752217cba10592 0xa145cf4ba18722 0x445274b9f9696)) (q (w 0x2eae1578ba4949f 0x15040f34bad845a 0x27ba5d7c26b04ca 0x2d458081230152) (w 0xf144df831293df 0x209430189ef0caa 0x2ebc07c80f10ca6 0x296432d85810ada))) (q (q (w 0x64c0d985c50fb2 0x19d24dfca570312 0xacc2bf856d124e 0x2d4442866b06be) (w 0x171c3ec8baf1666 0x62454881b30cee 0x26fc1598b510cf6 0x6941608bad0faa)) (q (w 0x90411b822d085e 0xe941cf442f847a 0x15741d584f48fab 0x34008878e924f) (w 0x29043ae49bf800e 0xfcc3d2475d89aa 0x2bc07b812493df 0x246c26386a294b3)))) (q (q (q (w 0x5825d6c57b0aea 0x3e43c74bb18042 0x62c1344bb381ee 0xd7420f4bb584de) (w 0x1d0e3a1867e976f 0x1fba5dccbb3023d 0x9ba5ddc42f0966 0x2ef610480211766)) (q (w 0x8c1c6839111b5 0x1a8c5d98bad0d36 0x236e10c81cb1236 0x1a6c5d6c3ef0f49) (w 0x9ac147860904e2 0x246c35184df11b6 0x2eec5de82350d4a 0x89c4df85430302))) (q (q (w 0xac433f87ef0462 0x1a62147c42f0c92 0x1fba46dc69f05de 0xa3e217828f016e) (w 0x2b925dec1f504cd 0xa44241853b124e 0xa4413381df124f 0x8c433f89bf0302)) (q (w 0x1fbc1588227046a 0xa3c353853b0c92 0x15d45d0428f885e 0x2efe1488ae8885f) (w 0x13d25e0c3a50739 0x120c23448af915e 0x47c05b86449787 0x2f1614782ab055a))))) (q (q (q (q (w 0x27525dec1ed1779 0x1c9c1474bc7871a 0x13ce45784f28e4f 0x22be1ae83650d91) (w 0x2f261f583ed0c39 0x1a2407c80f70c69 0x2f3623f882c9797 0x2c045e7c0a901b9)) (q (w 0x19445e383c697a3 0x2f4432a83ed085e 0x64010891b0cba 0x89c07385750ada) (w 0x20943298727016e 0x3c430180f701f2 0xa3c1568bc50eaa 0xab452b428f9776))) (q (q (w 0x1c9e0108122885f 0x289a5ddc7350d41 0x32c0914bc58b02 0x181c4d38686978f) (w 0x180c09585e4934f 0x59c5d88bc697a3 0x32c3f380970432 0x16042ba83e29763)) (q (w 0x186c1ee85e097a7 0x1ba41ee85f297ab 0x32c50d8bb097af 0x1d0e3aa87429437) (w 0xcea5d8c903097d 0x1cd432d4bd986be 0x32c50d811e97b7 0x19645ed86549437)))) (q (q (q (w 0x286a5edc65f0bca 0x199250dc0cb123e 0x1d1e3a3867f055e 0x12ea3a0c3dd0e81) (w 0x286c5d24bdd88f6 0x3b447d4ba5855e 0x109c196811697bf 0x2e943e54be187f6)) (q (w 0x3dc47d47cb9436 0x286e06587e691f7 0x2e9611c823f000d 0x47a5f1c5430f95) (w 0xfac4ea4be581f2 0x9940f68bae93ab 0x2fa61cb82e897cf 0x1f9a217c42f137d))) (q (q (w 0x9bc07c80f7119e 0x32c3e5820917c6 0x95c08f42098fde 0x19403487e6937f) (w 0x24743f34be38196 0x2bc408f8beb81f2 0x1f2c3f780cb0412 0x8263f780cb0246)) (q (w 0x2fb602180230fcd 0x7745da8859085d 0x2bc40b385430fde 0x1f2c3f780cb01ee) (w 0x4945f683ca976b 0x2ed43f782090196 0x1f9c467821897db 0x2ed45f680f904be)))))) (q (q (q (q (q (w 0x1f2c3f780cb0412 0x2c7c1598a668413 0x299e11f8239045e 0x9a25dac0230249) (w 0x3245da4bed83ce 0x2ccc1598824976b 0x6245d780f91242 0x8e411788fb0592)) (q (w 0x8243e58a67050a 0x2fb642c8bec97df 0x2fc632982b30cdd 0x2fce41282b30f65) (w 0x2fd632a82b30ce1 0x1ca5a0c5411681 0xfcc3754bf796f2 0x1b2a5e4cbc90c22))) (q (q (w 0x2f2420e48b19162 0x15ec2b6851a97f3 0x156e1ee855a97f7 0x9aa5feca1b17e5) (w 0x2ffe07c81210086 0x14f45ff892117f9 0x1f2c47d82090512 0x197c5d6865c9803)) (q (w 0x102a601c6030cc2 0xf12602c4251246 0x301e2c38581093a 0x301c604cb011809) (w 0x127433b4c078ada 0xfbc2ba8bf50c4a 0xacc33e8bf10c0a 0x302e1d289aa8c4b)))) (q (q (q (w 0x10946028c0d85ca 0x301c15987cd0c4a 0x2ffc143806f001e 0x47c06585870242) (w 0x189647d8bfd01f2 0x2d2610d856d1691 0x30045f786250411 0x19e2312c7cb1242)) (q (w 0x181433d867d175a 0xa1c5d6cc030566 0x2fbc600820904e2 0x32c3128bf10a82) (w 0x24845fe80f9023e 0x992104c7cb11f6 0x8245f3462583da 0x47c09080cb0086))) (q (q (w 0x23ec4908bfd01f2 0x150c42c42098f96 0x15ec2b6887e8f97 0x2f4420e487f87ae) (w 0x1974159867897cf 0xe341c884d917df 0x19dc159865a97fb 0x19b415986509803)) (q (w 0xe4426b865c980f 0x303e5f88c07071a 0x2f4c1f383ef12b9 0x25765f88603181e) (w 0xd4c33a89b50cd5 0x2f4c5fe846308ca 0x181433d83d7165e 0x98c4ae82b30bce))))) (q (q (q (q (w 0x2ac60385810af6 0x2fc408c80f101ce 0x98e04880cf004e 0xfbc232c39117a5) (w 0x2576302867d0cf2 0x197c330887f0cb9 0x15044ae82b30bca 0x2fc413182670a7a)) (q (w 0x8e43e580e701e2 0x301c3f781ed03f2 0x2f4a131c209051e 0x39c078860307de) (w 0x2d64132487f8cc2 0x62443f895d8242 0x19740b6839114ae 0x193429e85410592))) (q (q (w 0x4845ac8268936b 0x2ff660483c496b3 0xb240b68a571522 0x30263f785810ada) (w 0x91c52b84e306dd 0xa3c60482c902da 0x62452b436f8fde 0x79c13382c902da)) (q (w 0x2d6404880f106de 0x2e4c60387ef136a 0x193414782630412 0x138c2ae49b597e2) (w 0x301417286289813 0x3046031833a981f 0x16042bf82ef06be 0x304c4e3866a9827)))) (q (q (q (w 0x300413082b30cea 0x19e41f7896a84c3 0x99c29e85410cfa 0x39c078860504c2) (w 0x6cc2e38bf112ba 0x5b458f8a910312 0x26d415986690592 0x1fbc2c0857504c6)) (q (w 0x8241478b93180e 0x9940498bae84c3 0x6d45ec867684c7 0xcea4aec5810afe) (w 0xd662c0857f06b2 0xc4418782cf076d 0x2cbc1eb8359174e 0x1c5d281f90cf6))) (q (q (w 0x16042bd82ef12ba 0x19cc311828f0bce 0x1fbc33a816d002e 0x2ccc0738209180e) (w 0x171c33780f10c0a 0x17c034866b0a86 0x9841648123110a 0x4021accb330fde)) (q (w 0x49c5e98393009a 0x5c33986230cce 0x224196805c809b 0x1342e380690106) (w 0x19ec1eb8b4709c2 0x2e940b1817307de 0xa241428b4b0cfa 0x19bc1ac82710582))))))) (q (q (q (q (q (q (w 0x3e459980f10c0a 0x86c3f7856d01ce 0xa3c2f38209180e 0x25ec3b28676809b) (w 0x279c26c845f0cea 0x2eb45a3854109ba 0x86c2bd856d1692 0x2e4c3348b6504e2)) (q (w 0x2d2c0ba8289050e 0x48400f80cf012a 0xa14533867b07ae 0x1fbc026811f04c2) (w 0x824603828f0bce 0xf545f3404d97e2 0xa3c2f285810ada 0xacc0788209180e))) (q (q (w 0x11ec2ae4101809a 0x54c0fc81c506b3 0x48c0b6806906de 0x102c48a82610592) (w 0x3c40e782e3084a 0x1fbc07b80f9104a 0x134159856d1602 0xdbc232865c86df)) (q (w 0xacc0738209180e 0x4045fa804d17e2 0x19741c8887e8203 0xacc08085410a7a) (w 0x1345f88209180e 0xfb42128bf48203 0x2fc4301810107ce 0x40602682b301e2)))) (q (q (q (w 0x25ec20584250789 0xe6422f82e305ca 0x279c26e84d908c6 0x5d46018b470a82) (w 0x197c52b809507ae 0xa1414180cf16ca 0x9c455e82870512 0x4845c98261003e)) (q (w 0x1fbc2c0856d023e 0x19341048c070436 0xa3c02682b30bca 0x13415986530202) (w 0x4065ff8b58809b 0x9863f78283173d 0x9843f781b917ed 0x1343f781010596))) (q (q (w 0x47c2a18bf30026 0x7c090436f8242 0x13346074399823e 0x11cc222846f0cf6) (w 0x15fc2b684ab095a 0x49c20f86710cea 0x16042b687790bce 0x2fc41af860507de)) (q (w 0x79c33a8c131802 0x171c335854304de 0x3004143800b0c8a 0x48403780450086) (w 0x1f5c13081bb0372 0xb2c0d282830512 0xe641b787ef009a 0xe661598bfc86df))))) (q (q (q (q (w 0x15b416581bb06de 0xa24143804d0b02 0x1fbc16382610fde 0xf1c603436f809a) (w 0x19cc311838d059e 0xf8c335830f0622 0xede5d385810aea 0xedc19d82ed0ce9)) (q (w 0x171c33583ef06be 0x30042c0857f0c0a 0x12b2176c12300be 0x15fc2b6833b05fe) (w 0xbb217fc35f0b02 0x16042b688850732 0x1fbc3eb801717e2 0xe3c1668ba685db))) (q (q (w 0x180c43f83ef0726 0x3c407386570c3e 0x3dc5f9801717e2 0xf8a166c36f01f2) (w 0x2e9c188830f059e 0x188c339860507de 0x16042ba82cd0566 0x32460387d7002e)) (q (w 0x6ec0dc8bf105da 0x1fbc14482610596 0x2fcc02680e701e2 0x5e1b780f901ee) (w 0x171a166c0630b8d 0x193a167c5c50566 0xbfa187c66b0566 0xe4432e42ff80c6)))) (q (q (q (w 0xbfc1e2887f039e 0x6942c0801705fa 0xbb40648c071802 0x3c414481bb17e2) (w 0x3e407b8bf301ce 0xb2c0dc82cf06de 0x5e3f78261009a 0x97400b89c7061d)) (q (w 0xb4071401786de 0x5c1634261816a 0xb1a00bc7ef009a 0xa34133404d8506) (w 0xbb60b780da859f 0x16a17ec3651409 0xbfe08781130662 0x28aa187c4dd14b5))) (q (q (w 0xaac34d4311815a 0xf54515436f8cde 0xb8c172840a871f 0xe66049811e8727) (w 0x10921dbcbc9106d 0x8fc16544658726 0x150404c84d689b3 0xe0417444e19682)) (q (w 0x1e64202437b86f6 0x187e1d58ab70652 0x11b4235853f0861 0x13dc1728a068caf) (w 0xd5421446738a4a 0x12b241bc4ad0faf 0x6b4254487f892a 0x133421844a98932)))))) (q (q (q (q (q (w 0x257601780dc922b 0x22524dac2890589 0x158244ac47b1542 0x29ba30fc55d0c3e) (w 0x115426049e78a6e 0x10641008b0e940b 0x296e11f89b4940f 0x279a450c0ad1141)) (q (w 0x166c5104a678722 0x2a861c182e894df 0xe7c55f800505f1 0x106410089d2957b) (w 0x2c3e24f84be93a7 0x1c3a570c22f15c1 0x1ffe3ff86f50b26 0x1e264a987890d39))) (q (q (w 0x254e55b82a10ac5 0x8423fac5390fe9 0x4dc5374b2f845e 0x20d641a865494df) (w 0x17a2599c28f01bd 0x149a5a0c69107ae 0x4fc5cb4b47845e 0xf4c1eb85f49693)) (q (w 0x17f41ea86f296b3 0xf742f84b5996b2 0x8ac1654b9f8da6 0x23ae06088ea974b) (w 0x248c212830715d5 0x26c0f44aeb8852 0xe225d3c1f3099e 0x1b725d6c2e505ce)))) (q (q (q (w 0x279a5accb59173e 0x2e9c1094b9f87da 0x1f9c3bd4ba7878e 0xf0c18189aa9793) (w 0x1944065876097a7 0xc1c5a3865f07ae 0x2c04491842905d2 0x32c5d34be78c9a)) (q (w 0x197c328896d144a 0x2f9c32a83dd07aa 0x92c5d587430bca 0x295a4b6c2b10ada) (w 0xb2c0c781fb02de 0x2dc59980e3058e 0x92c14787430c8a 0xabe4b682af0562))) (q (q (w 0xfa4b6c3090065 0x964108403f8a7e 0x3dc5e442598962 0x2cce065875901f2) (w 0x20c25d3c5391811 0x149c5ac48318182 0x19b4155869897cf 0x6ec0da8b1e97e3)) (q (w 0x19dc1ad866a97e7 0x2fde2cb887e97eb 0x2ff60d981b9163d 0x3006481837b0389) (w 0xaf2601c0a301c9 0x300a604c2730262 0x2d43d94c0f8476 0xec40524c13815e))))) (q (q (q (q (w 0x15602a8200814b 0x1f522a3c2d70a8d 0x150c22c47d58132 0x2b9e29e8ae688b3) (w 0x2d425c8c0cb1721 0xb5c4714b51845a 0x304e05b8c1291c7 0x28f22cec5430b39)) (q (w 0x14ec5724c158b1e 0x305e24e8b0a95cb 0x1e7a51ac0111469 0x16241e8479f8a72) (w 0x306620983ce87a3 0x2f7260dc0b51509 0x14ec44a4bdd893a 0x276e29789da912b))) (q (q (w 0xf124fac41513e9 0x1d645ca43c58402 0x28462cb8a10972b 0x250a493c153124d) (w 0x164425449438926 0x2dee1558b7a8953 0x2f32577c13115dd 0x7c1e34bcd829e)) (q (w 0x24260018908983b 0x29c24b2c58912c9 0x165c53e4a718b12 0x307e2c7854a94fb) (w 0x25da567c49d159d 0x164c521497785ba 0x104e20983e09487 0x67a21ac435088d)))) (q (q (q (w 0xaac5104447855a 0x10b629d842c9443 0x1082541c5951505 0xaac5374c218b26) (w 0x308e15685b894df 0x21d259ec5371679 0x14ec09e4c258b2a 0x309e206841c827b)) (q (w 0x119c234804b0635 0x28d60aa8a349853 0xeba56ac53d15a9 0x104450843af87fe) (w 0x13860f184e09423 0x129a555c40d1555 0x16645bd44a78822 0x2f3624e8bcc96f7))) (q (q (w 0x29f24b2c52d12c9 0x16344094a7d8822 0x25de17189769027 0x290a51ec59b1479) (w 0x13f45414a43826e 0x308e2cc8c229507 0x304209ec2d70279 0x103e20782ef06ba)) (q (w 0x13e652084f909a9 0xbfa4e4c4911391 0x2c14a80a101da 0xfb40748ba08143) (w 0x212e001884a85ff 0x304625e819714ad 0x1714214835d0ca9 0x6540cb84c1130e)))))))))) (w 0x304424f8a570c9e 0xb24482828f0456 0xd545d582b10596 0x1857))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,12550848575),(27,6308741166),(31,1121530463943147702),(38,106115422945461),(39,9335174031210079281335),(42,16040599647),(53,38690238463189493299511325),(80,7121258458552978268304),(82,778327),(127,136905573933257),(128,9224245838549129314455),(142,86321730314382),(158,626471110903657152431429091516),(159,873790146729820294),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,2028448957264014187371642338213922),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(170,107214464712872),(176,11275657350),(181,131957033336999),(194,102266125508746),(195,828762947153215635),(205,8929034874177625145458),(227,131954281685136),(228,12885680192),(230,16616688732438838669006218255830958086),(231,133605763907630),(242,837769598330101906),(243,1089971177462849682),(244,1089973376486105234),(256,1835103),(260,14429921343),(300,75869024256231153060970662),(304,101166412406919),(305,56826413423925238221193367),(327,12416393279),(343,5973205051),(358,6715263404610951700495),(359,9335178504020361101482),(360,23757373539),(365,1085491220020101314),(374,6789199049178161004692),(377,1085481323139809415),(380,113263121064070),(381,71938982410396519087276226),(382,316950433158321369041252646929),(383,36876480686282340498366493),(391,1126033509451735123),(392,35666890743346460969328665),(393,38689795628729639024959505),(395,1013426478418354370),(397,113263389532298),(399,9224218816399394660499),(400,38690238463189493366661179),(403,1126030763894612138),(405,2048241),(417,1076484020429799631),(419,3505174140419878133785),(428,1139548161054744764),(432,12953452601),(433,128106058088617),(439,105565330817087),(440,954878033860771985),(445,1013426478418247825),(453,72543814259588907627249807),(455,4353868498392762753046),(457,138553297805468),(460,12013748371),(462,117661972979858),(463,133055135768722),(464,133055269986450),(471,9335146994218279608473),(474,1802335),(475,138553498763357),(482,1135039062526664750),(486,14429569159),(487,4243174525351855054870),(488,563016481593065532),(495,6604632503404632440891),(500,995401632870244488),(504,136902151110809),(515,138553499295900),(516,38689795628729638756548625),(519,33249260505578484384784401),(521,4501419935184466886730),(534,76473708752162177274044570),(535,864790096045735999),(536,1982691),(537,80273610948710),(538,2535600816102142132265419658395682),(541,35667370430758769427931215),(544,35667370426252419142180911),(547,4058576456583313965070),(548,819741454247182390),(556,106115422855322),(562,138553566240924),(570,837769594638655542),(571,1080970025790406800),(572,133055337078985),(578,9298280542512568869048),(581,9335178522163913654445),(595,508960090113040416),(596,4464621031976145002543),(600,8929061902373466046630),(601,12282175630),(610,4280162592940209135666),(612,1130538209128112274),(620,136902151110825),(624,1099011912359174291),(632,136903493353653),(633,75567014414489848808702132),(636,76171551124784806201032882),(651,544999334170386520),(675,116009685147786),(678,1139516821281767470),(680,64987510968256120800862258),(681,8375353294700285845542),(685,37783396492990287110930457),(718,103366643654795),(719,1089951383434608754),(720,15089887040847405711394),(721,9187564047075276095689),(722,307042076661049923723839471650),(723,10336018579),(724,123709488275606),(725,33249260347934903160397866),(726,1126006022265520285),(727,106115221561517),(728,1139548161054310573),(729,1080944184179867760),(732,38689795484596856347287584),(733,1080949679992873053),(734,35666521691354353029759001),(737,702641815480746012),(753,684627416971264024),(768,1116972981198831736),(783,76473782525626574523875516),(784,1008927826257715356),(786,6936818046562083356826),(787,837749804301860922),(788,136905574187208),(789,562985691509096496),(790,927821796849270862),(792,7896048721899956518998),(793,80273610948698),(794,1008886590141939808),(795,544971292731129894),(797,9334921798841869369497),(799,7822248248550802792584),(800,563003285842886688),(801,1135006073687965820),(805,8781587041621250498699),(811,130857723052202),(825,76171514204273408931692711),(904,105562780868657),(905,13825351791),(906,136902151209143),(907,118207835914375),(908,1966191),(909,38688024583651682209234961),(910,1117015860474355808),(911,1117015863091576921),(912,1071970524526157966),(913,36574175435380891769315345),(914,1013422079767216174),(915,11208409223),(916,508963937799643153),(917,38689980154717171209453627),(918,1080943082252017745),(919,824256599552082054),(920,38690127764709004070862910),(921,38690127778219802952974398),(922,4464621029226963206169),(923,137454927315139),(924,100615380738099),(925,1071974922774503559),(926,8855139778499468304443),(927,10268819591),(928,4464621025928226742289),(929,12886425663),(930,118210788794503),(931,105565600006207),(932,14362288247),(933,3505174138770073788433),(934,16644751479),(935,136351656632407),(936,136353804632183),(937,16644489335),(938,12482781247),(939,8965991420966902775942),(940,118209782169742),(941,136902151209113),(942,76171551124784806201073842),(943,34156212980577554080808998),(944,118211527385238),(945,36574359983911165934223398),(946,38690090871220856651710520),(947,1085484072456216710),(948,837771247731761298),(949,139104396050640),(950,9335178533711000649930),(951,13892796561),(952,16175079631),(953,14429659278),(954,14429667481),(955,118211392749703),(956,84672663699510),(957,963850593868234838),(958,118207768854664),(959,4722659249834732945440),(960,132504104665257),(961,16175079625),(962,138550948356154),(963,1008911882130563130),(964,138553499058305),(965,707150362641645626),(966,1134987379708313724),(967,864771402066083904),(968,837755852756664378),(969,9298010295745849467036),(970,9298028310144627409052),(971,139103322104002),(972,1139534415615557826),(973,1135039063399211201),(974,1139548159443738797),(975,1139547611231699126),(976,657604169670803534),(977,8264798949191549976654),(978,4612231017210392862780),(979,6825826766117115576342),(980,1085491219147604166),(981,508963938873507888),(982,128107467563142),(983,72540862415667469425770528),(984,963875885588340800),(985,819735405792378934),(986,869295343665315976),(987,9150548936445525671993),(988,9150593984536427307062),(989,9150593972441799458873),(990,1121496924475826326),(991,13892796555),(992,13893066891),(993,1013409980038627382),(994,7121285487298574753916),(995,9334921798839721664636),(996,9335178507319298637978),(997,102816753819802),(998,6899902018972895789110),(999,4722929496602459209788),(1000,963869287847886934),(1001,8781699632162026373321),(1002,133055739748507),(1003,1843281),(1004,12550611091),(1005,139104933011640),(1006,16980492475),(1007,9224214307851964899467),(1008,1126002723126460555),(1009,864771402401169472),(1010,78624410157102),(1011,7932924192900087103622),(1012,102814740168794),(1013,14430003350),(1014,105565330604095),(1015,12886392895),(1016,1089988770453708864),(1017,2048111),(1018,1139547611231699122),(1019,136352327803005),(1020,9298172437973059895374),(1021,139104933011688),(1022,136352327802993),(1023,138555109933185),(1024,136355549806721),(1025,136354475802753),(1026,136902151168153),(1027,132504104698029),(1028,139104395731117),(1029,1135039057694302232),(1030,121508719665298),(1031,117661167575174),(1032,16107724911),(1033,4612122919273658318877),(1034,1013416031312617608),(1035,133047752777811),(1036,1134992872366907451),(1037,37783285812532993759649854),(1038,837755299443515453),(1039,1134992872366907438),(1040,927847083804196911),(1041,113262583472192),(1042,80273610948654),(1043,1071986468854513851),(1044,121508115734677),(1045,118211795402899),(1046,9150670558927856730280),(1047,133055269232743),(1048,102816686727315),(1049,842274297670213779),(1050,1117015867252219950),(1051,8301611356051391447088),(1052,1126030762283868333),(1053,14430126275),(1054,1080987070167130256),(1055,963823652544299033),(1056,4611978786491785805853),(1057,1116994424628682904),(1058,38690090871222504845148185),(1059,36876480528639309231087642),(1060,1116998273120780461),(1061,102265051635847),(1062,100061598310439),(1063,36876591452328370553446455),(1064,67707557569739948162424879),(1065,9298010295746184970396),(1066,6530642832140206948366),(1067,1990897),(1068,1126002723596443802),(1069,35667554709024130031992854),(1070,8855306453474639970448),(1071,842258352066740240),(1072,6530642832140206915598),(1073,55617118538808251510825103),(1074,33247858395380902785064974),(1075,38690238436167345779466269),(1076,8781614063219014484102),(1077,8781587041617827709063),(1078,36574359866791184122036249),(1079,37783285803525794504884283),(1080,6604465837232668205078),(1081,6973445756352803045408),(1082,4888650045273050192476414616731680),(1083,1116976274834137143),(1084,76169447916704787936460956),(1085,76171218835662161023672476),(1086,35667111987164711735386134),(1087,4722875446807511826479),(1088,1085484072456282306),(1089,38690238463189493366611997),(1090,13892763783),(1091,1126030763894202507),(1092,1126030763894104203),(1093,38690090632502035633012768),(1094,9335178533711000649898),(1095,35667111987164711735410735),(1096,33249260492067685570043918),(1097,35667554709024130099240998),(1098,139104395952309),(1099,316949224232560306154298155055),(1100,5276264235128024588330),(1101,8744333213820420489264),(1102,1400971),(1103,33249260347934903160397838),(1104,292188609098676389906676637721),(1105,9335178522162772746419),(1106,7121204400513036157064),(1107,15101190289),(1108,6973445756352802979872),(1109,4722659249284238778385),(1110,9224444017824461439114),(1111,1080977166776803345),(1112,9298248997517256466510),(1113,132506252443855),(1114,139104932987093),(1115,9335178535359059861691),(1116,131951059542065),(1117,38690090871215907775381529),(1118,1080943079768596527),(1119,927821796849270879),(1120,9150449786876590481433),(1121,954876934080757954),(1122,118207903088787),(1123,36876591452328369479704631),(1124,6825826766117115674646),(1125,118211393167510),(1126,8302003220902328230038),(1127,118208708395143),(1128,14430126263),(1129,114363102478478),(1130,7084252354570109820987),(1131,38690090871222506590363704),(1132,9150670558927856992456),(1133,963875878675734592),(1134,1597535),(1135,9150449853405299318936),(1136,133605092679827),(1137,121510196502728),(1138,9298280542511965020361),(1139,41210611446034043487756844412108013624),(1140,12349530259),(1141,12282282131),(1142,968389382633021643),(1143,963870935705796703),(1144,136901547139241),(1145,16711557289),(1146,132504104665233),(1147,12416508038),(1148,100617260548230),(1149,14429937811),(1150,12282126470),(1151,9150454358654328406168),(1152,8302030244699451285698),(1153,1085491219483205826),(1154,12953493680),(1155,131954348826768),(1156,62871522186868501603516555),(1157,869296994879168658),(1158,136355885326525),(1159,10335953035),(1160,136353267253343),(1161,74962256122560483807133840),(1162,16443531443),(1163,113261912252470),(1164,113259898986520),(1165,1094477526070509718),(1166,118207567487111),(1167,14429634695),(1168,1761415),(1169,1843405),(1170,14362984543),(1171,1139547061408456877),(1172,34156212967058508257304590),(1173,4340792216068984735397028978540558),(1174,1204366),(1175,1094477526070411403),(1176,1094477526070542490),(1177,106115490046121),(1178,8818412964777196601498),(1179,12953518253),(1180,38689795687284129889910801),(1181,9039481125597648486460),(1182,8855486600208983662736),(1183,133602675793983),(1184,35667111987164161644027926),(1185,4722875446807444717585),(1186,963856087936098331),(1187,427877702486589472),(1188,16309207135),(1189,7084112727590109184032),(1190,117657945497624),(1191,1008906378531954727),(1192,9039899997201130422428),(1193,76473561164692741804105885),(1194,13892763787),(1195,5608490317826732245016),(1196,136905573867689),(1197,16712106153),(1198,905307647808536721),(1199,131949650640955),(1200,1094498968359362743),(1201,828762948898046099),(1202,4612231017211601076286),(1203,37783433399996382519738430),(1204,4612217503663067455550),(1205,36876480672772091640733722),(1206,941344690761965702),(1207,3579091739248066830368),(1208,968376184599994414),(1209,4464404833902378024992),(1210,36876591438814822623879230),(1211,1139543762806620361),(1212,38688024583653881836445721),(1213,8892402629997260972201),(1214,38688024583653881232490513),(1215,1126034609567867050),(1216,837771247530205330),(1217,16309403835),(1218,1139544862452711644),(1219,8597119583838369095820),(1220,1071971074416271499),(1221,38690127764698557099524143),(1222,900821639964467334),(1223,38690090871215907842564121),(1224,38690127778218153685532734),(1225,9335178532060927746253),(1226,1071971074416623761),(1227,13892763793),(1228,9224471048769685119159),(1229,74961296599098386415337534),(1230,8154037394664548139088),(1231,84672462856331),(1232,12482764855),(1233,1139547611231781084),(1234,8855486604057274409110),(1235,460560847443929816516740464672),(1236,133605092409491),(1237,968389382431637698),(1238,4722929486155488100384),(1239,106115221495953),(1240,101167352135857),(1241,139101174431901),(1242,1139516821147680944),(1243,106115422945437),(1244,38690238350587407785787421),(1245,8929061901821495361670),(1246,2072687),(1247,103916399648918),(1248,38690238445171796456489019),(1249,1990894),(1250,1990863),(1251,2048207),(1252,544997684231815238),(1253,1094477526137757862),(1254,55919313100224310939861132),(1255,113809789468811),(1256,7711315536895518933024),(1257,4612122917624928018464),(1258,4612235510914348630042),(1259,139103322046658),(1260,13624262795),(1261,4612095880082298912797),(1262,38690238445171796456726590),(1263,8965991420966903046278),(1264,8855306451275616559254),(1265,851282596369686674),(1266,9298276040561604878514),(1267,3468402267056396263453),(1268,136905573720217),(1269,38690127728674708889518135),(1270,8855013683211017109566),(1271,37783396492990287110963229),(1272,84122707067015),(1273,10268868743),(1274,4243215057748501389391),(1275,38689795687284131098124336),(1276,37783433399996382318174270),(1277,101167352135848),(1278,64985445077061444236345423),(1279,1121528262906503368),(1280,123709286842562),(1281,76171551124784806201295058),(1282,74962293209714411527602344),(1283,436899747295928345),(1284,16980533486),(1285,1085498367919128681),(1286,137455665578184),(1287,1117025214578426056),(1288,508960090381475872),(1289,118207633956927),(1290,12282183827),(1291,1139544312227045589),(1292,37783433399998032659595326),(1293,968374534997622918),(1294,1228939),(1295,4464404833902377828377),(1296,4722659247085215547417),(1297,101167352135815),(1298,136905573802167),(1299,4169401061505165950993),(1300,4353697344013394558998),(1301,4353868498943659786262),(1302,4722803380417381130272),(1303,38690127728669760617431095),(1304,113263121064086),(1305,824256598411174023),(1306,98968060395688),(1307,8892402621749313249456),(1308,35666521691353802938302489),(1309,14161469587),(1310,4612122903329330561056),(1311,76473708761184221278085320),(1312,1126033512673747122),(1313,4464548950739855573017),(1314,13825204270),(1315,1126003273486450845),(1316,120956816359563),(1317,124806851911818),(1318,106114483200145),(1319,837768498281513018),(1320,8117522241875204046988),(1321,38690238206454624839532573),(1322,38690127778218153081290807),(1323,98967590600750),(1324,102814606057614),(1325,9335174003719671251113),(1326,1126034063569346611),(1327,133603012305043),(1328,12952510513),(1329,16779190479),(1330,1121528263443390664),(1331,34760085716187645504610333),(1332,4888650036809388863586282358145084),(1333,12952477745),(1334,7121289991997713752188),(1335,436884901674221593),(1336,4612231017210325770269),(1337,8781614063769106317451),(1338,38689980177243965640892478),(1339,1071971074416165003),(1340,100615448510510),(1341,29319919523416563847004189),(1342,4501537040870077489214),(1343,1121530462063894711),(1344,38690090857708407898202174),(1345,4464621029226359300121),(1346,10067517575),(1347,123709286899906),(1348,38689869474257676955795515),(1349,1139516820946223150),(1350,38688024583651682276286481),(1351,118210990096519),(1352,132504104689837),(1353,139104932528309),(1354,38690127751196555317272638),(1355,16711614581),(1356,38688024583653331543785501),(1357,72542670453356750626455696),(1358,1121502422705299632),(1359,133055135768759),(1360,8892285521561663324305),(1361,106115490046105),(1362,66498742345067553988214924),(1363,8855450571411897393296),(1364,9224444023323630477517),(1365,436899197540114461),(1366,1089975025887764626),(1367,8929061901822569136274),(1368,9187564044324886380738),(1369,1135044011537268957),(1370,14430126233),(1371,1139532215182966941),(1372,1135044011537342665),(1373,118211326050454),(1374,8929192522157701841096),(1375,133055337103558),(1376,8154429267762895978690),(1377,9335178535360469106861),(1378,132504104698001),(1379,619043166554678859631886024850),(1380,1085498367919333575),(1381,1085498367919333552),(1382,14430027929),(1383,8892375602350840717506),(1384,1139544311555875029),(1385,9335178534809706602674),(1386,1139516821147566234),(1387,75566792792319196128297106),(1388,1139543211306008777),(1389,4464621029226963197977),(1390,9298280542511964815540),(1391,38689795484596856615723040),(1392,9187347846252058771629),(1393,136904768495769),(1394,139102986395821),(1395,1139547609687875765),(1396,75566792796825545340256426),(1397,134705812611266),(1398,1135044011537080521),(1399,4612122919274195460125),(1400,842273746773524627),(1401,136905506611381),(1402,9150404751430072582169),(1403,139102986281117),(1404,136904768413865),(1405,139104932995241),(1406,4243165518152532975645),(1407,864788446711185552),(1408,123709353361454),(1409,1013431425616593053),(1410,9335137996365679460546),(1411,1094477526137757864),(1412,1949883),(1413,2072814),(1414,9335178534809304006837),(1415,1085495067505451184),(1416,15101141191),(1417,8892393620597372199057),(1418,8117414166480538542228),(1419,9224466514930870706330),(1420,9224493566766748229813),(1421,626472924476854022259514900667),(1422,9335178534810377748661),(1423,819754099772031030),(1424,100063007858742),(1425,131953610055734),(1426,12214722614),(1427,1139540462862303419),(1428,113261912383542),(1429,139104597450972),(1430,12550643854),(1431,1121502422369714342),(1432,9224466514930870689962),(1433,7932942225440269975638),(1434,106114684625049),(1435,106114214731921),(1436,106115490029721),(1437,106115020071065),(1438,38689980154717171209429039),(1439,38690127764709003466596399),(1440,9150422813659485626426),(1441,106115221594269),(1442,7121294492848293650486),(1443,136904768495799),(1444,7158165463545855164550),(1445,7121294495598012334134),(1446,1126003273486385299),(1447,8892402629995650326701),(1448,869296444452053046),(1449,6161707950666083065870),(1450,1103514961828012178),(1451,316949224232357621628863250457),(1452,1117015867252736089),(1453,12550643862),(1454,2072783),(1455,9298023808193931870364),(1456,8265109701964690702432),(1457,76473782561663618685304988),(1458,873796744135131270),(1459,75566829861463123251609746),(1460,10537255051),(1461,1013431426086355101),(1462,118207634554970),(1463,1126032413161791658),(1464,684600475714592801),(1465,14429634707),(1466,38689795484595757036986400),(1467,6862837375892594237487),(1468,1695931),(1469,4169256924873861890073),(1470,35667370430758767548620847),(1471,1085473625619234989),(1472,128107534688406),(1473,33248374904215516744040465),(1474,9224457528623343550602),(1475,16712106041),(1476,8929061901821495361679),(1477,34156212980577554080808974),(1478,118209513701523),(1479,1094475324832505990),(1480,100615448510550),(1481,963870386017198219),(1482,824243403734728790),(1483,873799495061913738),(1484,1135039056150757441),(1485,84122774093914),(1486,84122170114138),(1487,3579091738697908314141),(1488,36876480686282890522845210),(1489,810742502202163290),(1490,106115154444457),(1491,1139547611231781052),(1492,38690238458685343916318749),(1493,12214329403),(1494,1080981022584717456),(1495,56826413423925238221193362),(1496,72846562326919316359364784),(1497,864793943195304000),(1498,118210855911559),(1499,38689205319407381053177873),(1500,864793942859759680),(1501,594269251760900024081905549337),(1502,1126002723596443818),(1503,626473226671194738295756398762),(1504,121510397894802),(1505,9335178532060927467690),(1506,4169401058204953346065),(1507,14429905038),(1508,6752183951195412414550),(1509,1008891537675518010),(1510,136355616522413),(1511,64079709970087546274857096),(1512,702645111263445025),(1513,1049456924771860674),(1514,9150287705671201398812),(1515,1116976276981891161),(1516,34156213111191290666688526),(1517,9150666047626009837614),(1518,139104396050608),(1519,14429692051),(1520,1013422628717961364),(1521,968374534997680271),(1522,12550586507),(1523,8560298174177856389209),(1524,7933050323380091764883),(1525,64986662710813839540240527),(1526,619043166591594869076782170258),(1527,133053121708095),(1528,963875885588070463),(1529,8892199938323725557814),(1530,8855364996965891448886),(1531,4169432588351288246319),(1532,76168082596386720312918048),(1533,544999332492337208),(1534,7121262966551994310710),(1535,137451571470475),(1536,68009899714169130555113640),(1537,828761847775830152),(1538,138553566331036),(1539,117659958689855),(1540,38689205188786497842970653),(1541,8154429271611320893634),(1542,995413729444741314),(1543,1121495823554912392),(1544,596759037696517176897878425646),(1545,84122774093878),(1546,562985691509030944),(1547,2072817),(1548,517963990832963606),(1549,10268844167),(1550,118211594018951),(1551,4612235521359776063548),(1552,4464548966684519170080),(1553,508942495779250208),(1554,4888650045273050160951217225138208),(1555,4722803382617142657056),(1556,9224444023323630354636),(1557,8892199935018545963067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c117851d0cbd 0x177a616c57b0ada 0x258a617c6cf06ba 0x30ac3a14c318182) (w 0x110c21e4c2b8496 0x30ce1258742887b 0x295a61ac1ef0425 0x108261bc22b044a)) (q (w 0x15b4165828f17a2 0x30cc61582af0b02 0xac45e8c6550562 0xb2414c8c369873) (w 0x102c16d4c3b8596 0x8ac007854d1246 0x48c16582c914f2 0x15b461d8c391602))) (q (q (w 0x15366198bab0562 0x2c060f4800502c1 0x1c0a61cc22f0595 0x1c9261ec6cf05de) (w 0x8ac608892306fe 0x15b416582c9120a 0x2f446198bab0562 0x30cc5d582b11876)) (q (w 0x30461658c3297a3 0x304410488910ca1 0x2f4424f86590c9e 0x16042bf854d00be) (w 0xf2a2a6cc2b0562 0x7c10b489185f2 0x30460768a1497a3 0x30ca5ecc2ef17b1)))) (q (q (q (w 0x4fa615cbab1872 0x28b261cc00d02aa 0x4ac3044a2d86b6 0x30fe06081409877) (w 0xabc2bd856d0ec9 0x310e0f782c29883 0x1c3a5e2c2af1789 0x108a622c703088a)) (q (w 0xb9417383a50712 0x312605b811e988f 0x197c2a68c410cb5 0xac432c82b11856) (w 0x119c02581848a9b 0xd842a64c2b88d2 0x30dc16343619866 0x30ce29d855c8a9b))) (q (q (w 0x12c2620c16504b1 0xabc6164c4b82ca 0xac415486491756 0x30b60f78878855f) (w 0x2a2e5a18a8b058e 0x6d461b81bb14ae 0xaa43248bab06c2 0xbca626c2b10496)) (q (w 0x89454542f380e2 0x250c3274a8b82a2 0x148c32f8b5d088a 0x6942b684250aae) (w 0x17140b8865b0cb2 0x192462682c70372 0x119415883610552 0x49c5e28655039e))))) (q (q (q (q (w 0x12c410b80b70bca 0x196c0dc81650b8a 0xaa43248c4d1516 0x180c1258bab06c2) (w 0x16bc52b41cf8562 0xaa43248a8b039e 0x92c1588bab06c2 0x17c5ec87e4839f)) (q (w 0x25c407786510242 0x5942e28217172e 0xb1c0c78a570372 0x19642c0857f039e) (w 0x3134545865b0c9a 0x2eac1b082a90c92 0xaba0e7c24b0562 0x73c117865f088a))) (q (q (w 0x196415486491756 0x73e1588c4d0cb6 0x1b12154c3e707a1 0x84a157c5d506be) (w 0x1232158c52303e6 0x1c2a1b0c469064e 0x18022abc6ff088a 0x16be003800d0022)) (q (w 0x21a20c3c0c1030d 0x1faa3f2c0030632 0x25c6004877b1722 0x1b4a545c1fd058d) (w 0x135a5d5c6e11832 0x137c36f4bc58a7e 0x14e45694bd98db6 0x3136104821295a7)))) (q (q (q (w 0xf1a627c3eb0d4d 0xccc02e4c51874e 0x2b860da8ae08667 0x1982629c0bf0425) (w 0x27be301865513de 0x99a62ac3ef07a1 0x77c3ae4c578a82 0x316e243856098b3)) (q (w 0x317624384f31585 0x272a62fc4451285 0x66a583cb0702ca 0x44300878d09be) (w 0x512630c007001a 0x318e003800d0022 0x4fa632c1d31469 0xd7c3654c678022))) (q (q (w 0x137c3824c698bb6 0xfbc3744c6b8e12 0xc1c3e94c6d8c36 0xa41a847d388a6) (w 0x16042b6831298df 0x31c6218846e8627 0x77c62b4c73861a 0x272c012821298af)) (q (w 0x319410949cb83be 0x1072012c02502be 0x14f42ae4c7596b2 0x249a63cc4f318ef) (w 0x249e142818118ae 0x2f4263dc3d71831 0xc1c2934bd18042 0x31fe0d7894298fb)))))) (q (q (q (q (q (w 0x145a640c0c50425 0xc3c2a54c8387ae 0x11345a3430f87c6 0x321e1e9841c990b) (w 0xb2c212816f07d1 0x8a41198c629913 0x14f414682689917 0x73c00b85e8991b)) (q (w 0xc644ab83c6991f 0x10a41004c9191c6 0x178c4158a009927 0xd3c178806f12ae) (w 0x1cec05285ed0696 0x232a500c201129a 0x280418c8c9112ae 0x12844a680a50e76))) (q (q (w 0x1eac0d785e4929b 0x16fc31485fd088a 0xc5c1ba85f90756 0x25341aa836d06e6) (w 0x246410085ed0bee 0xec406489568f57 0x30406385e2929b 0x3400885e29403)) (q (w 0x1c0a04c91800e 0x318c27c4c958022 0x18b264bc22f0456 0x3266008800d000e) (w 0x326e363815d0cd5 0x191a129c1cf04a5 0x223264ec037039e 0x14f4133488d8a76)))) (q (q (q (w 0x223624e888c993f 0x340038c630282 0xa5c14d81550022 0xacc3314ca1858e) (w 0x14d44234ca3839e 0x11340dd8bdc908f 0xa2464f4ca19942 0x142c0ae8892993f)) (q (w 0x66c64f8a4f0566 0x50c0a084330fea 0x318c1178b1f0436 0x328411c823f02aa) (w 0x329e1448c76994b 0x8fc11c80071949 0x8e411f800d1942 0x8fc11c80111942))) (q (q (w 0x8fc11c8a571942 0x18c3654ca19942 0x32a628586fe994b 0x10fa650c8091941) (w 0x80a21fc15d0a16 0x160a655c1d10a0e 0xfb43194cad8b26 0x18d2657c5c30c6a)) (q (w 0x32c60068011000e 0x32ce2e1812f0029 0x32d6097812b0b7d 0x45c089803b00b5) (w 0x73c283889280b7 0x224e0e788928227 0x10ca65bc00d0029 0x340088cb9800e))))) (q (q (q (q (w 0x32f60ae88929977 0x66a65fc297058d 0x574380419b8022 0x8042c14cc18cf6) (w 0x2c3e1bb8b0e9987 0x942437c1cf10dd 0x6b415c4251839e 0x331e0ed8ad2998b)) (q (w 0x2f0a664c16d1961 0x5e40ce4bc38302 0x33360c08c569997 0x47a667c15d10d9) (w 0x2f40a04cd1803e 0x12642c14cd38166 0x231e1c888c699ab 0x335e283850d0db5))) (q (q (w 0x33662928aeb0a4d 0x1ee184807b0065 0x1c4645e87110d41 0x1c1a66dc16d0385) (w 0x70a66ec5990b2a 0x337e043808502de 0xb6416b82e11405 0x338624a889e9407)) (q (w 0x135a02ac0550b0d 0x6cc1644ce383be 0xbbc24b833a99cb 0x237e0a988de99cf) (w 0x33a609080ef0ef5 0x3c4080c101023d 0x33b6078876e99d7 0x169a677c0f30ef5)))) (q (q (q (w 0x2f644274cf181da 0x213e36f85310db6 0x1b5a679c21b1845 0x14bc3684cf58a16) (w 0x33e660d877a99ef 0xaea67dc0ef121d 0x15bc2a545118a22 0xa1c67545118a22)) (q (w 0x33fe0d28c1499fb 0x163c680c1cf0575 0xe1425e4d0384ea 0x341e0e785829a0b) (w 0xc542364d098a62 0x73c6614d0b88fa 0x10941fb837a9987 0x29041ce4d0d8852))) (q (q (w 0x2bc08e4a4189b6 0x340e10f8d029a1f 0x1b62688c2990fa1 0x13646884d1390de) (w 0x344268ac2c9120a 0x8e42924d11852a 0x162c17e4d1789ce 0x34660558a2885fb)) (q (w 0x94268dc94504a1 0xdec2144d1d84f6 0x348624789c29a3f 0x43a4fcc53113f1) (w 0x14dc3684d238322 0x349e2ca888a9a4b 0x7d4694c1fb01bd 0x34b61d284049a57))))))) (q (q (q (q (q (q (w 0x3022697c1cf0e55 0x14d46834c098b36 0x211e0e788469a63 0x34ce29c84e30abd) (w 0xb1a69ac1d104a1 0x14ec2af4d378436 0xa6c3e84d3983f2 0x34f60d68c149a77)) (q (w 0x194469fc4990dad 0x73c4fc86de9a83 0x8043368d4119ea 0x10a24fcc6990d0a) (w 0x1b642e88d43870a 0x18ac6a2c1ad0356 0x1b7c34c89f90ca2 0x33626a3c7b70d0a))) (q (q (w 0x13026a4c62b0436 0x35146a44987930e 0x1ab434c89f91a8e 0x27e634286df0ca2) (w 0x2c3a127c1cf049d 0xf6c20d4d47837e 0x73c69f858287b7 0x80434285310ca2)) (q (w 0x352636f86d30b1a 0x352e163821b1125 0x1f446a6c239058d 0x34540dd81b51a22) (w 0x353e67a866c9a2b 0x29ac1024d499a92 0x47c02f80ab0342 0x14fc02a4a6b8242)))) (q (q (q (w 0x1e9e05587a69aa3 0x14fc19580551a25 0xed2689c6df1a7e 0x344a6a9c92516d6) (w 0x1a14328866d19ea 0x12646834cf593f2 0x346668c81229a27 0x17440d787710db1)) (q (w 0x346402f806d0342 0x12640e78d13124a 0x74466b8d1382ba 0x109a68cc66d0db6) (w 0x1b6436083730552 0x1b7c36d84950936 0x335c29881cf0b06 0x29aa6aac6df0b12))) (q (q (w 0x3554128857d01ce 0x335c36f8531039e 0x1b422bec6db03a2 0xb4426240eb81d6) (w 0x5f407580010b6a 0x74431786ab049e 0x355436d8531108e 0x14c468c857d02b6)) (q (w 0x2f6436f85890cda 0x9c46a540018dba 0x213a075c6db19ae 0x16842db8cd705a2) (w 0x34dc65e80eb02b2 0x4138827904ee 0x1b7c31786d50dba 0x633686db19ae))))) (q (q (q (q (w 0x3ae36f85311a25 0x94468a89450d09 0x14c4075858b0db2 0x1b6c0e88cd70dbe) (w 0x194467a80010cda 0x1b5c4fc8d490d0a 0x1ab46a98a1881d7 0x9ec3078d150db2)) (q (w 0x335c0008d4101d6 0x14c44fc8d4919ea 0x19b434281cf0dbe 0x166c68340018ca2) (w 0x80469284990a16 0x3ae33686990da6 0x566369859b1985 0x3ae32880eb0d09))) (q (q (w 0x1b5a0adc4ed1101 0xa5c69d40eb81d6 0x73c65686dc849f 0x126428586d30402) (w 0x1b642cb858284ef 0x1a140e782771942 0x3ac36982010002 0x194433684990a16)) (q (w 0x9de274855e81d7 0x183a075c0eb0dad 0x349407542799366 0x127425e40eb8d0a) (w 0xe14262c47b05a3 0x6b40d586d90ba2 0x16540e782b9034a 0x6b416d86d88afb)))) (q (q (q (w 0x157c274819d0d5a 0x74412686db0a72 0x9c40ae8499039e 0x15f4139860f07fa) (w 0x1edc36b815d0c6e 0x3ac34c86510dba 0x67600086850cda 0x11ec2628a171205)) (q (w 0x93c58e87d0849b 0x11ec12681b50376 0x341a126c5390d5a 0x74436d853900aa) (w 0x93436c457d8cda 0x74436d857d0b22 0x6d436c424d8cda 0x1d4412686dc8afb))) (q (q (w 0x3ac00086851a82 0x223c36b424d833a 0x1b5a2d0c66d039e 0x1b642e8806319c2) (w 0x93c0d281bb0372 0x86c0e78d370596 0x168435687970d82 0x432886850cda)) (q (w 0x9340ce875101d6 0x9360ae86d6833b 0x9422d0c49b1a0d 0xc1c3cc45b584e2) (w 0x148421285b78852 0x3ac00086ad09c6 0xff4212419d833a 0x1aae139860f0c5f)))))) (q (q (q (q (q (w 0x346a36ac78313ad 0x744355842507fa 0x1a1434c819d0db6 0x3ae07580010cda) (w 0x224a3dbc2410a49 0x1b6c3368cd7049a 0x25141388846849b 0x93410d89b3058e)) (q (w 0x1a14075819d0db6 0x349400086510cda 0x14c40ac40018d0a 0x194469f874d0d0a) (w 0x267c034877a81d7 0x3ac36f41598236 0x9d41f583d081d7 0x6240c9846c833b))) (q (q (w 0x166c13a8b74849b 0x12fc2448ab0909f 0xdf45504489897a 0x27ea449c489111f) (w 0x166c4e8494583ae 0xfac51e81a514d2 0x1b4c2cd82010da2 0x1a1436f82750a62)) (q (w 0x3bc67c49d1893a 0x8d405b8a5f02b2 0x4e430785f10ba2 0x1b4c4e88131026e) (w 0x19424e8c00101d6 0x1b6434286df1a7a 0xf7c0ac49d193a2 0x8d405b8a5f0426)))) (q (q (q (w 0x4dc09c85f10ba2 0x14c436981cf13a2 0x3ac34286df04ea 0x15c04340eb8002) (w 0x1b5c24c8a8880af 0x1b4c2cd8201039e 0x194407586db0d0a 0x73c54440eb8d32)) (q (w 0x14940f9867282b3 0x7e40fa855c87bf 0x275e27d86da93a3 0x3aa4fcc0b10ef5) (w 0x2a2436d4a199616 0x29ae0eb8ad294d3 0x21fa534c7db14d1 0x1043bd4a89888a))) (q (q (w 0x30443bc81231836 0x17c42e880b703fe 0x4c409b81390c1e 0x166c54486dc9543) (w 0xd6c32881ad0dae 0x1284360849d0db2 0xafc10d8a689563 0x1b6436b81ad1562)) (q (w 0x1a140e7849d0ca2 0x1b4c100848f0b36 0x2a8450c80eb0d32 0x3ae34c80010da6) (w 0x28660f781f50421 0x183a534c74d19a9 0x351415e4a7194e2 0x9d407581cf0b1e))))) (q (q (q (q (w 0x194436f86990d0a 0x1aae355877e9543 0xba2558cb0b1541 0x12745584b0b889e) (w 0x10941c087989563 0x1aaa5bac429163b 0x1a1455886d90b32 0x1aae55080eb0d32)) (q (w 0x1a643558d450ca1 0x240c21446ab81d6 0x300a558c3f71543 0x1e0c3cc4c03844e) (w 0x330e21280ea997b 0x347a66bc23519b1 0x4a42e8860f07ee 0x10a2670c5f10266))) (q (q (w 0x4b43074cf58702 0xba418480dc99f3 0xfdc1fd81050852 0x23aa689c6ad0c1e) (w 0x1468ac18711ee 0x344c07e8d1981f6 0x7fc05b8779143a 0x330c67080eb0002)) (q (w 0x1aac34c80eb0d5a 0x344467287d081d7 0x407582250456 0xb2c0dc8d108d57) (w 0x1aae07586ab058e 0x3392661c22f13f5 0x89411587d1049e 0x93a670c00101d6)))) (q (q (q (w 0x338416382cb0372 0x87c15d4ce181d6 0x252e4a586a69a27 0x1c2a68dc52d0dcd) (w 0x222a692c4ff0a0a 0x19043194d378356 0xc3e297830e9a77 0x34fe1f5852f0a95)) (q (w 0x346a6a0ca110ced 0xbbc2204d1b8a5e 0x307e26e8c1e8883 0x351626784d1007d) (w 0x352638685330dd5 0xca6a5c52f0d35 0xd6c2ec430b8616 0x3522457c8af0b9e))) (q (q (w 0x12643634d499a36 0xc4a6aac49b1aa7 0x162c377431387e6 0x143428486749aaf) (w 0x160c4c58d529ab3 0xfac1ae86c29317 0x12fa6a9c41d0842 0x12fe1bb844d037a)) (q (w 0x2bd643b8af50bcd 0x21de43b88c10bd5 0x23062f582ad0bc9 0x32560aa800d1929) (w 0x356e24083150cad 0x230a432c17910c9 0x167a461c82705aa 0x227a6aec5330b3a)))))))) (q (q (q (q (q (q (q (w 0x87c2dc489f8932 0x125423d86ee9abf 0x68e02f81a29ac3 0x10824fbc1ad13ed) (w 0xa4462d4d63915e 0x126c24a86c89acb 0x177410f85c69acf 0x1a5c03185ca9ad3)) (q (w 0x1a7415686549ad7 0x2094156878e9adb 0x19744fa86589adf 0x174a6b8c6530c9e) (w 0x1c226b9c5df07d6 0xf226bac6170502 0xbbc5be43c985f2 0x344e1398d1296fb))) (q (q (w 0x94262dc2a118b5 0x14c43754d7781d2 0x2a6654c86109af3 0x15a6bdc179088d) (w 0x5145204057836e 0x35fe63289fa9afb 0x35d2677c0f519dd 0x32326bac2bb0b72)) (q (w 0x32da646c00d18ca 0x15a65bc0070022 0x35242c1405786ee 0x360e4e0868c9b03) (w 0x35e26c2c169042d 0xc17c4d798a6e 0x36261488ccc9b0f 0x362e24182a1174d)))) (q (q (q (w 0x21fa6afc5951abd 0x200c2c14435886a 0x363e29b86e09b1b 0x18da6c8c9910dd9) (w 0x4e42e04d9382ba 0x275c36e4d958262 0xd5c1ed49d79a4a 0x8ec273852486af)) (q (w 0x87c1e9851c87b7 0xeb406e4d258b36 0x110628684409b2f 0x3666384852f0dc9) (w 0x366e05a80690235 0x3676335821f0d99 0x28426a7cd591a9d 0x442e14d5987da))) (q (q (w 0x1bfa6cfc00d000e 0x20be41786d70a0a 0x4fa6d0c2ad0579 0x3bc4cf4da381f2) (w 0x1c00885b2933f 0x4c43064da5801a 0x1bdc35a81469b4f 0xb545c241478c72)) (q (w 0x158231cc2d9001e 0x361407146b5864a 0x2e166a586a68def 0x1a6a6a5c5330d35) (w 0x1d0c2c14d859832 0x36ae24c89909b53 0x12ea6d6c3ed0c11 0x62464a4daf832e))))) (q (q (q (q (w 0x19d26d9c1711b63 0x19e26dac5070a06 0x3172654cdb51952 0x1d4c2c14db78536) (w 0x1a3446b86909b73 0xa5c63148d78d16 0x14042d74dbb8536 0x36f611b823d16a2)) (q (w 0xcd26dfca351481 0x1c2203fc08100fe 0x2ce219ac5970b1a 0x2dc10b4dc1852e) (w 0x54c0e24dc382ca 0x2ddc3464dc582a2 0x5c6518c9c96ef 0x1e166bc87849b8f))) (q (q (w 0x27043844d798b06 0x14d4298870c9b93 0x1a4c296868e9b97 0x14bc2e94dcb9b96) (w 0x373e29786e29b9b 0x1b7a6e6cdcd0bbd 0x12542d94cf799ee 0x374e1428ce49ba3)) (q (w 0x37562fc81370d41 0x375e29985370d1d 0x375c34385350dcd 0x17cc29b85e89bb3) (w 0x179c28585f69bb7 0x17cc29985fa9bbb 0x19bc29b86629bbf 0x446318dbe9bc3)))) (q (q (q (w 0x2e8e0088ba29b7f 0x1b326f1c2ef0df9 0x32e26f2c5ef07ba 0xf743484cb9801a) (w 0x17741ee85be9bcf 0x107420f8de506ba 0x37a61148a929bcb 0x31946f5cc95193d)) (q (w 0x17c409a85d09bdb 0x178409a85c09bdf 0x4ac6cf4cb5996a 0xa6c6724df19922) (w 0x17fc1ee870e9be7 0x379e6f385e89beb 0x108420e83eb185d 0x37941f58df4985f))) (q (q (w 0x17fc1ea86de9beb 0x6cc0df8da49bef 0x30be6fa8c2e9bf3 0x2d1a6fac1b909b1) (w 0x28443724dfb82e2 0x37fe1db8c749bfb 0x1c0a3c0c22b0f01 0x17da700c6df0a12)) (q (w 0x18c2e94e0387aa 0x174c4948e058d86 0x1832494cd670dca 0x17fa703c5ef0256) (w 0x35cc09a85f307d6 0x10645ac88af0836 0x38264b2819a8837 0x382e36c84ff0e0d)))))) (q (q (q (q (q (w 0x38362fc812b0c2d 0x152a707c0f104d5 0x2f6636f86dd17b2 0x29a708ca110d41) (w 0x384e0878115075a 0x2e8a161c1b30585 0x1fd270ac299052a 0x54c6db4e17946a)) (q (w 0x127423d8c2a9b6f 0x36de6db84311857 0x36da444c8890fc9 0xa146664db78a76) (w 0x386600f891a999b 0x26b637189ad0e05 0x284270dc5830932 0x2f5c6a94e1d87d6))) (q (q (w 0x37946178d730dd6 0x348e14c8d22985f 0x354e1128a35192d 0x30e26b9c2990585) (w 0x30e66b982c7052a 0x379634584fd0d21 0x51264bc225192d 0x16ba70fc0c5019a)) (q (w 0x1bfa704c6431c12 0x1c2a710c4fb09fa 0x31bc4dd4e238a06 0x26ea637caaf1712) (w 0x389651d8aaf0052 0x2b861178ae11afd 0x1c02713c6411745 0x2b72711ce211c46)))) (q (q (q (w 0x74c5a3845305ca 0x160a56ec22f13f6 0x140c37e4e299c46 0x1b1c28186ca9c57) (w 0x28d400388f89c5b 0x5540038c669c5f 0xa6c2d84c67801a 0x1a0c29b86c28b63)) (q (w 0x38ce4af868c9c63 0x228e0f482971145 0xa6c24184f30b61 0x314427a44f38a76) (w 0x8ac4e5814089eb 0x258464a82d71476 0x11c666846314d6 0x315c29e81df04d2))) (q (q (w 0x5946324a6b8512 0x31464da8213042e 0x2592717c22b1c5d 0x4fc5974e35892a) (w 0x55451a80070022 0x64c0e24e37801a 0x186c1e886189c73 0x17ec71a85fc9c77)) (q (w 0x258a71ac5ff0bf2 0x372c2c149638162 0x125421a84aa9c7b 0x12ae33984b0886b) (w 0x11141b281af10fd 0x270627e89c08ce7 0xa9271fc02902c1 0xb2c49b81b9128a))))) (q (q (q (q (w 0x2c042584945858e 0x6e46cf4b0193f6 0x29d653a86e49c83 0x14b436f4e438e0a) (w 0xb0e14282c29c8b 0xb2c14182851c81 0x10646ff4e41858e 0x2e52723ccb51bff)) (q (w 0x2e560018bd101f6 0x2892724c00301f5 0x2c044fd8c310992 0x13261958857190a) (w 0x2d0c16581bb1601 0x5846188b94990b 0x32c10b83b11602 0x321465a887b1bfe))) (q (q (w 0x293a264c8570992 0x1d04346487b9a0e 0x73c2f485c90d22 0x17e41ea86d88e83) (w 0x17041b28616972b 0x22bc20d84209863 0x2f9c4e28b470837 0x10640b282170196)) (q (w 0x132423b82cb02e2 0x321607787be97cf 0x37fe37e85090db1 0x30c621089b91861) (w 0x30c42ef84090e11 0x102665a841916b2 0x38f2725c89d0309 0x12ac3a08e230e32)))) (q (q (q (w 0x1d065f384c91686 0x12ac43c8dc51885 0x372c26487191c52 0x1a32255c74117ce) (w 0x1a4c2e486070626 0x13243a084ab039e 0x3bc5e88b488627 0x1fac255c11f0246)) (q (w 0x2d22264cc110196 0x12ae52f84ab018e 0xb2c5a181b902a9 0x1d066b98cfb0956) (w 0x2f9e1898879928a 0x2a124ecc06513b1 0x2a543554c43818e 0x189c0e7859f0992))) (q (q (w 0x12546088c4319f6 0x23d46088cfb0b66 0x2f9c6e583131886 0x6cc61682a48993) (w 0xf4254ac7150596 0x1e342e1860107e6 0x38ec30e43f38b3e 0x2d6471a841d0256)) (q (w 0x1a1a616c419076e 0x1a3c348860718aa 0x32c61681cf0d26 0x6cc0df82a5186a) (w 0x2a5416382cb04e2 0xc4e1898be70992 0x1e342e1827b07e5 0x2f8c5e343f38c4e))))))) (q (q (q (q (q (q (w 0x383453e8e068993 0x1bdc0194a95883a 0x2f445a482dd01c6 0x47c091804114be) (w 0x7c406f46f7816e 0x304405b821303d2 0xb2c695879297cf 0x2dc37b8be7058e)) (q (w 0x297c3a080fa8def 0x170c0e58d1c8e83 0x23a410986270f1a 0x47c091804101ce) (w 0x306c3a08be71b96 0x47c09180410dee 0x34ea189c313016e 0x543c683dd026a))) (q (q (w 0x8bc11685e30c02 0x323a0cc110626 0x48401c8e130532 0x8ac116822501de) (w 0x215c20d47939822 0x8bc116841916b2 0x1e4c3a080c7110a 0x2c541644be78626)) (q (w 0xf2c5f34b158532 0x1d0406381230046 0x30ba3a0c3130f26 0x1d0465a822f138a) (w 0xb223a0c313045a 0x23aa3c9c1b51b5e 0x3ea475c00502c2 0x47c0918be78082)))) (q (q (q (w 0x21c1848034985b 0x341c3134c358106 0x190c6f88e269a3b 0x48401d8c350366) (w 0x1c6468e806519f6 0x13245ac874d10ae 0x1d04621878511d6 0x8bc11682250832)) (q (w 0x25923a0c3130456 0x1804313878d039e 0x156c3484d1d8b3e 0x73c2f486930d1e) (w 0x34ae02280728ab7 0x201a69dc38d13cd 0x3bc08f4d738532 0x8b41178e469b5f))) (q (q (w 0x374468e4e278626 0x293c0e78e089ba3 0x1bc7098d670532 0x374407781210072) (w 0x126465c4dd19822 0x35cc52781cf0b06 0x372c11582251822 0xc4c11787411c46)) (q (w 0x2e240914cb99c4e 0x106a713c0cb11d6 0x10246e880c7110a 0x10647138b591972) (w 0x8ac117822d044a 0x10ca20dc7410626 0x304467d8d1d0932 0x23ac68e4cb99886))))) (q (q (q (q (w 0x30d44168065091e 0x32e44298195032e 0x8bc1168ac5037e 0x310c3a083130456) (w 0x310c6e84cb98836 0xedc0368a949a3b 0x156c6e580c10246 0x8ac20d8cb91a3a)) (q (w 0x10645ac821b044a 0xc4c11789d7045a 0x12547044dd18e82 0xec61a81b31bf2) (w 0x37441f980650242 0x32e468e855b1886 0x1d04112822b0836 0xc4c10d822d045e))) (q (q (w 0xc4c11587411c4e 0x2e441e786328627 0xfce06080ab0b3e 0x106e2ee80630d99) (w 0x2c222adcca50bb5 0x6641994741893a 0x1ee00c807a8333 0x338a199c0cb1899)) (q (w 0x2e44a64c4d8a82 0x280605b8a00929b 0x37e2652c2411b79 0x14ec2d84cb98372) (w 0x276e0e789da8b63 0x2cca4b8c00f12e1 0x15044cc4b338762 0x2c662a08b189333)))) (q (q (q (w 0x1c8220bc41719cd 0x128468547218942 0x2e7e2068b9e99c7 0x12fa673cd610ca9) (w 0x54c27944bf893e 0xac611482b089e7 0x282207c49b081d 0x12843f240a182a6)) (q (w 0x211627f88448fcb 0x330a644c23d1911 0x103417e4cc3889a 0x1c6e156871a85fb) (w 0xd5a685c5011a49 0x125c22043578b26 0x30ae29d8c2a8883 0x3162339c5910ce5))) (q (q (w 0x54c62e4c598a82 0x21b6280886c98bb 0x231a63cc53d18f1 0x126c4fb48c78a66) (w 0x34766ae8dd693ef 0x227a69bc2ad1a6d 0x125c5be489f8566 0x35761598d5e96fb)) (q (w 0x222a6afc2ad0571 0x4ec0e64d618556 0x73620683ce8277 0x14421e7c4fd0a39) (w 0x162421a45118ace 0x10362068a80886b 0x25c26dec5811b8d 0xb7c56749718026)))))) (q (q (q (q (q (w 0x32ae0e78caa959f 0x34fa1abc41106ad 0x143446344118b1a 0x27de2cc89f6918f) (w 0x2df269bc5951a6d 0x73c6044b7d8a12 0x34fe2ca8d609813 0x1442449c1b71125)) (q (w 0x1d0418945118af6 0x47c5f581229ac3 0x118c27c4beb91f6 0x30fe0638c3e9b8f) (w 0x85c5bc83df185d 0xa0c62043df8426 0x30be16382cb08ee 0x24f65a3893d0595))) (q (q (w 0x19405b8b5907e5 0x310c20c8121023e 0x280409585c287e7 0x48408f8a1500ca) (w 0x2dc63a4c419886 0x31d620c83b7023e 0x3dc07c8c310f19 0x30c406383de9863)) (q (w 0x358463a841916b2 0xf4c61843df8626 0x3dc07c86010ef6 0x374613084769863) (w 0xc4c63a83df1862 0x374465943df9ac2 0x2dc3ec811f01f2 0x24f41ef4c31996a)))) (q (q (q (w 0xc4c6b089b71862 0x1804643877a87bf 0x310c1f980f901ee 0x1dec4b5859e87e7) (w 0x39c07c80f70fd2 0xedc6a483f31882 0x2b7249ecc430832 0xf7c49e82cb1bf6)) (q (w 0xf7e6b08313136e 0x2d2449ec0f9125d 0x297c4e585411406 0x30c658382ca95bb) (w 0x7121efc31307be 0x304470982c90322 0x89411580f1050e 0x35842048c41845a))) (q (q (w 0xc4c1ef822d045e 0xfcc6e98df08813 0x8941158419076e 0xc4c1ef822d045e) (w 0x82c08f43f38812 0x150c1f980f10b5a 0x325a1f9c3df0626 0xfcc2a081df199a)) (q (w 0x36021efc31307be 0x102638c83f39c46 0xf7c0658beb0625 0x174c1f685c08627) (w 0x10742dd8a2707bf 0x2fae0c68c948b77 0x32bc3bd8ba10b3d 0x3e407384190fd2))))) (q (q (q (q (w 0x31d651a8dea9743 0x1c541158225124e 0x321e1898289058e 0x66c6cf82ff149d) (w 0x16ea17fcba30fa2 0x27822ddc3131b6e 0x27861658b59016e 0x83c04788291145)) (q (w 0x9643da80b7023e 0x6e40b2816f196a 0xb1c14b82cb1366 0x26cc0dc85ba84b3) (w 0x14d417f45bb8626 0x13cc2dd8a4f0336 0x278416589b3190e 0xc4c16382970832))) (q (q (w 0x66c24a8d3085ff 0x9642ddcda5149e 0x321c163829705fe 0x96618984f313ae) (w 0x96411582250b75 0x275c643831309e6 0x96664383131b6e 0xa5c25881651601)) (q (w 0x96411787150596 0x278212cc313190e 0x2e9217fcb59045a 0x89465f48a38372) (w 0x11dc6e18cb493c3 0x2bda5d2c9b30596 0xa7416481c5133a 0x2e94115822d196a)))) (q (q (q (w 0xbfc4e288af1ac6 0x10641898259182e 0x160c29b8ba2933b 0x37cc4518a4f039e) (w 0x123c3a68a6b133a 0xc4c4f082591412 0x267411787da933b 0x314212cc31304b2)) (q (w 0x1b92493c9271c5e 0x1b8c2e986e90ce6 0x64c5f18a9a8ce7 0x31e447d82c70592) (w 0x23a24cec9e10512 0x48c7138b890456 0x48c4ce8a9b8196 0x32c493499d8196))) (q (q (w 0x2f443f3492793c2 0x47c091804111d2 0x38e41644ba58196 0x3ec267829d0aba) (w 0x1f9c60e80210432 0x47c091804117c6 0x14e45d2822b0196 0x249c643c8eb18a3)) (q (w 0x305c5d2822b133a 0xc4c12c8ba5045e 0x249e43385f284b3 0x174a4cec21b1089) (w 0x105a659c5c90a6e 0xbfc28b4cbf80c6 0x1bda17fc6ef0de6 0x137c17f4517845a))))))))) (q (q (q (q (q (q (q (q (w 0x1bb437986f10dea 0x19431a42ff84b2 0x1bde6218121142a 0x30446b0ccfb0c69) (w 0x2f2c37088670c26 0x13237bcc430dee 0x2a446588d63844a 0x219c3094dc38f02)) (q (w 0x63c6588b430dc2 0x1bd426f82c70596 0x9646e186890f02 0x370c28b85f5133a) (w 0x1bd426f86f705fe 0x96437986d30de2 0x2de46958c7085ff 0x95412b80c70242))) (q (q (w 0x248c2468211042e 0xb2c23b828502ca 0x123617f8c2f058e 0x2e8c1f787a512c9) (w 0x9c41428d9f0b5e 0x31c45ff831a8a2f 0x38e42a186f796f2 0x145c16481c50312)) (q (w 0x8ac17f89230e32 0x145e2468c41044a 0x1c243d2cc451175 0x147245dc70f0bfe) (w 0x1c2c38283d70aae 0x86c45d85170bf6 0x2f62246c9d7091a 0x26dc138860f07de)))) (q (q (q (w 0x1b4436f8d49058e 0x271c1c484288a2f 0x150c28b8c4108ca 0x2a9c17f8923091a) (w 0x3714625448d85fe 0x145e24682cb08ee 0x1a4a2abcd070d19 0x3ec09048bb9a0e)) (q (w 0xc641a088eb133b 0x7140c489b788d6 0x62c4db4bd98942 0x12845ec82c910a6) (w 0x119421483890f36 0xc6a4dbc22b1246 0x2f6663884690942 0x52c617c0c71109))) (q (q (w 0x161423582d50636 0x62470980ef17b2 0xb240e28e390322 0x73c4b286429a57) (w 0x34ac14c8a4f0b5e 0x2a9c49189b71822 0x1c64218848d05fe 0x145e28b82250456)) (q (w 0x145c4b2cd070d1d 0x12346e589d70e32 0x2d0449385e0891b 0x145e26f851b07ae) (w 0x145c3838b3f0d21 0x146e62a860e8a2f 0x1b7c36e86d11a22 0x2e8a4dbc271124f))))) (q (q (q (q (w 0x66c32185af18aa 0xa1c1418e41154f 0xb0e16182c704e2 0x31842d788450fa1) (w 0x86c1128b3f9922 0x374c45182c318c3 0x1e416542c3891a 0x2dc11688150246)) (q (w 0x58450c8b009a57 0xb1c16188a31886 0x370e17f848d1a56 0x341c34383ef0c0d) (w 0x31b453386909ba3 0x275c43d4a678dd2 0x32e424a887b9b96 0x22ea636c2c919ca))) (q (q (w 0x275c43d8a4d0a2e 0x89463689b71b96 0xb0c4518dc30436 0x145e17f848d1a56) (w 0x369403681951869 0x259245dc4951ace 0x31b416088bb0a2e 0xb0c6e58dc3044a)) (q (w 0x123462188a31a56 0x367a161c2ff13ae 0x9c41438283154e 0xca246cc61058e) (w 0x205409180191a56 0x145e3c080b70f06 0x145c3c08a910919 0x8940da8b3e891b)))) (q (q (q (w 0x1e0416382c90436 0x22ee17f82c30a2e 0x32624b2c04100e5 0x2a0424d89b78ee2) (w 0x16bc5d18a4f039e 0x2a9e165818f0f02 0x2a0259fcdd107a1 0x1a4c3758c61839e)) (q (w 0x299c3874b3f967e 0x9c459f4a678c36 0x2f440914c6d94ce 0x1832695c0c71973) (w 0x1a0c36188b110ce 0x126c36686cf10cf 0x22c66e589d718da 0x1b7c36e851b0da1))) (q (q (w 0x2d0c21483731162 0x123445d8271154e 0x1b2a28dc2ff0586 0x1a3c21483730b42) (w 0x372c4eb851b0b43 0x146e17f82c3091a 0x21ec6b98b3f14cd 0x21ee1388dcb13ae)) (q (w 0xdcc3fc88670d99 0x26da3fcc4a30852 0x21ec24d87f91ae6 0x8942d08271124e) (w 0x12346e5878113ae 0x146c45d82ff0586 0x2d3407a81428587 0xbfe2c2893504ce)))))) (q (q (q (q (q (w 0x16ba246c3f70849 0x38da28dc2850506 0x16860c782831bf6 0x12c400380111871) (w 0x7bc4fd47f9854a 0x63c23b87f910cf 0xb2c6fd87150b42 0x148a3fcc2c3045e)) (q (w 0x8bc0f781fd1986 0x37ec3fc8b0110f7 0x8bc38a82cb0b42 0x312c16542c38586) (w 0x1fe6163828913c2 0x22c60918965023d 0x160a3fcc7f90585 0x1fe42dd48bb9bb2))) (q (q (w 0x278416382890536 0x327a2ddc9d70586 0x31e42418beb18ca 0x293c6308ba28ff3) (w 0x1fe427985af0336 0xb0c4f085bb0456 0x66c6988a4e924f 0x1c6449382890536)) (q (w 0xb0c4f085bb0456 0x279c52745bb93ae 0x2e8c6cf83911bda 0x32c421283e707fa) (w 0x1e04404819b04b2 0xa246db492793c2 0x1e0449387d0926b 0xb0c4f085bb1012)))) (q (q (q (w 0x12c40b28c668b77 0x1c5416582890536 0xb0c4f085bb045e 0x315c0c48c968587) (w 0x293a258c1df0a82 0x8943218da510de 0x1a2c62f86828b77 0x1a342e489c5124f)) (q (w 0x17224b2c1cf0d22 0x249e348868d124e 0x1b3a4dbc35f082d 0x299e2ef8c451286) (w 0x249c6e485830a62 0x16ec0d98965138a 0xb2416384b1034a 0x34843a682c31266))) (q (q (w 0x16ee16188570586 0x299c499c74d10dd 0x2c1c4e288a3124e 0x69416185bb0582) (w 0x228c49381cf1b92 0x16ec1608b07034a 0x2596161874d138a 0x2c1c4b2887908ed)) (q (w 0x21e62dd82c30582 0x77c2a08285192d 0x2d043b2868a92cb 0x1a163a686850d22) (w 0x24cc36f87a50bfd 0x21bc38747658e9a 0x8b410d86850eca 0x16ec43c82cb12ca))))) (q (q (q (q (w 0x1a32342c2c30e9a 0x1d3434287091a12 0xb0c43c82cb12ca 0x215c1618d210b76) (w 0x3a437145bb8586 0x317c36146858c2a 0x14dc37486e50dc6 0x28242478d071966)) (q (w 0xb2c0d289270e9a 0x2714535822b1146 0x1d962dd82c31412 0x69452781b3124d) (w 0x1b4442286e88f4b 0x13744cd8ddb0a6e 0x21160e781c50b62 0x1e9442281b31b7d))) (q (q (w 0xb1c164821b045a 0x29ac24789e10a72 0x16ec1618a09138a 0x243421247a58eca) (w 0x36ec6588a3509aa 0x9643b287a50536 0x16ec4f082c30a72 0xb0c2dd8a09093a)) (q (w 0x180c62a86528587 0x50a2ddc65d0cc2 0x125c364476583ba 0x160c389c7130dfa) (w 0x179426f8c828f4b 0x197c33086510cb2 0x295a422c65d0cb6 0x21e664e8283050a)))) (q (q (q (w 0x249e32e89ef006d 0x24ce37684970d89 0x197a422c2c31089 0xb1c13882c30b76) (w 0x31022ddc845045a 0x5b41128a570366 0xb0c2dd8287058e 0xb2c1428c368b77)) (q (w 0x327416185bb0592 0x25b407245bb8586 0x21e42a648458852 0x2a4464e454d8f02) (w 0x16ee16185bb0a9a 0x12c616384b10591 0x12c625889651861 0x21e637a83d30dbd))) (q (q (w 0x16ec16184b11939 0x16ee47386f48963 0x12c2473c52d0e11 0x16ec3794965974a) (w 0x16ee71186f10dde 0x2f8c1e38c47073d 0x32c2dd812311f6 0x25942ddc21b0962)) (q (w 0x2e924b6cb7904b2 0x25b41e284190b76 0x2b721e2c4b116f2 0x77c2a08ccd192e) (w 0x2f5430943c5878a 0x1f3e1f787ce8b77 0x25b630a8ba90dc5 0x185c13d87cf0dc9))))))) (q (q (q (q (q (q (w 0x24dc48382a48f9f 0x235a4a2c2c7128a 0x388c10d868f09be 0x388c4378965078a) (w 0x372c711855711af 0x25b43454557878a 0x1f3c346496d8dfe 0x25b4248870518d6)) (q (w 0xaa22abc3c50aae 0x12440ac42a984f6 0x1c2438186930e1a 0x155e1e285570f9f) (w 0x1a2c4b6c7850e65 0x94452e89e693df 0x14c403586e294af 0x295a035c61504f6))) (q (q (w 0x1b8c03583ef09ba 0x13f430a827b0d0a 0x34844f7853110de 0x12c429f89650412) (w 0x1a32035c3c50aae 0x1ac4e0c6fd1382 0x12c44b282091a42 0x1c0a035c3c50aae)) (q (w 0x824035870912da 0x1ae1e284b112ca 0x27b22abc71911ad 0x388c2ab868d039e) (w 0xf143e783c51b96 0x1f3e27e886e8aaf 0x32c091891d1161 0x1f3c65d88b1949a)))) (q (q (q (w 0x8ac11289c513de 0x8244e084b10412 0x12c4690806b174a 0x177a46bc3c50aae) (w 0x69432181b91286 0xb1c1658937052a 0x177c0d28942923b 0x354c14c8a4d0592)) (q (w 0x3114367891d0456 0x14fc4e288d70e12 0x38a2035c06b0aae 0x73c38387010922) (w 0x1c3c1e286910a62 0x23ac616406b80d6 0x12c44a2822b0196 0x354a1e2c3c500d6))) (q (q (w 0xf145d2822b1162 0x12c4035853f138a 0x1fac2d4837a80d7 0x155e3a0806a878b) (w 0x2a6a2d4c2251685 0x1ac42b84b10aae 0xb1c11587f880d7 0x12c603582891ac6)) (q (w 0x12c42abca6b1305 0x2a6c16144b180d6 0x1b8a3fcc4b1193a 0x235e34588b18a6e) (w 0x16c46318a3509a9 0x2e9416148eb8a72 0x321a48ec4b1193a 0xb0c3fc891d0456))))) (q (q (q (q (w 0xb0e258806b193a 0x12c634485350de1 0x1a423fcc5350d19 0xfb4374491d8a6a) (w 0xb0c60b806a928b 0x25960ee8c808587 0x20ea4b6c2091749 0x5041b0483b85ae)) (q (w 0x27061ad841686c3 0x308a4f6c74d1b01 0x16cc2f189ef8446 0x289c2e54a5d8f1e) (w 0x2f6a533c2ad0d42 0x106453386490446 0x26e43044a679182 0x207c49349b98d4e))) (q (q (w 0x299c67d89b9055a 0x1942e549278832 0x249c09a81370242 0x249e6b788c101f2) (w 0x27b20b4c16902c1 0x10645ac89270e32 0x4d42e549b98586 0x26e641889b893db)) (q (w 0x29ae38c87431c79 0xb0c49380c115e1 0x29ac4dc83f311ee 0x2d643a682c30e32) (w 0x4dc2f443f38832 0x12442fb49b98cfe 0x30447b891a94d7 0x297e49e8d6f14be)))) (q (q (q (w 0x246a54dc3f30586 0x2972553c1df0e5e 0x118c4984add927a 0x2cfe51d809112c2) (w 0x2a6c01b8aa715ba 0x2a6e1f982c31306 0x1a2c2f482230e69 0xb0c0e7867f0d1a)) (q (w 0x1cd438c8d788e6b 0x2a6e3a68a9b15bb 0x24f450081370f1d 0x35e25a0caa70182) (w 0x26e40e78d210e9a 0xb0c54d83f31682 0xccc0ee892687e7 0xfcc16188c107ba))) (q (q (w 0x249e06288f88667 0xccc2044a9b83ba 0x77c06588f88667 0x290a199c3f30666) (w 0xccc56e43f384ea 0x1a7c1f985f695bb 0x2b746f284fd0e06 0xcce19987350586)) (q (w 0xa3c5f288311add 0xb0c19983f3816e 0x1a84156865a8e6b 0x20cc47b8af09063) (w 0x1cd420448338162 0x1cd645482688813 0x2d2247bc0bf1791 0x1504501814518b2)))))) (q (q (q (q (q (w 0x102405b8aa69407 0x1f3c33f43338666 0x1c0a204c69f0d4e 0x160c6f284fd109e) (w 0x10ca3e7c2c30812 0x18542eb88fd19f6 0x1f3c09881391322 0x1e1464e82c30812)) (q (w 0xb0c19987430e32 0x13f438c8d828813 0x1d0c20487090dfa 0x1a62199c3330586) (w 0x102605580cb039a 0x1cbe0ee872f15e1 0x1f3e09280651ade 0x299c3e784090d35))) (q (q (w 0x10261618bb30d46 0x4842e580651add 0x2ecc204813511fa 0x2ecc62482c31182) (w 0x25b434c44098586 0x1026161840907a6 0xb0c2bd898f1181 0x10241568659088a)) (q (w 0x20d21f9c2c307e6 0x102415683f312da 0xfce1618a5f0832 0x14f413582911919) (w 0x1f3e0e6869a8813 0x20c416183f30e85 0x1f3c35143f38586 0x32c3c7892f0d32)))) (q (q (q (w 0xf740558bb30182 0x1ccc34f47cf8bd6 0x1f3c55386a31a96 0x20d603681248f9f) (w 0x3232427cbb31891 0x1f3a204c40902fe 0x1f3e1f982c3109e 0x308c51382230b7d)) (q (w 0x17ec0e685f2909f 0x24bc61182230be2 0x213a0e6c0ab0196 0xdc0e6812500ca) (w 0x17da0e6c7cf07e6 0x77439a498f93de 0x14f416181cd14ba 0xdc3e781ad0666))) (q (q (w 0x10342fd41cd87e6 0x2a9c4f7840d8be6 0x73407c8a5d0122 0xfcc01b87190586) (w 0x32c5ac41cd8f9e 0xf7420647358832 0x1c640e68735154e 0xa4c67541cd87e6)) (q (w 0x4dc2f085ed081b 0xccc29e81cd0262 0x7740a041cd8f9e 0x73239ac26b04d2) (w 0x297607c87cf9892 0x1f9c2cf85331741 0x2a9c07b87e901e2 0x7343e78a5d016e))))) (q (q (q (q (w 0x1b2c29986c2839b 0x27e605f89f88f9f 0x297607b80f10b85 0x31ec3724a5f81f2) (w 0x32c36c892f0e0a 0x13f453a4a678156 0x17e45338aa70e0a 0x73437e871907e6)) (q (w 0x29d65538e4294cf 0xfcc38c8a67016e 0x299e0e686fd09fa 0x290c2fc80b114e9) (w 0x16cc009873504e2 0x14f41f9871914ce 0x13f416186a10666 0x29d2521c1cd0dfa))) (q (q (w 0x290c07c85b30122 0x1bf427e83f30e32 0x236c51541cd839a 0x172c03287e50d2e) (w 0x32c07580ab144e 0x88c6ed89909457 0x2aac30a4a439846 0x213c67d8a430dc6)) (q (w 0x32c3a68b591456 0xdc38c84190586 0x1a6a427c1cd07e6 0x1cae33f84fd0e56) (w 0x2dc4274a2b8d3e 0x28ae38c8a2a909f 0xdc4c78a43006d 0x19c18c88d2931f)))) (q (q (q (w 0xd541ad8e3100cf 0x289c4ba8cb310fe 0x234e22284fd035a 0x6b42c1851310fd) (w 0x213e427811e8a27 0x4dc624890f0b7d 0x17aa521ca2b0272 0x31244878a6793da)) (q (w 0xb0c521884e94eb 0x1caa427c1cd07e6 0xfcc161869f0586 0x18ca395c1cd0e32) (w 0x36a521c6270a6e 0x14dc54c4add813a 0x8540b48add134e 0x376c52181e10162))) (q (q (w 0x308c10d82231bb2 0xdc4c881ad02d3 0x37644708a42842b 0x264410a83d301d6) (w 0x238471042158586 0x10cc45889750e92 0x73438c82150d16 0x8561f9872b109e)) (q (w 0x2854458cc490bc5 0x213c3958215026e 0x1cae29b869a842b 0x182405b812b0bd5) (w 0x213e02080ef0246 0x2adc174819300fd 0xbc4043808519be 0xd6c39686c7069a)))))))) (q (q (q (q (q (q (q (w 0x388421083af06aa 0x18544c785830e92 0x12400786e31556 0x28ac4c880410076) (w 0xfcc38c82c3042a 0x1b1a03fc1cd0666 0xd541ad872d00ce 0x1c644c8807f0a26)) (q (w 0xfcc0e68a2b006e 0x2fc091407f8586 0xf4c1ee80eb1bb6 0x10403f88d711a6) (w 0x85451580370e32 0x1fe16183f3039a 0xcce1e983c701d5 0x1c644c88d150865))) (q (q (w 0xd3603f83f3042a 0x24404c833302d1 0x5a601b81ad1486 0xebe04889f90bc5) (w 0x28ac03f81690699 0xb0c1f981cd042a 0x3bc05b85e080ff 0x4c41a6c12302d3)) (q (w 0x28ac03f872d826e 0x10416183f3039a 0x3b430a48d3842a 0x234c09887330866) (w 0x73410a8a2b00fe 0xd32399c2c307e6 0x23f4521434d8082 0x4dc399834d11a7)))) (q (q (q (w 0x854515807f0262 0x1fe0e683f30586 0xfcc38c895f1321 0x1fc37e81cd0d1a) (w 0x7361ca84d680ff 0x178a10ac0c515e1 0x129415f434d91ee 0x34412443f38842)) (q (w 0xd345a48149029a 0x19fa1a6c3b11076 0x14d434144a58e56 0x1cce6d6869a8e57) (w 0x22c21f9c3f30b05 0x1cd2458c78f026e 0x38a247bc53d0526 0xab43808491125e))) (q (q (w 0xab4398495f8e0e 0x257e4af865e931f 0x257c3008a9b1335 0x197c15687010922) (w 0x263c32f495f8e0e 0xb0c3528707131f 0x197c0d68c089337 0x10dc0d049a78d22)) (q (w 0x17c03786cd18fe 0x124467d87590bba 0xb0c35281ad055a 0x1c0432f899b0e9a) (w 0x1a944af89a70c36 0x257e03f87070586 0x263e161898f0d49 0x1d3471180c5171d))))) (q (q (q (q (w 0x1c1c4af8601131e 0x1c2a4afc07f0e02 0x14dc2998691125e 0x2d6453d498f8dd2) (w 0x1c3c47b88330c36 0x1ba429b852f0d22 0x263c30086bd0832 0x257c161807f0d4a)) (q (w 0x1a4429b86e89067 0x263c3008a9b1337 0x20ce03f895f1066 0x269c30d495f81f2) (w 0x20cc16186a501de 0x257e03f895f0e0e 0x1fc4af8d150c01 0x33ec30048339066))) (q (q (w 0x4e430d85dd1822 0x1fc35288330262 0xb94448407f8586 0x12c3254833873e) (w 0x192e54d834c8097 0x1d0a448c74100fd 0x14ec444495f8586 0x126424d86c7135a)) (q (w 0x10c407583d30b06 0xf1a444c49d193a 0x32c4dd48339066 0x2c1618889131f) (w 0x1fc448895f1c46 0x257e51f82e89113 0x14424d3c2c31b51 0x1a2a288c3eb04ea)))) (q (q (q (w 0x1d0c64e8de519aa 0x22444d349ad8586 0x27e60378758934f 0x269c24c849b0d8e) (w 0x327432083d301d6 0x1c0a4d3c8910586 0xb0c3a18c9d19aa 0x1fc60b89a71122)) (q (w 0x1d9e3b3895e934f 0x30ac2658ad90786 0x2cac30a84e915ee 0x28ae24e83e707da) (w 0xf2c1ca8ac90ecd 0x107438f80bf0666 0x1444381847b1456 0x269c3a484fd0d3e))) (q (q (w 0x224420c82c3135a 0x1fc24e8889001e 0x1d261e98e1a8a23 0x30ac446818b18b9) (w 0x67438147678a76 0x126434f868b0dfe 0x388c3b38c9d1b52 0x1fc16188910862)) (q (w 0x126432087029113 0x305c1e98c9d1b52 0x50c44684f88c83 0x14fc0a28141029a) (w 0x1d3432080ea934f 0x249c448807f0586 0x14fc31c89a703c2 0x1444448807f1112)))))) (q (q (q (q (q (w 0x104415b8bfa8a23 0x19fc347869309be 0x6743c642b7839e 0x6763c786270b3e) (w 0x1a1c0e78dab0dc5 0x10464488511193a 0x1e12288c96f0949 0x222603f8641982e)) (q (w 0x2246446818b1855 0x1fc20887411111 0x222618282f88823 0x249e34584970d05) (w 0x1a5a4d3c92f1405 0x3cc5fc48db91b6 0x73c15b8686935b 0x6760ce8632856f))) (q (q (w 0x192e2a188870c95 0x1e343bd839113a9 0x26b46a486330b3e 0x10c42a1888701ce) (w 0x1a6453886da935b 0x21e41e986d119de 0x1064161864b135a 0x1044218807f093a)) (q (w 0x3ac3a48c9c8c97 0x192c15b8dcb1c46 0x2c4c742b78586 0x1c7a15bc2b70c96) (w 0x26ec71480bf0932 0x2c6e58419193a 0xadc1e980eb0e86 0x2fe205fc2c30c96)))) (q (q (q (w 0x192c05f819d01da 0xd320cec4110586 0x3ac1d783330132 0x2fc0ce83d307ba) (w 0x2fe32584110586 0x221c41382d50281 0x14f424e847b111a 0x2fc218841100fe)) (q (w 0x1d9a0cec41101ee 0x67403f80bf0862 0x6761a0831a817f 0x2fe05f885700fd) (w 0xade09c81370b7d 0x22c453a80b7121e 0x2fc1618a15023e 0x3e40988a5c8667))) (q (q (w 0x1cb442743419766 0xddc03343af8082 0x257c5c0876a80cf 0x29a42194411893a) (w 0x1d0c64e88d3069a 0xb0c1a083af11fa 0x170a05fc0bf0666 0x4bc2e543338262)) (q (w 0x341a1a6cd950c12 0x1ce412843af8f0a 0x23bc44242518576 0x48a325c003124a) (w 0x33448f471f8046 0x1114394464b8c96 0x1b9420a86c88e5b 0x1d2620a85d28e73))))) (q (q (q (q (w 0x18a20e6c4e90399 0x32c4a4484f89ca 0x221e1ca83c690f3 0x28745e448b1862e) (w 0x2944a483c70736 0xf1a43cc64b10f2 0x234e465801317d2 0xd2e16982d50695)) (q (w 0x2d2410c80b70491 0x5340a4813f0286 0x9265768388827f 0x23f2477c06f0fc9) (w 0x23bc325877b0c96 0x23f43f34949814a 0x25544a480cb0c96 0x20ca3f3c9490196))) (q (q (w 0x249406583c71476 0x192e32588790fce 0x1f9e34184150d0d 0x21e637584150d9d) (w 0x173a4a4c06f14ed 0x3e43ef47498e92 0x18423efcb3303be 0x22fa4c7c60d082a)) (q (w 0x26b6004800f0026 0x2a124eac12d0b7d 0x4cc2e04a038192 0x364c37e45c18252) (w 0x30c4d44a158cee 0x27564ea85e09457 0x28fe2ec81330bf1 0xd82469c0c311a5)))) (q (q (q (w 0x2d444243618296 0x1b2c20a86e694bb 0xd860a28360882b 0xafa50aca150cb5) (w 0x4cc00a4a6995ea 0x29d660f852094e3 0x172434187290d19 0x30c06488be94ef)) (q (w 0x4cc39148bf924a 0x29ee1388d768e47 0x2a1607b80f90b65 0x48a54ccb030849) (w 0x214a555c92d019e 0x210e16582c91086 0xb6416b801316cd 0xdfc605890290a7))) (q (q (w 0x26b44928c930402 0x1194605840a95bb 0x26b464983290402 0x1c8c3a44b33924a) (w 0x8045998b030702 0x2b7439c89ad1926 0x2c0c6a884788e47 0x244439181c91666)) (q (w 0x324c1008925135a 0x9d453a47238f56 0x354458181c9060e 0x324c1f385731666) (w 0x15ce4d688790402 0xba45c383a50aa1 0x2acc23c81d115d6 0x245c3f38573082a))))))) (q (q (q (q (q (q (w 0x15e42c08925135a 0x324c19482010c96 0x243a20ac3b50e46 0x11e4560455181f2) (w 0x324c19489ad124a 0x9c46af4573876a 0x2ccc07881010af3 0x10944d685430ad6)) (q (w 0x1ce4522821d035a 0xcac3258919122e 0x10542a180550392 0x17044a340558402) (w 0x1e6c38881c915ea 0x3ec02386570e4a 0xf0c1a2833f0242 0xc5c58188d3074a))) (q (q (w 0xdcc1b384a10ad6 0x446e836d06ea 0x80402a864b014a 0x80421287ab1926) (w 0xd9e0388124867f 0x237418b8a650769 0x1541b68373067e 0x15219fcc930402)) (q (w 0x28c202ac33f16f2 0x2e464983cb0ec2 0xed602a833f924a 0x37407181f70151) (w 0x1dcc1a283ca882b 0xed402a8c930172 0x1f643e083608b03 0x160400086ad0a86)))) (q (q (q (w 0x128402a864b14ba 0x324c10083b506e6 0x11ec6144055814a 0x4cc67d8748814b) (w 0x22fc1a38a21131e 0x127439c81ad0ad6 0x28245228d510392 0xd1e02a864b122e)) (q (w 0x324c1e2874b0e91 0x24646a881c9043a 0x192c48b8925148a 0x243c3a442018402) (w 0x28843f3813301f2 0x6b410088bf068e 0x12740e48739148a 0x1542b58a091aa2))) (q (q (w 0x15cc48c864b122e 0x80623c87988393 0x1520e4c33f0391 0x275202ac1c916ba) (w 0x4a430341c98b82 0x15452a433f8bd2 0xed602a8582868f 0x1c222b5c8770cc9)) (q (w 0xf2a2b9c5910b12 0x1c1a2c0c023003e 0x1b1a325c5890b16 0x1a7a391c6cd09fa) (w 0xbe2392c6650a16 0x32c3ac83cb0b02 0x1a5c09c85ce8e73 0x4e434d47498d8a))))) (q (q (q (q (w 0xa546a6474b8ba6 0x17cc09486108f57 0x21be02a886e8fcf 0x21e66ee81370e49) (w 0x107245fcb710d35 0x3245b248d380aa 0x244669d89aa91bb 0x245e02a81cf13b9)) (q (w 0x246617182e50805 0x1752492c055176d 0xade15b85f50266 0x13624a3ccff0979) (w 0x154683498f8376 0xebe12583ae935b 0x283a4eac329146d 0x2752507c329065e))) (q (q (w 0xf22518c325049a 0x19ba1e4c0050126 0x29162c18a378a16 0x2be24b3c05512cd) (w 0xf243b44a55889a 0xeac26b8a250a4a 0x392417c4769874a 0x32c1e583930e72)) (q (w 0x1604077813e85f3 0x32c17c8123023e 0x1a9427e869e94eb 0x215c32583ae95bb) (w 0x238453a43af80aa 0x92c38983af0ea6 0x1c4c68343af90ae 0x2bae1cd81e494eb)))) (q (q (q (w 0x29d6125878514e9 0x2be602a88570c96 0x2be2599c1af113d 0x215c32582c30ea6) (w 0xdea1d7c055075e 0x57449483811816 0x92c0e78429193a 0x10a257cc0550dc6)) (q (w 0x2d0631480ff81fe 0x2dc627387751c25 0x29d602a885714e9 0xbe41e58b111605) (w 0x142c33542f98196 0x24ec5a04b878d8e 0xebc42b878507ce 0x9d43924b8f8496))) (q (q (w 0x28ac17c8b8f0e4b 0x26025c7ca750496 0x32c55d49818126 0x2dc40c58e4a9577) (w 0x18a41f3893a96e3 0xebc42b824b0f0a 0x2aec3928b8f1232 0x1c965c7891914ea)) (q (w 0x1a8249dc23518a5 0x1c9453ac58b0b1e 0x1da4602472590ae 0x2dc25c7c53f0726) (w 0x4842378073007a 0xf8c1f080e7061a 0x132c1c6824b07ce 0x1d841e180c900aa)))))) (q (q (q (w 0x2c0c5a0837b0602 0x10a43cd8b8f07ee 0x28ac42b824b0f0a 0xf629f83af0e4a) (w 0xf8c0738b7108dd 0x132c1c6824b07ce 0x238c197833100aa 0x18a43b489ab0806)) (q (w 0x28ac01e84071232 0x215c12587850a7e 0x2baa01ec3af0e4a 0x149426984d50472) (w 0x142c33b479b944a 0x23c426c4aeb8dfa 0x142c2e348f1847e 0xf9c441861096e3))) (q (q (w 0x2912441c24b0f0a 0x2c0c2148307168e 0x1b8c5a084dd1106 0x124c1258785039e) (w 0xf4372858b0d86 0x1541d7872510ae 0xb240c4846e9107 0x132c4788e151746)) (q (w 0x139c01e84071356 0xc9419788570c52 0x1c9448c87690806 0x220c29f824b075e) (w 0x7b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,12550848575),(18,6899911046515666509959),(27,6308741166),(30,623995230197802515033746284603),(31,1121530463943147702),(37,1071971074416402571),(38,106115422945461),(39,9335174031210079281335),(42,95),(43,8892262983769162653838),(45,66498447197157976588845200),(51,132505043869835),(53,9298276011972355948638),(61,114910240563337),(63,74962256077494797095149662),(80,869294244422115472),(82,76473782548160517324259532),(95,74960152927990713460465758),(117,117660630597718),(127,136905574064329),(128,1126006572088516762),(137,517946396499173414),(142,86321730314382),(157,2028404386284037923462673126735878),(158,626471110903657152431429091516),(159,74960559017599351705911430),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,594245071879327059109264850984),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(170,107214464712872),(172,4722884457306845331515),(173,76473745672688416541237442),(176,11275657350),(180,6752206471942394576920),(181,131957033336999),(194,102266125508746),(195,101167351947411),(204,130302598029450),(205,1089970077414260850),(206,941364485930737802),(209,5276264235127957438502),(227,131954281685136),(228,702645114417717281),(230,9335178534808968667314),(231,516155),(242,837769598330101906),(243,1089971177462849682),(244,1089973376486105234),(256,76473487328188397346496706),(260,14429921343),(266,968376736504135827),(292,623997044361407779714067169424),(294,1126030762283770029),(295,9335016377732847435862),(296,30409133081970023036149760904057323546),(297,549472143847800858),(300,7121267441558950232111),(304,101166412406919),(305,56826413423925238221193367),(315,9335178534809304211644),(316,9335016377732511219740),(327,12416393279),(340,8154023897061214609437),(343,8265069165717538734161),(344,1121523862846480534),(347,1008889889078911009),(353,1116998822741934174),(358,6715263404610951700495),(359,9335178504020361101482),(360,132506990543024),(365,1085491220020101314),(374,6789199049178161004692),(377,132505044328583),(380,5111724359938983929466557289652370),(381,71938982410396519087276226),(382,4612194978517701885969),(383,4847976274345599573315875872415878),(389,1049431081818857606),(391,41543303934557652608089443189505097754),(392,35666890743346460969328665),(393,76169447903163196956721199),(395,1013426478418354370),(397,113263389532298),(399,9224218816399394660499),(400,38690238463189493366661179),(403,1126030763894612138),(405,2048241),(409,47153494035810483368894497),(410,138554572284001),(415,6862891440529069260833),(416,7084391982655930638369),(417,1076484020429799631),(419,4722915988552020377655),(421,130855844044995),(422,864776900026572833),(427,544988887400439881),(428,1139548161054744764),(432,623997346519066691626903617670),(433,128106058088617),(435,113809789468807),(439,105565330817087),(440,954878033860771985),(445,1013426478418247825),(453,72543814259588907627249807),(455,4353868498392762753046),(457,138553297805468),(460,12013748371),(462,117661972979858),(463,133055135768722),(464,133055269986450),(474,576527830432464958),(475,138553498763357),(482,1013428127685329041),(484,7933045820879975899283),(486,14429569159),(487,4722911475606074622008),(488,563016481593065532),(493,136905506594969),(495,702640713217318928),(500,995401632870244488),(504,136902151110809),(505,174244844984060350260004697923757833388064),(515,138553499295900),(516,9334894775043940892811),(518,1139548157698859165),(519,3800466176182080364561),(520,626472622171517560117869953174),(521,4501419935184466886730),(522,7822122132917426733192),(523,463918595744325646),(525,9150512881256066572303),(534,76473708752162177274044570),(535,864790096045735999),(536,1982691),(537,80273610948710),(538,20771641885501191638727450233615540258),(541,35667370430758769427931215),(542,8596714223584733315110),(543,4058752127206894788655),(544,3800470679781707800623),(547,4058576456583313965070),(548,819741454247182390),(556,106115422855322),(562,138553566240924),(570,837769594638655542),(571,1080970025790406800),(572,133055337078985),(578,9298280542512568869048),(580,616566986126356214876518875309),(581,9335178522163913654445),(582,15101239453),(594,105565599522880),(595,508960090113040416),(596,4464621031976145002543),(597,8965991419317903925386),(600,1089994267609227360),(601,12282175630),(607,1121528812259319953),(610,139104395854000),(612,118209782104209),(620,136902151110825),(624,1099011912359174291),(632,136903493353653),(633,1139547061408506029),(634,9150688575523980214422),(636,76171551124784806201032882),(648,475425194674534048797513416736),(649,174244845044907582999968627454990570995759),(651,1085491218207924377),(653,9150454359204419666040),(675,116009685147786),(678,8892199938872943820846),(680,12550545547),(681,8375353294700285845542),(683,1139544309341053111),(685,8929151952371149299727),(693,9150449851754151936057),(697,138554572284025),(700,6973445756352400326703),(702,7896075755594160406614),(704,14429577351),(718,103366643654795),(719,1089951383434608754),(720,9187347847351838892209),(721,9187564047075276095689),(722,307042076661049923723839471650),(723,10336018579),(724,106115154485405),(725,33249260347934903160397866),(726,1126006022265520285),(727,1116991675178483832),(728,139104597057709),(729,1080944184179867760),(730,851247403742150682),(731,1139538813930676418),(732,38689795484596856347287584),(733,9150593952648576835612),(734,35666521691354353029759001),(736,702640711069343769),(737,702641815480746012),(753,684627416971264024),(768,1116972981198831736),(783,76473782525626574523875516),(784,1008927826257715356),(786,6936818046562083356826),(787,837749804301860922),(788,136905574187208),(789,562985691509096496),(790,927821796849270862),(791,16980385949),(792,7896048721899956518998),(793,80273610948698),(794,1008886590141939808),(795,544971292731129894),(796,137455128305850),(797,9334921798841869369497),(799,7822248248550802792584),(800,16174760059),(801,1135006073687965820),(805,136355549028477),(811,130857723052202),(825,9150666003641854017583),(834,85768752554011),(853,963872585375948886),(858,9335178530960006799548),(874,139104395993282),(891,75566793013007673705586858),(904,1080969473349263407),(905,16107815023),(906,136902151209143),(907,118207835914375),(908,1966191),(909,4722659247634904252433),(910,1117015860474355808),(911,13355892871),(912,113813211979918),(913,136353267245134),(915,11208409223),(916,508963937799643153),(917,927843786075037774),(918,4464621029225755320337),(919,842273745699758214),(920,38690127764709004070862910),(921,864776896872423488),(922,619028659481759492425294889094),(923,137454927315139),(924,968387183005589658),(925,1071974922774503559),(926,8855139778499468304443),(927,10268819591),(928,1974459),(929,12886425663),(930,118210788794503),(931,105565600006207),(932,8265069192107898028065),(933,864770299802632225),(934,16644751479),(935,136351656632407),(936,136353804632183),(937,16644489335),(938,12482781247),(939,8965991420966902775942),(940,118209782169742),(941,136902151209113),(942,76171551124784806201073842),(943,34156212980577554080808998),(944,118211527385238),(945,36574359983911165934223398),(946,7158178974346951868550),(947,9335169527061703049402),(949,139104396050640),(950,9335178533711000649930),(951,13892796561),(952,16175079631),(953,14429659278),(954,14429667481),(955,118211392749703),(956,84672663699510),(957,963850593868234838),(958,118207768854664),(959,4722659249834732945440),(960,132504104657065),(961,16175079625),(962,16912957563),(963,1008911882130563130),(964,138553499058305),(965,707150362641645626),(966,1134987379708313724),(967,864771402066083904),(968,837755852756664378),(969,1085498367650832557),(970,9298028310144627409052),(971,139103322104002),(972,1139534415615557826),(973,619045284278066755054643716282),(974,1139548159443738797),(975,1139547611231699126),(976,657604169670803534),(977,8264798949191549976654),(978,72543149811963949249970238),(979,6825975415691614281766),(980,1085491219147604166),(981,136902151151773),(982,128107467563142),(983,72540862415667469425770528),(984,963875885588340800),(985,819735405792378934),(986,869295343665315976),(987,136905573802137),(988,9150593984536427307062),(989,9150593972441799458873),(990,1121496924475826326),(991,13892796555),(992,13893066891),(993,1013409980038627382),(994,7121285487298574753916),(995,9334921798839721664636),(996,9335178507319298637978),(997,102816753819802),(998,6899902018972895789110),(999,133054732394574),(1000,963869287847886934),(1001,8855509140198896779432),(1002,133055739748507),(1003,1843281),(1004,12550611091),(1005,139104933011640),(1006,16980492475),(1007,75566829811910882765136006),(1008,1126002723126460555),(1009,864771402401169472),(1010,117661636870283),(1011,702645110793838625),(1012,102814740168794),(1013,14430003350),(1014,105565330604095),(1015,12886392895),(1016,1089988770453708864),(1017,2048111),(1018,1139547611231699122),(1019,136352327803005),(1020,1080966173405634672),(1021,139104933011688),(1022,136352327802993),(1023,138555109933185),(1024,136355549806721),(1025,136354475802753),(1026,136902151168153),(1027,132504104698029),(1028,139104395731117),(1029,1135039057694302232),(1030,121508719665298),(1031,117661167575174),(1032,16107724911),(1033,4612122919273658318877),(1034,1013416031312617608),(1035,133047752777811),(1036,1134992872366907451),(1037,37783285812532993759649854),(1038,837755299443515453),(1039,1134992872366907438),(1040,927847083804196911),(1041,113262583472192),(1042,80273610948654),(1043,1071986468854513851),(1044,121508115734677),(1045,118211795402899),(1046,9150670558927856730280),(1047,16242098295),(1048,131954281152575),(1049,8929192518855072825478),(1050,113809789468817),(1051,8301611356051391447088),(1052,1126030762283868333),(1053,1761475),(1054,1080987070167130256),(1055,963823652544299033),(1056,4611978786491785805853),(1057,623996740321928747607938793624),(1058,68008866511830876163276934),(1059,517946946456313882),(1060,1116998273120780461),(1061,102265051635847),(1062,100061598310439),(1063,1121529913985900744),(1064,67707557569739948162424879),(1065,1126033510593151158),(1066,6530642832140206948366),(1067,1990897),(1068,1126002723596443802),(1069,35667554709024130031992854),(1070,8855306453474639970448),(1071,842258352066740240),(1072,6530642832140206915598),(1073,55617118538808251510825103),(1074,51685637364989677113843726),(1075,851281496925184168),(1076,8781614063219014484102),(1077,8781587041617827709063),(1078,4464503913093844484121),(1079,563014832191553595),(1080,6604465837232668205078),(1081,6973445756352803045408),(1082,4888650045273050192476414616731680),(1083,1116998270905163831),(1084,7084369463007519711265),(1085,9187564022333110149301),(1086,35667111987164711735386134),(1087,4722875446807511826479),(1088,1085484072456282306),(1090,13892763783),(1091,133605092925590),(1092,113263053447302),(1093,38690090632502035633012768),(1094,139104396001450),(1095,1085484072456175761),(1096,1139543212044034234),(1097,75264524673627466696597649),(1098,139104395952309),(1099,316949224232560306154298155055),(1100,5276264235128024588330),(1101,8744333213820420489264),(1102,1400971),(1103,463901001410535438),(1104,292188609098676389906676637721),(1105,106115154387089),(1106,7121204400513036157064),(1107,15101190289),(1108,6973445756352802979872),(1109,4722659249284238778385),(1110,9224444017824461439114),(1111,1080977169931051089),(1112,73450545544810724404510870),(1113,132506252443855),(1114,139104932987093),(1115,9335178535359059861691),(1116,131951059542065),(1117,73146874852006115895132222),(1118,1080943079768596527),(1119,864774697849143329),(1120,105563317329944),(1121,71939794148203304714830011),(1122,118207903088787),(1123,4280162589091381600311),(1124,6825826766117115674646),(1125,118211393167510),(1126,8302003220902328230038),(1127,118208708395143),(1128,14430126263),(1129,576514084792107040),(1130,7084252354570109820987),(1131,12483256422),(1132,9150670558927856992456),(1133,963883582840430656),(1134,968380584526274698),(1135,1116998273120706712),(1136,133605092679827),(1137,121510196502728),(1138,9298280542511965020361),(1139,1135039055748030576),(1140,12349530259),(1141,9335151513209727778984),(1142,968389382633021643),(1143,14362992779),(1144,16711688361),(1145,16711557289),(1146,132504104665233),(1147,626456299680560257235109888134),(1148,100617260548230),(1149,14429937811),(1150,12282126470),(1151,9150454358654328406168),(1152,8302030244699451285698),(1153,1085491219483205826),(1154,12953493680),(1155,131954348826768),(1156,62871522186868501603516555),(1157,869296994879168658),(1158,136355885326525),(1159,10335953035),(1160,4361228156534743458642924122103837),(1161,74962256122560483807133840),(1162,16443531443),(1163,4722929497701635285051),(1164,138553499295945),(1165,1094477526070509718),(1166,1116994970424639603),(1167,14429634695),(1168,1761415),(1169,1843405),(1170,4722803382616336891921),(1171,113262180819002),(1172,72543149884003947343372326),(1173,4340792216068984735397028978540558),(1174,1204366),(1175,1094477526070411403),(1176,1094477526070542490),(1177,123159127646304),(1178,9335169527061702779069),(1179,12953518253),(1180,38689795687284129889910801),(1181,1121514516997619865),(1182,133603213631627),(1183,133602675793983),(1184,35667111987164161644027926),(1185,4722875446807444717585),(1186,1116958684795871261),(1187,596759038729620383174513614880),(1188,130855844044939),(1189,9298023757610289201184),(1190,118207634554904),(1191,1008906378531954727),(1192,9039899997201130422428),(1193,76473561164692741804105885),(1194,13892763787),(1195,5608490317826732245016),(1196,136905573867689),(1197,16712106153),(1198,905307647808536721),(1199,626472622171621142909299523778),(1200,1094498968359362743),(1201,828762948898070675),(1202,968376736571383955),(1203,4612235522460495913022),(1204,4612217503663067455550),(1205,36876480672772091640733722),(1206,14429904959),(1207,3579091739248066830368),(1208,13087727702),(1209,4464404833902378024992),(1210,36876591438814822623879230),(1211,1139543762806620361),(1212,38688024583653881836445721),(1213,8892402629997260972201),(1214,38688024583653881232490513),(1215,1126034609567867050),(1216,102266997989527),(1217,16309403835),(1218,1139544862452711644),(1219,72846488431829688402452620),(1220,1071971074416271499),(1221,62264402626140304176562223),(1222,900821639964467334),(1223,136905372475561),(1224,38690127778218153685532734),(1225,9335178532060927746253),(1226,1071971074416623761),(1227,13892763793),(1228,1099011914909311159),(1229,136351925100664),(1230,837755302396936330),(1231,86321730297995),(1232,12482764855),(1233,1139547611231781084),(1234,8855486604057274409110),(1235,623996742166607659126800662662),(1236,133605092409491),(1237,968389382431637698),(1238,576527830432464955),(1239,106115221495953),(1240,101167352135857),(1241,139101174431901),(1242,1139516821147680944),(1243,4169428079254035374094),(1244,7084387477404552478753),(1245,8929061901821495361670),(1246,2072687),(1247,103916399648918),(1248,4169428084752130891790),(1249,1990894),(1250,1990863),(1251,2048207),(1252,544997684231815238),(1253,1094477526137757831),(1254,55919313100224310939861132),(1255,113809789468811),(1256,1139548160517415093),(1257,4612122917624928018464),(1258,1085498366912733360),(1259,136355683942519),(1260,13624287371),(1261,562999985160208413),(1262,38690238445171796456726590),(1263,8965991420966903046278),(1264,139101174423733),(1265,851282596369686674),(1266,9298276040561604878514),(1267,3468402267056396263453),(1268,136905573720217),(1269,38690127728674708889518135),(1270,7084198295981418356761),(1271,4464621008332886638617),(1272,84122707067015),(1273,10268868743),(1274,4243215057748501389391),(1275,4169450602749730758703),(1276,968387731620315275),(1277,101167352135848),(1278,64985445077061444236345423),(1279,1121528262906503368),(1280,100615448510488),(1281,14429593735),(1282,74962293209714411527602344),(1283,436899747295928345),(1284,16980533486),(1285,1085498367919128681),(1286,137455665578184),(1287,1117025213571768520),(1288,508960090381475872),(1289,118207633956927),(1290,8855256877040736411698),(1291,1139544312227045589),(1292,103916131229862),(1293,968374534997622918),(1294,1228939),(1295,4464404833902377828377),(1296,4722659247085215547417),(1297,101167352135815),(1298,136905573802167),(1299,4169401061505165950993),(1300,4353697344013394558998),(1301,16309215379),(1302,4722875442959758254112),(1303,38690127728669760617431095),(1304,9224457535221688541357),(1305,824256598411174023),(1306,98968060395688),(1307,100063544926298),(1308,35666521691353802938302489),(1309,14161469587),(1310,4612122903329330561056),(1311,8855121781696299016225),(1312,9224466535823403532434),(1313,837749804301860987),(1315,1126003273486450845),(1316,120956816359563),(1317,124806851911818),(1318,106114483200145),(1319,837768498281513018),(1320,8117522241875204046988),(1321,38690238206454624839532573),(1322,136905372393641),(1323,340322913303737522867591091067267773079578),(1324,102814606057614),(1325,9335174003719671251113),(1326,13892788359),(1327,102814740168732),(1328,12952510513),(1329,16779190479),(1330,1121528263443390664),(1331,7084234350619175419937),(1332,614073271218727776875710906400),(1333,83570467921944),(1334,7121289991997713752188),(1335,436884901674221593),(1336,44131105699797613446176793),(1337,8781614063769106317451),(1338,131954281291901),(1339,72543150073184821325602874),(1340,100615448510510),(1341,6973418749048488607773),(1342,4501537040870077489214),(1343,1121530462063894711),(1344,38690090857708407898202174),(1345,4464621029226359300121),(1346,1080966725309087856),(1347,123709286899906),(1348,38690090848697359412887599),(1349,134703127920821),(1350,38688024583651682276286481),(1351,118210990096519),(1352,132504104689837),(1353,139104932528309),(1354,2676369842417046791293321237347103621920784446),(1355,16711614581),(1356,123708481487005),(1357,968376736503980166),(1358,1121502422705299632),(1359,133055135768759),(1360,132506252378306),(1361,106115490046105),(1362,66498742345067553988214924),(1363,1094477526070378630),(1364,9224444023323630477517),(1365,963870386017124486),(1366,1089975025887764626),(1367,8929061901822569136274),(1368,1085491220087062685),(1369,1135044011537268957),(1370,14430126233),(1371,1139532215182966941),(1372,1135044011537342665),(1373,118211326050487),(1374,8929192522157701841096),(1375,133055337103558),(1376,8154429267762895978690),(1377,9335178535360469106861),(1378,132504104698001),(1379,619043166554678859631886024850),(1380,1085498367919333575),(1381,1085498367919333552),(1382,14430027929),(1383,1085495068646342861),(1384,1139544311555875029),(1385,1139544311555596466),(1386,1139516821147566234),(1387,75566792792319196128297106),(1388,1139543211306008777),(1389,4464621029226963197977),(1390,136352327721024),(1391,38689795484596856615723040),(1392,9187564022332975931560),(1393,136904768495769),(1394,139102986395821),(1395,1139547609687875765),(1396,75566792796825545340256426),(1397,131953610121328),(1398,1135044011537080521),(1399,4612122919274195460125),(1400,842273746773524627),(1401,136905506611381),(1402,1116992773347090489),(1403,139102986281117),(1404,4868335444695163884379183830753335),(1405,139104932995241),(1406,4243165518152532975645),(1407,864788446711185552),(1408,8929061902373466046632),(1409,1013431425616593053),(1410,9335137996365679460546),(1411,1094477526137757873),(1412,1949883),(1413,8892380098803105546409),(1414,9335178534809304006837),(1415,1085495067438088337),(1416,15101141191),(1417,8892393620597372199057),(1418,990898032504709268),(1419,9224466514930870706330),(1420,1121529911972421813),(1421,626472924476854022259514900667),(1422,1139534414810202257),(1423,819754099772031030),(1424,100063007858742),(1425,131953610055734),(1426,12214722614),(1427,1139540462862303419),(1428,113261912383542),(1429,139104597450972),(1430,12550643854),(1431,1121502422369714342),(1432,9224466514930870689962),(1433,4169428061659701846030),(1434,106114684625049),(1435,106114214731921),(1436,106115490029721),(1437,106115020071065),(1438,38689980154717171209429039),(1439,8966194082950402990227),(1440,136905574187233),(1441,106115221594269),(1442,7121294492848293650486),(1443,136904768495799),(1444,7158165463545855164550),(1445,7121294495598012334134),(1446,1126003273486385299),(1447,8892402629995650326701),(1448,869296444452053046),(1449,6161707950666083065870),(1450,1103514961828012178),(1451,316949224232357621628863250457),(1452,1117015867252736089),(1453,12550643862),(1454,2072783),(1455,9298023808193931870364),(1456,8265109701964690702432),(1457,76473782561663618685304988),(1458,873796744135131270),(1459,75566829861463123251609746),(1460,10537255051),(1461,1013431426086355101),(1462,118207634554970),(1463,1126032413161791658),(1464,819734305005428752),(1465,14429634707),(1466,139103321997457),(1467,8855274904080005603375),(1468,1695931),(1469,4169256924873861890073),(1470,3837386685927263756335),(1471,1085473625619234989),(1472,128107534688406),(1473,33248374904215516744040465),(1474,138551351009344),(1475,113261912449102),(1476,8929061901821495361679),(1477,34156212980577554080808974),(1478,118209513701523),(1480,100615448510550),(1481,963870386017198219),(1482,8855401009271242760281),(1483,873799495061913738),(1484,1135039056150757441),(1485,84122774093914),(1486,84122170114138),(1487,436899197137412125),(1489,98967590600794),(1490,14429913271),(1491,1139547611231781052),(1493,8265105178570498179094),(1494,1080981022584717456),(1495,56826413423925238221193362),(1496,72846562326919316359364784),(1497,864793943195304000),(1498,118210855911559),(1500,864793942859759680),(1501,594269251760900024081905549337),(1502,1126002723596443818),(1503,626473226671194738295756398762),(1504,121510397894802),(1505,9335178532060927582381),(1506,134156727763122),(1507,14429905038),(1508,6752183951195412414550),(1509,1008891537675518010),(1510,136355616522413),(1511,64079709970087546274857096),(1512,101167351849095),(1513,1049456924771860674),(1515,1116976276981891161),(1516,75566793013019769407094922),(1518,139104396050608),(1519,14429692051),(1520,1013422628717961364),(1521,968374534997680271),(1523,837755303000948879),(1525,130304208887976),(1526,619043166591594869076782170258),(1527,133053121708095),(1528,963875885588070463),(1529,8892199938323725557814),(1530,8855364996965891448886),(1531,4169432588351288246319),(1534,7121262966551994310710),(1535,137451571470475),(1536,68009899714169130555113640),(1537,824258248148459656),(1538,138553566331036),(1539,117659958689855),(1541,8154429271611320893634),(1542,995413729444741314),(1543,1121495823554912392),(1544,12282208403),(1545,84122774093878),(1546,562985691509030944),(1547,2072817),(1548,517963990832963606),(1549,10268844167),(1550,118211594018951),(1552,4464548966684519170080),(1553,508942495779250208),(1554,4888650045273050160951217225138208),(1555,4722803382617142657056),(1556,9224444023323630354636),(1557,1139543212044009644),(1558,102265051594898),(1559,13893034119),(1561,139104597409980),(1562,53198934853679317580349574),(1565,7084252339176946802713),(1566,1135020364117237831),(1567,873798944500670602),(1569,12282110087),(1570,1135043453861634153),(1572,12282183833),(1574,1099011913835569335),(1575,9298023757610624966720),(1576,626471110977349543237145518226),(1579,1094478076094898346),(1581,9335178533709792256157),(1582,76473782579687914745594029),(1583,38690090848697359345778705),(1585,124806650757288),(1586,842273747646120104),(1587,98967590600871),(1588,8929151952371149840465),(1591,599234917775169005539973841042),(1592,1126032963588931754),(1593,1126032963588669515),(1594,9334921798841533825192),(1595,1139544861982556347),(1596,76473708765686720051503284),(1598,136903225057464),(1602,13892821131),(1604,123708011520153),(1605,1121521114201645228),(1607,100065759191064),(1608,810742502202212376),(1610,98967590625448),(1612,927840490828922958),(1613,927841584031326247),(1614,12483018798),(1615,1139516821147631786),(1616,139104932995265),(1617,102266795712559),(1618,869296444452053111),(1619,1139544861982597307),(1620,16241836151),(1621,517946396499173398),(1622,36876702141797263219605566),(1623,8264843986837359870045),(1624,1008905284121591904),(1625,102264246067216),(1626,702645114417979425),(1627,810742502202146832),(1628,101167351906439),(1629,98967590600806),(1630,1139543211977187522),(1631,3800421136337515962385),(1632,1116992771199459367),(1634,38689795484596856615796783),(1635,1139544311555645621),(1636,8264974609920868843616),(1637,6309281903255759478822),(1639,299617156619161784526542594073),(1640,10335936647),(1641,7932973744041330139274),(1643,1121520015293997209),(1644,136904298741944),(1645,1080969476101775532),(1646,136355549028417),(1648,1139528365952344150),(1649,1126032411886985386),(1650,106115489964177),(1651,1139541012885921888),(1652,7895913608963064643670),(1654,113812004118673),(1655,7896048723000072126550),(1656,10537345171),(1657,833228057832972320),(1658,15101141137),(1659,138552827404374),(1660,7895909072372920229905),(1661,10537279627),(1662,1126006572424061085),(1664,4722659249834733010976),(1665,4612230989720387510304),(1666,8892402629996791070865),(1668,4722929497701635309627),(1669,4464580493531110973495),(1670,123708078530705),(1671,86321931640974),(1672,7896075762190894997590),(1673,316949222461456678105133613085),(1675,136905506693301),(1676,837770146475106442),(1677,16241369211),(1678,73146948769602194700722267),(1679,123709286793361),(1681,7121240444704224657556),(1682,36574359943371621388525623),(1683,4464404833902042415136),(1684,851281496790737046),(1685,12349530247),(1686,1008927826727501980),(1687,4722897968105123438651),(1689,1139547611231649980),(1690,4501523500931586908186),(1691,4464404830053214715921),(1692,1139531664621772981),(1694,4612194960923368480800),(1695,544971292731113504),(1696,72542264228620327451017248),(1697,16175079569),(1698,1121529912039489715),(1699,1085495067438227601),(1700,16913416315),(1701,105561371598912),(1702,136902151209141),(1703,14362787959),(1706,13825335343),(1707,1080987064529297504),(1708,4169401059855294529565),(1709,1139541561501655210),(1710,4464621008333423632416),(1712,8264848490437457002592),(1713,106115422937269),(1714,9335178533709792370861),(1715,131955220668463),(1716,9150404794861318774800),(1717,7600923328665922953231),(1718,123158187999295),(1719,864771402066083903),(1720,1089984365427613742),(1721,132504104575133),(1722,5111761478491907553588130760482848),(1723,4501415414540529975325),(1725,6309281904905026920462),(1726,75566829807402332852404358),(1727,842274297670369448),(1730,7084067686645966045206),(1731,113263121064075),(1732,1139544308938367149),(1733,1139547611231264925),(1734,614085966415546263921324965950),(1735,123153557487675),(1736,554635827727628581308023423038),(1739,995412625906122888),(1740,138554572234864),(1741,84672664182919),(1742,9150512902143969075257),(1743,810742502202245148),(1744,4722659249833994739744),(1745,7158178965549248299142),(1746,1080962878159519856),(1747,7600761173241754034209),(1751,10537320587),(1752,98967926169768),(1753,128105185681579),(1754,12214788211),(1756,74960116007477669004034110),(1757,1139535513248047272),(1758,1491007),(1759,9224466529224052015272),(1760,139101174407321),(1762,131953543487632),(1763,623997346814237139545686950059),(1765,138554706968699),(1766,138548129783824),(1767,8389615718),(1769,106115422855313),(1770,8855301930079440609313),(1771,133053390217307),(1772,16241868923),(1773,102264782938136),(1774,100065759649816),(1775,133051108515864),(1776,102266796204086),(1777,1080925489059192903),(1778,136351925067834),(1779,9150422813660022513722),(1780,139104932520117),(1783,7895891089862395871265),(1784,54408008319310178454085665),(1785,139101174341777),(1786,136902151053457),(1787,9298122867041077305433),(1790,8854874055128015036448),(1791,131955757604976),(1792,138552827412599),(1793,684603224963620951),(1794,927820694115704847),(1795,7600761203479598972961),(1797,1117024663345487984),(1798,8855139800492855271457),(1799,1126003273486385309),(1800,72542633163501801642131488),(1801,56826155056903920744022156),(1803,76473745663672969002844328),(1804,8965959893569615552647),(1806,4612194978517702271008),(1807,1022435325195247754),(1809,16644980855),(1810,8929174500610688868502),(1813,131949382230128),(1814,133054732361806),(1816,113262180917326),(1817,131953878589552),(1819,9187347844052834156712),(1820,1080994214576455824),(1823,13356040359),(1826,1135024762096869462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c1c989110c39 0x27ac33e43af8dd6 0x1541d747259576 0x15ce2b9870e875f) (w 0x2da464e805f1665 0xbe4064867d0f1a 0x177c3b087030e12 0xf0c1cd83f706f6)) (q (w 0x15458184290602 0xf442b824b075e 0x1c0c0e78724875f 0x246437a833500aa) (w 0x124c1258785075e 0xf436788570e12 0x123c46c8712807b 0x1c9627e86fc875f))) (q (q (w 0x227a3b4cc110991 0x7b4163488380c6 0x28de51b86e29223 0x9cc522c4fd0c35) (w 0x92c0e78251103a 0x1541f14b338ea6 0x2e3e1808acc87c7 0x165434d4ba18852)) (q (w 0x33743504ba98dd2 0xbd43a247fd8ffa 0x3ec6c383ca85eb 0x136a3a2c7390196) (w 0x2d9e1e38b670126 0x3272392c7250e0d 0x14dc12581cf1316 0x305c3fe4bb780aa)))) (q (q (q (w 0x34ba5dbc03d176e 0x14dc5994bd580aa 0x29143424b338ace 0x2b740658b3301d2) (w 0x2b2a522cbb70ea6 0x3642599c47b093a 0x200c0e78bb79266 0x15401e83fd0de6)) (q (w 0x17ca522c537148a 0x2e843728c9d16ae 0x1e6412581cf182e 0x1b845d48055007a) (w 0x291652286e90d36 0x160a4afc49d12bd 0x1014194832f075e 0x200c0e789ab074a))) (q (q (w 0xebe02a85370832 0x19ba310c2e30c41 0x1ba434d86111a26 0x28ac3a28753075e) (w 0x1884401824b039e 0x22a1d7ca450832 0x38c085884919b6 0x15420c8d8c8217)) (q (w 0x1546aa8c9c9093 0x10442c0807e96af 0xffc0658bc70ec2 0x2f5c288441180aa) (w 0x11ec24e8ac9159a 0x14dc7188dfd00aa 0x2d5c20887531092 0x92c0e783e7156e))))) (q (q (q (q (w 0xebc52284191006 0x33454743af807a 0x26ac5078d2c8a23 0x1e0c31048498f32) (w 0x279c30948499092 0x26ac1c6879900aa 0x32c6dc4a4587ce 0x10a43b08537039e)) (q (w 0x1c4c522862100aa 0x1bca522c03d1092 0x73c52283fd176e 0x291602a8537007a) (w 0x200c3fe83fd1091 0x2a3e09685d29093 0xff4214861106f6 0x291434d86e107ea))) (q (q (w 0x291601e83af1092 0x2f5434d81310c21 0x28ac5ab87450ea6 0xf41d788490c42) (w 0x1d1652284190496 0x6f407282b714cd 0xa84631816d02de 0x2ccc09e829f021a)) (q (w 0x127461482e915b2 0x100420c853f08f6 0x10446dc40e587fe 0x2adc38988490a6e) (w 0xebc522874501ca 0x43602a81cf007a 0x10443b0810b01b9 0x22fc3a580b9005e)))) (q (q (q (w 0x1d140728ab7021a 0xebc01e8849148a 0x282422b89d08217 0x436065879f0486) (w 0xebe27185b70a41 0x7d424e88390545 0x18845b1862911c6 0x1f6c271824b075e)) (q (w 0x166c35042a3874a 0x299c34e44118b2e 0x2b3408645b7856e 0x1d162858670821b) (w 0x2adc181810d1701 0x1f6c29f8bd30546 0x42c271852112b6 0x1644364410b807a))) (q (q (w 0x1644372410d8d9a 0x164c2d742a38dd2 0x41406e48499962 0x2e4566811f060a) (w 0x19ba182cab711fe 0x279c30b48e395f2 0x279c30d4a4580aa 0x238c5ea8a450b22)) (q (w 0x10a418083c3071a 0x1e641f38b570ea6 0x154125803d10ae 0x1c042c886fc91c7) (w 0x299e4008bd4948b 0x30b405c890916d9 0xcc453386e10ce6 0xe6c1d284050652)))))) (q (q (q (q (q (w 0x238c31087531356 0x42c64e88571ace 0xba2339c0550496 0x11ec24e813d15b2) (w 0x1546b38d2e827b 0x1b944e486e291c7 0xbac21588e30dd2 0x92c64e83c316ce)) (q (w 0xff429f813d1002 0x10041ff829d0ea6 0x15401e810b0ce6 0x274422b8ad291c7) (w 0x26cc1828a091216 0x19cc471839b053a 0x92c01e810b0a7e 0x16441af85dc8ce7))) (q (q (w 0x238442b8c5091c7 0xf4085824b0ce6 0x8e42d88c628ce7 0x1f6c4ad879b1393) (w 0x14fc085867309c6 0x309201ec03d0496 0x369c34b410b843e 0x1e6e3108a0e8ce7)) (q (w 0x135239ec73d0d41 0x13ac4e881ed08ae 0xa744d98a0911fe 0x14dc0748a5694cf) (w 0x25c44294a5780aa 0x14fc1d8824b007a 0x1c3c2ca86a6807b 0x77c4f247f78fee)))) (q (q (q (w 0x15442df49999332 0x2796094812d0bc6 0x170c07c890f0b81 0x7222e0c9e50bc2) (w 0x1704064812300d2 0x283c56045c191f6 0x47c1cd8be693cb 0x2a9a560c123078e)) (q (w 0x3012467c91b119e 0x2b4e1c984071816 0x130256cc2ad15bd 0x15ca1b1ca0506c6) (w 0x163c34d44c18c96 0x1f7c5e445738dd6 0x171a325c3b10196 0x5023efc5d702ba))) (q (q (w 0x315c58b804701e6 0xf8602a83e095f3 0x29be3358a6f0bdd 0x1bb25b3c0f10ee9) (w 0x3cc0a247458e8a 0x2e0667d85e281e7 0x19ac2f7813716f5 0x2ea636286970d92)) (q (w 0x107a079c0f501e5 0x3c438b40f580aa 0x29d45cc86a6883f 0x1e146f285828e2f) (w 0x126c34986910b12 0x1d0c01e8683193a 0x220c3454a7580aa 0x1e0c33185c916ee))))) (q (q (q (q (w 0x2b4c58182c319ea 0x1a4c34885890d06 0x2e6602a8c9d007a 0x37941898ca30b05) (w 0x126c53a8b990d12 0x1e143488589193a 0x15401e86830d26 0x2e66605840294eb)) (q (w 0x1543a984c10f49 0x31140d688368f4b 0x1e942978d990d4e 0x1c4c26087ef006e) (w 0xbfa3d2c05510ae 0x1d8460082f519a6 0x10a4483816d048e 0x33d4164859d058e))) (q (q (w 0x2c0c4e187a5050e 0x215c56983f714ea 0x144407989a685eb 0xbd44cc8b0311c2) (w 0x3ce53a8ad307ee 0x107a17ac0551315 0xa2c6e342ff8b02 0x277a20fc26904de)) (q (w 0x107c268846f05fe 0xc9407885871356 0x2b4c6058403065e 0x3cc29f891914ea) (w 0x60c70f88ce81e7 0x42462b44d188da 0xc94268841f08c6 0x302c2018999065e)))) (q (q (q (w 0x77c29f891915a6 0xe941d58c4c883f 0x32745bb888289a3 0x198c67a8aa10b92) (w 0xfdc01e86830d16 0x167602a8ad31606 0xf0c0c184cf04dd 0x47c00f830100e6)) (q (w 0x2cb45a0842919ea 0x14fc3c18b0301e2 0x3cc2ce8ad31606 0xc0447082f88603) (w 0x24c4497814085f3 0x144417c8af90212 0x14fc581830111c2 0x69466542f995a6))) (q (q (w 0xcbc24e89d508da 0x1d1c4f54301864a 0x1e14493868b0cc6 0x15417c8789007a) (w 0x60c17f8140899f 0x18a41cd84cb08de 0x57433b42ff9356 0x4dc50844cb8dfa)) (q (w 0x2b4c42b82fe8b3b 0x133c192832f01e6 0x246429f8c0b0806 0x26842c140f385f2) (w 0x1a242c680550a16 0x1e14493868b0cc6 0xbfe17c803d0d26 0xcd619a8d570de9))))))) (q (q (q (q (q (q (w 0x2b4c0798cfd05fd 0x127451840f38a7e 0x3cc48c8aba85ff 0x322c58340f385f2) (w 0x12744ea82ff08ce 0x1a3217cc325065e 0x33d449444cf9422 0x194c371815d1562)) (q (w 0x19bc1b78ad31606 0x2d9c2f9458381e6 0x1b923d2c69b0b3a 0x194c0ae87a50602) (w 0x2e6424b868707ce 0x160c48c86e10dc6 0x1b0c569853f06de 0x33f4079866f007a))) (q (q (w 0x3cc3438ad30a7e 0x24bc3194301807a 0x2c0c47085110f16 0xbe4372436f8d0e) (w 0x107c49d88bf1422 0x14fc37081df07ce 0x2b4c1b784030d86 0xf4343830109a2)) (q (w 0x163418942f981e6 0xdbc370865305f2 0x2b4c07986eb0602 0x29da079c055007a) (w 0x305c346844519ea 0x19fc34882f98d16 0xc0427180fe8603 0x3fe01e80f30f32)))) (q (q (q (w 0x1a345bb859118bd 0x1a0c2e4869110ae 0xc0602a8c9d007a 0x1e7c3ed89591391) (w 0x33d4345830109c6 0xf4079879901fe 0xc063cd84ce81ff 0x181c098868307ce)) (q (w 0x133a189c03d0d12 0x7940f7855d08f6 0xe941d581cd0792 0x181c0988313080a) (w 0x3cc29f83e70c42 0x19fc07f86890d06 0x379c4b74313807a 0x127456480e5159a))) (q (q (w 0x2adc33f83e708f6 0x39602a80f3007a 0x394346835b112d 0x1a442c98683193a) (w 0xf43458b570cfe 0x3fc344831300aa 0x5cc04540e5807a 0x37cc14b8a4f0596)) (q (w 0x12b40d28b770592 0x1a34222868d06b6 0x327419483310f36 0x164c3418c0b080a) (w 0x249c31086890d22 0x15401e80f30d16 0xc12189c0e501fe 0xa744d98a67046e))))) (q (q (q (q (w 0x3cc07283130a7e 0x11ec4398ba681cb 0x4c43ed86290436 0x138c34486210c0e) (w 0x133a182c7870cfe 0x148411d844b1372 0x362c4ac8c630fb6 0xf9c3a38305156e)) (q (w 0x8ee3cf84e30d12 0x328427186210c51 0x1f6c11c88ea860b 0x8ec1828ab712b2) (w 0x1a0c07f80e509c6 0x32b2072c0f3007a 0x113c63140ff80aa 0x30a41468291160a))) (q (q (w 0x11ec24e89e5027a 0x3cc1fa83f90a7e 0x10a41aa887e827b 0x1b243638445035a) (w 0x8ee3fe86970d9a 0x2e8467a88770f5d 0x39409e87990ffa 0x1c445c1430581e6)) (q (w 0x57467a83138b96 0x1c4c182869f0f32 0x39409e80370476 0x29a2182c05501e6) (w 0x19dc3cc81ad1742 0xdc3fe83050cca 0x15407980e5027a 0x1e645d085c0860b)))) (q (q (q (w 0x574189433181e6 0x1a7c214837b0cca 0xdc11d83050662 0x39409e871307ea) (w 0x4f63f7805501e6 0x8ee6ce8c230d91 0xd5c13e83d9028d 0x69c02a82bb083a)) (q (w 0x1bbc10f888b0352 0xc741f387070c2e 0x1bca0a3c8030476 0xf9c0a38d5d1422) (w 0x350433841478476 0xdc3cd823b028e 0x18841f38c0b080a 0x1b120a3c055027a))) (q (q (w 0x4c437741a78ce6 0x2f2c08f41a98c2e 0x17d42ea80b91836 0x8ee3098129025a) (w 0x17c0d0815d0c09 0x4dc30a85e10ee6 0x6a40d6823b0262 0x51c60b80370e26)) (q (w 0x15409e80f3007a 0x10143cd8e10828f 0x1a5c31083e71816 0x306c5dc41a98d3a) (w 0x4bc2f585cb0172 0x182434e81a90256 0x1fbc09e80e5028e 0x1bcc6ae86ee827b)))))) (q (q (q (q (q (w 0x10b460e8b2c828f 0x9ac1348a0913be 0x14fc072829301e2 0x244a09ec0f3027a) (w 0x133465341a99742 0x8ee2318457193e 0xa243cc8cf50351 0x3cc072813d182e)) (q (w 0x29b414488fe8353 0x11bc0c082890a8a 0x2b44202832f064a 0x14fc11d8cc70352) (w 0x3cc09e80e51412 0x14fc072813d19fa 0x6a60b687da827b 0x4f211dcc631c2d))) (q (q (w 0x318a182c0f3075e 0x2d8c146829112b6 0x14fc18286211816 0x3cc271879f01ca) (w 0x113425c4305827a 0x2ef4631432f893a 0x25643cf848308be 0x2c6c55b84e30fb6)) (q (w 0xc1420083ff07fa 0x3cc29f80e5027a 0x2c5c0238c5681cb 0x3cc17c8798827b) (w 0xbe601e86910cfe 0x4c460583010809 0xf9c17c86890c42 0xf4303867f0d06)))) (q (q (q (w 0x1a2428880be85f3 0x3cc17c83fd156e 0x1a4433f859501ca 0x2a9a17cc055007a) (w 0xbe4065891b0e4e 0x32f434642f981ca 0xb0c2c985910d12 0xbe407980550d22)) (q (w 0xbe42ab803d01ca 0x1e6217cc0e501e6 0x2832180c4e314fe 0x138c29f83010c42) (w 0xc0607982f901ca 0x2adc4ac8af3149d 0xf418084e31b16 0xf607982f901ca))) (q (q (w 0x13c6c48c8b0fb5 0x3cc07282f9007a 0x302c55e403d9076 0x1c2a072c03d1356) (w 0x19ea079c5010a0e 0x3ce079867909f6 0xf9217cc0550841 0x1541de430180aa)) (q (w 0xcc602a83be860b 0xee21abc0550775 0x15419c436f80aa 0xcee02a833a8673) (w 0x206a19ec0550679 0x15451343af80aa 0xeee02a8a2e8773 0x27f21dec0551501))))) (q (q (q (q (w 0x15440943bf80aa 0x56602a81588793 0x2bba01bc055006d 0x15459e43d980aa) (w 0x107602a89e687cb 0x327220fc0551841 0x1544ee442180aa 0xc3e02a830e885b)) (q (w 0x25d2227c0551a11 0x1544c844ad80aa 0x96602a8258899f 0x25aa268c0550e61) (w 0x15445d44fb80aa 0x153602a854c8a23 0xb0a2abc0551529 0x15403542c380aa))) (q (q (w 0x2fe02a80be80d7 0xfca03fc05500fd 0x15428943f380aa 0x1c14650870c80ab) (w 0x2caa289c5970b1a 0x240c1bf879909da 0x13c22c1c4290d72 0xbbc21f44f18472)) (q (w 0x19e42128c0b0db6 0x12ec22182cb045e 0x1dc436585690cba 0x66c37f819706fe) (w 0x10a4481898f09e2 0x1c342c786a30d72 0x13c40cd81b50b06 0x1ae42148903131e)))) (q (q (q (w 0x160c386858f0d46 0x13c4403819a8ce7 0x19cc35c8903131e 0x160c386858f0d46) (w 0x1a622c1c49d0852 0x1a7a339c6df0b1e 0x240a393c7030b1e 0x163c34a473185b2)) (q (w 0x2b418247478d7e 0x1b3c03185de8f0f 0x12223c5cd6b0b1e 0x163c34b4489836a) (w 0x93425e479b8d9e 0x215c2c1424d88fe 0x1e9617783308b07 0x9ee30a827b0d15))) (q (q (w 0x2b844fd81ef1601 0x1ff602f84168f5f 0x200e6d2858b0c85 0xfc2403c23f0472) (w 0x1dcc071847700f2 0x2efa03cc2410172 0x80421448138a7a 0x2b62100c6b9084a)) (q (w 0x1042cf481b84e2 0x20de091811f0132 0x32a2439c1f90485 0x804417487783fe) (w 0x240c60584248403 0x2ae435c888b86e6 0x2a7a100c82f0402 0x108c06583c7074a)))))))) (q (q (q (q (q (q (q (w 0x21dc33c882f0402 0xdb453283168403 0xb2c0c7819a912f 0x22ee11788a30e2a) (w 0xe7a45fc3a7073d 0xe9c18b87390132 0x80435c87610c52 0x21dc33c80cb078e)) (q (w 0x1c6a100c429105e 0x804711471b8266 0x1d86062882a8403 0xe341d988d10db5) (w 0x27e21d9c8770cf2 0x19e439d859f1312 0xecc1f1473b90ee 0x3343bb43b38ade))) (q (q (w 0x20ae0658212819b 0x159c3518259006d 0x1bc443b86790af6 0x32c41748cf8402) (w 0x2d3a468c8770cf2 0xd1439d48e1890e 0xd163ac87390692 0x1b9c1f583b301ce)) (q (w 0x19e441783cb0ec2 0x234410086f110ee 0x20dc1e343b385ca 0x20bc54f83c68e73) (w 0x21dc33c88d10766 0x2ed420487348767 0x121c14885610faa 0x389410c853d18ca)))) (q (q (q (w 0x29541e583c71c7e 0x234435c882f1c46 0x1c3239dc8770cf2 0xd121d9c3b3182e) (w 0x28ec1ec861901e2 0x2ae41e583c71c4a 0x1cec386882f1c46 0x234446782010de2)) (q (w 0xd161d988770cf2 0xbe21d9ca3b078d 0x15dc2bd856700aa 0xc0c4d240558ade) (w 0x233c67983cb0a4e 0x20bc71187050cba 0x21dc33c88d1068a 0x3b460d859e868b))) (q (q (w 0x18642ed899f1892 0x4dc09881390bf6 0x1bc446788d1068a 0x80643b86790402) (w 0x306c08f80ed0b3d 0x1942cf4345933e 0x12541da43d980d2 0x4e41a285da8aef)) (q (w 0x4dc2fd81310c32 0x1cee10083b4868b 0x1b2c41bc49b0769 0x2d467d859e90ef) (w 0x18642ed8345015e 0x4dc09881390bf6 0x69444f86fe868b 0x80407f870b07e2))))) (q (q (q (q (w 0x14ac67e8dd8919f 0x2dc6de8679119e 0x197436585fb0936 0x176c02f806f026a) (w 0x1a8c35c8cfb16d2 0x2bc2cf48cf868a 0x134437f48d1816a 0x1c1410088eb8b2e)) (q (w 0x1a3c0e78dd9158a 0x66a493c12101e2 0xa6414a8107114a 0x167c090801b124e) (w 0x176c1a286a307b2 0x233c46885fb026a 0x43c03b82c8914b 0x1c346e5896680ef))) (q (q (w 0x80403b8287053a 0x1b2c32e849b0566 0x24433c81210ede 0x176c452808d0182) (w 0x233c46885fb026a 0x23d203bc3450d46 0x1c12046c1bf139a 0x1a3c0e7808d11d6)) (q (w 0x1b9c07c803b1bae 0x176c46880650242 0x1864095812f0bf6 0xd14351820100ee) (w 0x8f411b819a80ef 0x229603b811e811b 0x8044d989670e19 0x90407f870a919f)))) (q (q (q (w 0x1974365849b119e 0x1a3c6ec8071039e 0x80407680f10b3e 0xed2467c1230082) (w 0x6cc6f983f10ffe 0x197424d84190402 0x29f438248eb839e 0x73c475808d11ea)) (q (w 0x1b2c07b868f1bb2 0x4bc2ed806d07b2 0x229409188cf0c32 0x1dc1a286a30402) (w 0x3b41ec8122868b 0x4ac2ed8619023e 0x1dc1a285fb026a 0xd164d6868e80ef))) (q (q (w 0xed21ecc495006d 0x80443b48a5891e 0x162c6a4873a90ef 0x1dc37883fd0e1a) (w 0xb0a467c6cb0926 0x1a3c00b88eb968e 0x1c142c588cf039e 0x2ac4386836d060e)) (q (w 0x109421483fd1606 0x233e03b86f10d72 0xb0c493cbef0769 0xd1249dc4930402) (w 0x80411c82c70506 0x22ec49343458926 0x15146a4893b068a 0x186409385db0402)))))) (q (q (q (q (q (w 0x1b2c24988cf0bf6 0x1dc21486f0868b 0x1bc435c8b1d1177 0x186409385db00ee) (w 0xd1438685fb119e 0x162c5ba870c868b 0x24ee03b86f10d72 0x1bc449d88a70689)) (q (w 0x186409385db00ee 0x1c121a2c5fb119e 0x176c1a2893b9a86 0x17ec4678619024e) (w 0x21121a2c0770de2 0x1972422c0df016a 0x904385858910ee 0x145c6448bef108a))) (q (q (w 0xfd41d68d490e1a 0xe144818373084a 0x1dc37886b91176 0x124c1da4877868a) (w 0x109441480dc9177 0xed42798d48919f 0x904385859107b2 0x1c141a28201051e)) (q (w 0x1f8243bc93710ee 0x21123f0c0f90a86 0x32241f4880d0102 0xb2c05784250852) (w 0xd1443b808d058e 0xfa24acc0770de2 0x10942148c8900f6 0x21dc04689590246)))) (q (q (q (w 0x2361a280770de2 0x18640968cf50bb5 0x1bc435c83fd0f32 0xd1604686a300ee) (w 0x249a43bc58f1359 0x21dc34780f11892 0x3524386858f0402 0x1a8c0968619068a)) (q (w 0xdb43658493011a 0x2c0c3c187050852 0x1bc435c812d0c32 0x176c04686a300ee) (w 0x352405b892690ef 0x163c10080650246 0x1a8c1a2870d10ee 0x1442493c493011a))) (q (q (w 0x167c08f80f70eaa 0x804249892711a2 0x1c3443b8c1b0b1e 0xd1604686a3068a) (w 0x1bc41a288a70d95 0x21dc49d887700ee 0x1bc21a2c0770de2 0xd161a28077084a)) (q (w 0x442288cd670769 0x1862088c05101de 0x4cc09485db1a1a 0x23435183450bf6) (w 0x1de35c80770de2 0x12b2046c45b0fb9 0x1b42594345855a 0x88c36585fb095b))))) (q (q (q (q (w 0x35741f98a2d0cf2 0xab42ca80770402 0x48407c8dd88447 0x265c4f785fb11a2) (w 0xfce32e806d00ee 0x88c1f98a2d0d95 0x1974385859500ee 0x19e462187388447)) (q (w 0x1b6c2fd80b91aba 0x1dc11183d307ba 0x1aa111c65d0e16 0xc8c0ce43f3900a) (w 0xddc2188c28833b 0x127423d84c506fa 0x6ac0d685db0e0a 0xdf66a4852b034a))) (q (q (w 0x1c2a1a2c4950689 0xcf2289c5930a26 0x1c444a1459580be 0x110c2e586970d42) (w 0x149c48789c70e82 0x150c2b683d70d4a 0x192410580b70bd6 0x2ecc06586990fc2)) (q (w 0x306406080c70f1e 0x1e3c49786a30d36 0x30406386991766 0x23e22fdc0ab0196) (w 0xf5446947399466 0x21de1c883308eab 0xcc2468c3d70609 0xd7c19d43318156)))) (q (q (q (w 0x24be2398938924f 0x1a92187c3ef061d 0x150c33f4939817e 0xe441f0493b839e) (w 0x19fc2fd87ec92b3 0x1fb609185fb839e 0x259e0e78bb90cfd 0x1a44b5c9b70b95)) (q (w 0x24ec19586a112ce 0x17c39c81dd0fc6 0x73c33f869f0fda 0x5a2fdc7ef0bf6) (w 0x30c3c747ed92da 0x1fb434c493b8192 0x17ee0e7867f0bf6 0x257a3f6c5330769))) (q (q (w 0xde617182e706f2 0x157a4afcb0b1609 0x654045496783ea 0x2acc459496f831e) (w 0x1c5c3fb85830986 0xc344ac49758f12 0x25d422582fb0ae6 0xdcc24f88b307ce)) (q (w 0x1c5c2c187470aca 0xbee33987890fee 0x1a4a459c3250635 0x18224acc67f0b1e) (w 0x1c5c2c18391083a 0x18724bac7890fee 0xe444ba858f083a 0x1fdc38b85830ae6))))))) (q (q (q (q (q (q (w 0x2c244ac45738f12 0x19cc21183e70ae6 0x2ae458145738f12 0x130c21187470ae6) (w 0x1fdc38b87890b06 0x105c3c580368ae7 0x1c9c1c283550ada 0x19cc2b982fb0f36)) (q (w 0x1c5c24e87890e2e 0x2ae43a3888a85f7 0x1e242c184c305f6 0x1e2421487170fee) (w 0x1bbc2cc869c85f7 0x2d7417d44118822 0x163e24f81c68ae7 0x2232339cbbd15d1))) (q (q (w 0x14e426947178862 0x1a642cc86d889a7 0x1a5c2cd86c48e4f 0x2b433247478ae6) (w 0x2bd42b547898bd6 0x1e2e13988468ad7 0x1e6e34f85990df9 0x15cc34b85990d91)) (q (w 0xcec6b580368fef 0x222e2b9856d0ad2 0x2afc2e582eb06be 0x1e641fa803d19ea) (w 0x1a54208857305f6 0x256620884250d42 0x25642b988db1115 0x2dd435085cb06be)))) (q (q (q (w 0x222e17d84110d2a 0xcec4acc063006d 0x10424bac56d0ad2 0x25d42ec4989884a) (w 0xbec20886b716ea 0x1e6a4bac88b0b32 0x1f5c393897505de 0x11e421447278822)) (q (w 0x1e64393879b807a 0x222c2cc86b71312 0x305c2b982fb0822 0x20ec356441185f6) (w 0x222e005831a8e4f 0x25d629d849d0e6d 0x262600780130029 0x254c2c284ed1125))) (q (q (w 0x492449c48718b6 0x1403988f9012e 0x1fda4c5c0c10016 0x104435487470daa) (w 0x102217dc2fb0ae6 0x14ac1da440981f2 0x15ce29e8b4c8823 0xed23a3c2fb0769)) (q (w 0xbec07a47f78a12 0x11ec39b861e9323 0x26963f780369333 0x30a24d3c53b14c5) (w 0xed24e4c4670646 0x340434149cd855a 0x14ec56182710522 0x254c2f7860d0252))))) (q (q (q (q (w 0x1494225821b046a 0x326424386a90a42 0x193a4a9ca551bd2 0x14d41da49d59aaa) (w 0x60444649dd839e 0x1b2c71689dd0d06 0x254c271843113aa 0x1a5c52a8de91932)) (q (w 0xed24a9c9a705f6 0x19ac5c386970556 0x275417d89a712a6 0x1e7c3e749d5934e) (w 0x318c1488e3093cb 0x2bec3ed8ba713a2 0x14ec23d89e50862 0x254e4ea89a712a6))) (q (q (w 0x269e2778bbd0a49 0x1b3a4eacdcf0e05 0xa4424549e58b16 0x68421c86d68917) (w 0xbec19d89430ca2 0x12f221cc35f0926 0x2c5a4a1c377093e 0x1d441da49e78a82)) (q (w 0x27e609880f493d7 0xa0c1458cf90d31 0x1a6459c85f08517 0x1aa4fdc12d024e) (w 0xb2c11786dd0b12 0x467081bf0dbe 0x350c369406b81d6 0x8f42f8812b13fb)))) (q (q (q (w 0xb2c14387d10c1e 0x6fc6e98ac5120a 0x4dc4fe4a0d80d6 0x1dea4feca0d0d32) (w 0x283660d8cfb0fb2 0x1f6460d85510ef5 0x27f42f8806b0aa3 0x4dc50685f080d7)) (q (w 0x7f451249fd8da6 0xb0c38a822f0f2a 0x1aac67086df0b16 0x1aae03586d90002) (w 0x374c4518d630fa1 0x10b43684a258d56 0x1b742c88495144f 0x1ac36c8b750dbe))) (q (q (w 0x8e43a88651002e 0x1aac1418a25058e 0x3c43e54a2d8d5a 0x28b4369812b0c1e) (w 0xa0c16382370be2 0x359c5134a2d8d56 0x5c090806d0ca2 0x1b742c88a250ea2)) (q (w 0xa2436f806b0db2 0x1f440dc82c909b2 0x1ae3558dd3145a 0x1743bd80690105) (w 0x248c03580f901ee 0x183c2f8812b0da6 0xb2c143823d02e6 0x28b43e881b90592)))))) (q (q (q (q (q (w 0x17c2035c6ab1ba6 0x1a6407581290aa2 0x1ab4686455180d6 0x183c4fe85510c1e) (w 0x1ac07586990aa2 0x183c6878ce880d7 0x1b4c6f785d1025e 0xa1c5d7455180d6)) (q (w 0x10c62480010d57 0x2cec2a8877b0082 0x1a64097860f19e2 0x1b4c6f785d10272) (w 0x40c551455180d6 0x3c400c80010f6a 0x154405a811f0246 0x4bc6f786990c1e))) (q (q (w 0x1ac2e886d30272 0x3ac40a80008aa3 0x48c08f801901e2 0x233a3dac551016a) (w 0x9824fec5511672 0xa2c14287d1047a 0x6440a800113fa 0x1a6405a8123023e)) (q (w 0x17443da860f025a 0x2cb23dac55100d6 0x15f24fec0f119a2 0x1b7416187d10b22) (w 0xb1c38a822b0afb 0x27f400085a90592 0x49c30781330d32 0x1ac2e887b50be2)))) (q (q (q (w 0x34441158bd08b53 0x45c881230b52 0x49c34c860f13fa 0xc3da85f10266) (w 0xb0a2d4c06b0ba2 0xa7436f858b0a4e 0x20542f881270c1e 0x1b642a8806b0ba2)) (q (w 0xb2c0b8816f0f02 0x13041f947b58456 0x49c2f88517100a 0x1ed4688824f0c1e) (w 0x93e2a8806b0ba2 0x1c5411582250af9 0x93e12782c9058e 0x183c0788263023d))) (q (q (w 0x8e42f88db1024e 0x403585d10482 0xb24163816d049e 0x1dec07c8bae84c7) (w 0x36c400085a90fb2 0xb1c0b6824f11fe 0x33a131c2630592 0x183c677811f0142)) (q (w 0xb1c131823713f6 0x42d4806b0ba2 0x32242f840a1849e 0xa1430787d1024e) (w 0x405082870516 0x154403585d1049e 0x93e3c18a988143 0x6ac12784390db1))))) (q (q (q (q (w 0x1bc3288bf10d82 0x2cb4624877b00be 0x17c43078cef0fb2 0x3ac34c8133025a) (w 0x17442a885a90142 0x10e2035c6ad00d6 0x400b854319fa 0x28603181af0d5a)) (q (w 0x2dc60188cf1891 0xc241b686c10142 0x194421484251606 0x93c36c8d0d0ba2) (w 0x312400040a18d5a 0x1b441f586de84c7 0xa2e1f381150526 0x2eba1f9c06b1321))) (q (q (w 0xa2c1f982871676 0xe402186c106ba 0x174405a877b00de 0x2834624811f0242) (w 0x28436982630fb2 0x2e441168cb88143 0x3b407580010ef6 0x28605080f101de)) (q (w 0x70a116c2e5179d 0x17c2131c15102a6 0xd9407a428b96f6 0xa0c14287d086bb) (w 0x1484439852687e7 0x145e6a783b48873 0xb1a2a8c0990739 0xa2a1f9c9af07e6)))) (q (q (q (w 0x18c4090428b80d6 0x3d22beca591836 0x1b442cb806b07da 0x183c2be85d106ca) (w 0x1944336828b0142 0x9e2050c00100be 0xbf407a86df07da 0x9e61b2859700d6)) (q (w 0x1b4413c83f30ba1 0x28600080a10d32 0x10b213cc06b1845 0xa2436f428b8b16) (w 0x125416386d10516 0x294c36f428b8ca2 0x1a640d682fb00d6 0x28842f845a98c1e))) (q (q (w 0x1b043cb85a88c1f 0x1ab42e88063165a 0x15f430745a980be 0x1a640d685a900d6) (w 0x284369828b05f6 0x301c6a7800100be 0x227a050c6510cda 0x19443368699035a)) (q (w 0x24ac050800107e6 0x301c336815d0142 0x28636b8651092a 0x28410d82790ca1) (w 0x2454459846e84f3 0x327c65380b5110a 0x2ffc0c481930ef6 0x1f14164879d0fb2))))))))) (q (q (q (q (q (q (q (q (w 0xa2429e85450142 0xa2e00082790d32 0x2ef40fc845f09a9 0x14f447f81ed13a2) (w 0x1b421f9c0010512 0x16441f986db077a 0x28424a8c070dba 0x194413c86990516)) (q (w 0x64c5d386728517 0xb241dec53d0312 0xa2c11f82390fa2 0x413c86990512) (w 0x301c28b40a18142 0x1b7c2c58651092a 0x28467b42798142 0x25fc63b40a184f2))) (q (q (w 0x31e213cc53d051a 0x2145c53d13a2 0x605086d90e82 0x2742050c21f12e5) (w 0x2f021f9c53d08f6 0x138645b84d709c2 0xed228bc3a50aa1 0x12642d545518932)) (q (w 0x73c00b86628b53 0x17466a586a28b57 0xb24163816d1b61 0x18c60d888aa8c1f) (w 0xed2336c2b50e8d 0x112408f46c1892e 0x1b4e3eb86ee8da3 0xe4a36dc93705f5)))) (q (q (q (w 0xb0a3dac5210a9e 0x87c33f47c5845e 0x60c56347d18d22 0x17c44f47d78fc2) (w 0x53c243882c900b 0x21ce28389ac902b 0x8bc38a85a10595 0x1e1e1eb87869157)) (q (w 0x234a48ac5030401 0x206c2b0492b87a6 0x1c142c1870a9037 0xce24b9c58b0b12) (w 0x24418f43398ab6 0x6d40dd819a8123 0x5b40fc819a863f 0x1daa4bfc2c9058e))) (q (q (w 0x183a4c8c4c502e2 0xa4c13589b310b2 0x347435749fb81e2 0x3c408080090026) (w 0x28366ec82930a56 0x28960cd85331745 0xce2513cb7b1bbd 0xc3432e8c690ae2)) (q (w 0x226c3e7852b18e2 0x15c42ba819e8673 0x67c0bc8338833f 0x12845848dd8833f) (w 0x15c42b2819e8673 0xc5c0cfc55b06fa 0x352435c83f506f6 0x10a41aa87050ba2))))) (q (q (q (q (w 0xd541c0819e8ab7 0xe24240881a833f 0x1c146a485650a56 0x352435c819f16ea) (w 0x156c19c870500ee 0x26620cfc5d10852 0x1594295837f1152 0x352424e837d0aea)) (q (w 0x1dc2e8819f0852 0x23ac1de828a833f 0xc1c16482c712fe 0x15942958ca70c3e) (w 0x37640cf82890d72 0xb22145c4291a92 0x156e1fa837b10ba 0x156c30fc97f116d))) (q (q (w 0xcac214828b0906 0x3764295819f0512 0x67e32e8d490d72 0x283430c83ed06b9) (w 0x88c2b285db0272 0x376444a8ae70e0a 0x67c37886e71a92 0x28444e387ce8517)) (q (w 0x1dc506861907da 0x1bc43738d490a56 0xfb44fc481b833e 0xd54149861910bb) (w 0x1c1423d89910ac2 0x14ac0c08c951036 0x1b9c6a48dd90aca 0x206e145819f0de2)))) (q (q (q (w 0x264430c835510b9 0x2b942b0819b0526 0x37642b2852b08f6 0x67c37886e71a92) (w 0x226e5bc87ce90bb 0x67c37888b786b6 0xa2c42e87051bb2 0x21761498e0e8517)) (q (w 0xfb4098828b01e9 0x14ac40d885d0c32 0x1b9c6a48dd90aca 0x187a145c19f0de2) (w 0x174457282890a56 0xa2e6ec8d490516 0x376430fc2890591 0xdf432e481b9a92))) (q (q (w 0xdf60d2881b0ba2 0x67c378856501e9 0xd3a40dc28b07ce 0x1f3c40d83551132) (w 0x118422d870513ee 0x35242b8847308f6 0xdc1be819f0de2 0x209a44cc1790aea)) (q (w 0x60c19c88b30862 0xce614588991bb2 0x9f413f831d0b49 0x283415e8619080a) (w 0x128438287cf13ee 0x15741d58339093a 0x352468d85650a56 0x67c37886f90c7a)))))) (q (q (q (q (q (w 0x15d401b837d0516 0x22a213ec89902c6 0x1c1213fc5750aca 0x1bc41aa84c5116e) (w 0x3d46ec8d49033e 0xf9c0cf86f10aca 0x19cc163431d8516 0x17446a482890a56)) (q (w 0x96432e43399bb2 0x67c37885650672 0xd742ed43398ba2 0xc7c64a87050372) (w 0x60418e828b07ce 0x1bc42b28dd90672 0x329a18fc5d1033e 0x6046a4828912fe))) (q (q (w 0x16962e88dd90672 0xd6c3e7806d069d 0x118422d881b06aa 0x1bc425181c50b4a) (w 0xce40c0831d033e 0xce618f81511bb2 0xce438283f3058d 0x37642e88289063e)) (q (w 0x288c33c431f9a92 0x21d407b821f0282 0x13bc44782690e16 0x32541d581f903e6) (w 0x14ac13e855d0382 0xa2c35c85750aca 0x127418f82b5063a 0x37640c18d4908f6)))) (q (q (q (w 0x1c5c18f837d04fe 0x24944a941f39a92 0xa440db8c5d0bb6 0x37642b2852b03e6) (w 0xf9c0cf86f11a92 0xc7c15a831d0516 0xc9442e840483e7 0x120c2ae8c710756)) (q (w 0x376429582910302 0x9fe145819f1a92 0x9ac57480f9172d 0x1ae46ec852b04fa) (w 0x70c0b28cdb04c6 0xc7c15a81f304fe 0x25442944165863a 0x35246ec81650526))) (q (q (w 0x70c0b88cdb0516 0xc7c15a81f304fe 0x1c140e38223063a 0xc740cf86f103e6) (w 0x1de03b831f056a 0x596096885d0c21 0x376414682911449 0x7b4307419f9a92)) (q (w 0x1f1433941c3858e 0x376414485650a56 0xa2416341f39a92 0x7ca111cd491bb2) (w 0xa2411181ed0c1e 0x712111cd491bb2 0x183c03a816d07e6 0x1dc299885f0592))))) (q (q (q (q (w 0x604295828904d2 0x98e6ec8d49193e 0x5e413188551369 0x15d401b8571193e) (w 0x88c6a48dd900be 0x98e04b83988447 0x158213ec1ed03ce 0x52c63880711166)) (q (w 0x289420481810906 0x1abc6a4852b033e 0x7740f680770a66 0x174a13fcdd904fa) (w 0x14cc2b28069151a 0x88c2e881ad00ee 0x31c2145c575006e 0x19402285d3125e))) (q (q (w 0xa2c09f87a10306 0x15c42b2852b035a 0x17442ba80370d5e 0x1dc2998dd90446) (w 0xc765ee86e48517 0x5d41188ddf0516 0x352413f823302da 0x77410d80770a66)) (q (w 0x1b92118c27d1bb2 0x2b64372427d9846 0x60c5e8814084ff 0x25f2145c1dd0d5e) (w 0x9ac2e9827102ca 0x14ac31987e900ca 0x14cc6a48dd90aca 0x17442ba803700ee)))) (q (q (q (w 0x7741458bd10446 0x8c403b85331bb2 0x36c51386e48517 0x46423d801902ca) (w 0x7c413c87e910be 0x59655681e704d6 0x59218fcb5d00e5 0x35246ec852b04c6)) (q (w 0x88c2e88575006e 0x14cc145866f0462 0x1c44223416580ee 0x2d540a0835900d2) (w 0x1abc6a485710a56 0x174402f8575006e 0x1dc299828b0446 0x59412a818302f2))) (q (q (w 0x15c45c542319bb2 0x174402f8575006e 0x98e111816502f2 0xd6463c815b1391) (w 0x127423d84311322 0x76400882630dca 0x1abc6a4852b0462 0x9540c080770a66)) (q (w 0x6720adcdd902ca 0x10c42334165808a 0x14ac0cf899102ca 0x5966a4847b093a) (w 0x18cc00c821b01c5 0x1dc2998b9b0fb2 0xafc6ec815b0fc2 0x18cc03485d30356))))))) (q (q (q (q (q (q (w 0x15d401b87e10fb2 0x88c2e8815b0aca 0x6603b85331bb2 0x47c09680f10c21) (w 0x18cc03485d30032 0x1dc2998b9b0fb2 0x56c3f082230ba2 0x103430840199bb2)) (q (w 0x291a071c6af0252 0x219442f419d8526 0x15d4295826904ce 0x9fa0cfc05f0ae2) (w 0x38c0cf827102ca 0x17440ad80191bbe 0x37642b2852b0446 0xdc03b85331a92))) (q (q (w 0x1c5c37240198aea 0x38c15e415b835a 0x9c42b2852b1bbe 0x174412d815b82b6) (w 0x15d401b8dd90512 0x2e746a480770a66 0x59603b85330032 0x2b7a0cfcb9b0249)) (q (w 0x1b920ecc5750aca 0x377c07181d9182e 0x14ac3f08165033e 0x15d401b80770a66) (w 0xa242e882710032 0x56a0b2cd491bb2 0xa242e8816504aa 0x14cc2ba80371bb2)))) (q (q (q (w 0x1f5a0adcd4900ee 0x67c52c8125016e 0x14ac0b2825702b6 0x376400c80770a66) (w 0x1dc2998b9c82b7 0x37640ad8bff0032 0x6046bf41658a56 0x57c3f4419f9bb2)) (q (w 0x2e5a0ecc269041e 0x97c39a820f82be 0x1abc61f819f03b2 0x56c5ff80770a66) (w 0x83a0cfc52b1bb2 0x67c2b986330d5e 0x2ffc03b85331a92 0x7662958dd902b6))) (q (q (w 0x10c45ec832515c9 0x7645d1848318e2 0x35240cf826703a6 0x56c5ff80770a66) (w 0x16e20cfc52b1bb2 0x230a0ecc5750aca 0x209c1d588b305e6 0x127423d856106b2)) (q (w 0xb1c2e8420f97fe 0x15d401b86e516f6 0x67c33781651bbe 0x67e03b853302b6) (w 0x67c107c431041d 0x1dc29986331a92 0x14ac6ec815b17fe 0x14ac07185d0833f))))) (q (q (q (q (w 0x1dc2998d491bb2 0xb1c071c1651bbe 0x244092416582b6 0x14ac0b2819f01ee) (w 0x2460ad8dd90032 0x5b45ee81d90dc9 0x21640c0801102ea 0x86c29580f7169a)) (q (w 0x18cc107827c82cb 0x35242e880e302ca 0x15d401b80770a66 0x14ac6ec815b17fe) (w 0x3762071c0910436 0x18841c341659136 0x6642af80850ab6 0x7e46e2801b0902))) (q (q (w 0x183c3f483f313a2 0x60409181210592 0x56c5ff80190d5e 0x14cc07189fb0122) (w 0x14ac6a48dd900ee 0x24200cc165066e 0x6600c80e303e6 0xc7203bc445087d)) (q (w 0x25d2048c443088a 0x56e40880e388f6 0x128421987a50c59 0x18cc1c885050156) (w 0x7745c881df0b3e 0x12841a941659612 0x67e00c83b48333 0x16fa0ecc7190769)))) (q (q (q (w 0x141410041f387aa 0x21da111c3b5041f 0x361434c423185de 0xfe429e848a84b7) (w 0x596063816484bf 0x98e17d8551006d 0x17ea13ec54316dd 0xa2e1da827f855a)) (q (w 0x23046b6827f107d 0x28d40bf827c863b 0x77c293844d0862 0xce60b2820b03a6) (w 0x1bba1bec2fb0515 0xa2c32d4387972a 0x1e9432c428b85f6 0x193c1c880370af6))) (q (q (w 0x19743288653138e 0x1ac56c43998a86 0x9c400c8345041e 0xe6417d854317fe) (w 0x192424a837c8733 0xe6600c83990fe2 0x1b6410787190515 0x77c45580190732)) (q (w 0x59406583390156 0xa2e107819e82cb 0xabe45782af0ddd 0x1c0a19cc4fd09a1) (w 0x19aa1ccc68b0a62 0x325221fc669150e 0x191a223c16710b2 0xacc230c1cf16f2)))))) (q (q (q (q (q (w 0x271a240c2b30c9e 0x1184327448b8a7a 0x1c5412b862688c3 0x61c0e78bd10082) (w 0x8bc1098123045e 0x2862268c56d0586 0x3bc3ca815102c2 0x1a0434186270f2e)) (q (w 0x2f2c38a82cb0b42 0x73c0c384d1018e 0x13462b682c3045e 0x22ac34187bf0c4d) (w 0xb0c0e780c70182 0x134408f84d10ada 0x96613f856d04b2 0x73c3318b790cd5))) (q (q (w 0x96623082590902 0xed2230c0e70601 0x286438a448184b2 0xb4c16a835289a3) (w 0x157e0c78a348a53 0x157a2b9c5b50589 0x1c5416588a303de 0x23c423b41ef845e)) (q (w 0x167e161822f0abf 0x167c16581ef1361 0xb2a2cfc2c3045e 0x16ba2d0c22f1362) (w 0x37cc2d2cda50b22 0x16d626088a313c2 0x167c2da81ef0b41 0x16864f286c883df)))) (q (q (q (w 0x16e60868b5d0981 0x167a2e8c59f11e2 0x7bc23b459f8b72 0x7be2cf822f0ba2) (w 0x2cbc26886db1469 0x28641634477845e 0x16243214225844a 0x1ffa2cfc5af09a3)) (q (w 0x7bc23b85af8ee2 0xb2c0da8a3488ef 0xb0c1178b2f044a 0x31ba23bc1ef08ee) (w 0x7540eb82b1096e 0x8bc4d8849f041a 0x7544338a9c83ab 0x27143d741d5845e))) (q (q (w 0x319a0ebc22f153a 0x7560ea81d7036a 0x11dc0ea85af0585 0x25cc38641d583de) (w 0xac63ff82c283af 0x7560f7878103a9 0x1e0440489e11091 0x2d740ea44779942)) (q (w 0x20244f08c9883ab 0x16be0ea81ef0f02 0xb0c2dcc5890d99 0x21ec0da8c988ba3) (w 0x8bc3c087150596 0x7bc2d786cf0ba2 0x59410b41d583aa 0x7bc3a081d48b5f))))) (q (q (q (q (w 0xa0c268851a83ab 0x4d4500888483df 0x246a268c0030b96 0xbe228dc029004e) (w 0x8470c45d187a6 0x24c40c584468bb7 0xb5c4b0463d8a82 0x279a323c141028a)) (q (w 0x77c10982190c7a 0x1459f8aa68c7b 0x315c0d685788c9f 0x2de423186c90d2e) (w 0x75417d8259006e 0x84c10d89830e82 0xf2c520457983be 0x77c2a0851b0c9e))) (q (q (w 0x260c3278da31306 0x258416b82190c7a 0x191a10cc1df0af2 0x1b322bcc931127a) (w 0x3e46be467393de 0x150406380cb0af2 0x260c10c864f03be 0x15e60a988128433)) (q (w 0x25e22d7c5af0421 0x1be62ba8565043a 0x1c360af82330b5d 0x2b3a289c51305f5) (w 0x150409e471785ce 0x134e27184d2827b 0x217239acca112a5 0x14ec1ac47958a7a)))) (q (q (q (w 0x67629e819c86b3 0x9f23d0c54317fd 0x16d417d427d8302 0x89e11389628b6b) (w 0x2a6a0e6c5390399 0x12844a447a5800a 0x5a60b48a008f5f 0xbea2ccc59915b1)) (q (w 0x14f44fd47c5900e 0x16a615985a88f9f 0x2f0a1aec59706b9 0x124c49348078a86) (w 0x11de23b82fa9023 0x2fa3b1c4910ec5 0x1439740bf8b26 0x204e1728a648e5f))) (q (q (w 0x1d7a126c49d0499 0x1dcc2be475f855a 0x7be14481ee8afb 0x2f4a40dc83b1355) (w 0xb9442748279076 0x212600288fc907f 0x283a325c5410c95 0x14ec052484f85c6)) (q (w 0x1fb628287ec814b 0x3fa42ac2fb1271 0x14f44d340ff89fe 0x217e0e7866c90bb) (w 0x8b2432c5090d81 0x63c1de422d8612 0x219e2c88a88877b 0x1f5a072c83b01c9)))))))) (q (q (q (q (q (q (w 0xab46ba47d78016 0xc4e2fd8312855b 0xaf2128c1cf04a1 0x130215ec2b505f6) (w 0x13f43b147c58f8a 0x2fe28780be8ec7 0xbea3afc4950ebd 0x164419c41ef83de)) (q (w 0x21d61708c0c8673 0xde2052c49d0149 0x24c5c6437985be 0x31606283b290ef) (w 0x1f5a1d9c53b1331 0x126c18947d78a86 0x8f411b80068627 0x2266231858690f7))) (q (q (w 0xa24270489b8fea 0xa441468c6289c3 0xb0c23b82b0851b 0xac440082c28563) (w 0x11de47186d28563 0x22a62ee85910bb1 0x22ae2ef85890bb9 0x3ea457c2971619)) (q (w 0xa74090892d0076 0x24140ca859f03de 0xe140df8ac5010e 0x7be15885b51146) (w 0x18c45589e1196d 0x17c0f781d50a9a 0x256445548a38f02 0x15b40ea88a31012)))) (q (q (q (w 0x22a2451c05f03de 0x15b40f788a312b2 0x7be161805f03aa 0x6560ca8197130d) (w 0x2d4a451c1b51799 0x167c4828225034a 0x1e040f782c30ada 0x754451854d0936)) (q (w 0x318c63a8c2a844b 0x1e0411289e10a9b 0xe470942259146 0x186c2c886168f03) (w 0x1a342c886909147 0x1b7620b86dc916f 0x16d423b8a45174a 0x7bc11582b10832))) (q (q (w 0x1644161822503aa 0x105c36c48c38586 0x29144618ba511c7 0x16d423b81ef0456) (w 0xb0c0ea82b10832 0x238c522422b844a 0x230c2c886dc9187 0x13cc5228561007a)) (q (w 0xa6c1648e390a76 0x11dc4f0822b0b4a 0x89416185b50982 0xcdc158841903de) (w 0x7f429241d583aa 0x7f671b81d483df 0x17620b5c30302d5 0x18c4db422580c6))))) (q (q (q (q (w 0x177c36f87030457 0x32fc37e42b18b16 0xac42ec86d30db2 0x63c0f781fc8563) (w 0x75438a822f0596 0x1a220eac1d511e2 0x135a0f7c6f50a62 0xfac2f941fd9302)) (q (w 0xbe407a83d51bee 0x26e4344422f8762 0x12f46d984b88587 0xc9e193847d1392) (w 0x17242e58a3d0bbd 0x16d65b885d689e7 0x1b4e1cd81e309b5 0x29236ec7d10cc5))) (q (q (w 0x2eec2f54327864e 0x1c5634e869f0d4a 0x1f46331850b0d15 0x230e69981971345) (w 0x19b2279c4f30ba9 0x17ac2f385fd0a02 0x238e60a86f48cdb 0x19ce36486730bdd)) (q (w 0x23ae370852f0de9 0x206430382810d25 0x23f623989f69033 0xb1c164816d1469) (w 0x2fac238492f8f3a 0x2da43c7446788ce 0x24e619b8c110fc6 0x24e23a3c5fb0e8d)))) (q (q (q (w 0x172c097860909a2 0x124434f44d18d3a 0x20f41ce49398d42 0x24f66f186c8907b) (w 0x254633185350cf1 0x254e34085350d71 0x19f2018c0310c7d 0x754000447588ea)) (q (w 0x190431440eb81d6 0x3aa31fc01909c6 0x1f4c01e8e310876 0x1e7c215845708ba) (w 0x19042b785710452 0x8ec00c88d70886 0x120c3fd87db12b6 0x645d3801909c6))) (q (q (w 0x1a7409685d48877 0x18821a6c34d0c26 0xc1c11d82a10852 0x138c4e887fb12b6) (w 0x156431f80190a56 0x10ee00c87db0876 0x11762ff85310bd1 0x1886350835b0d2d)) (q (w 0x2e9a21dc43b0f09 0x1a3231fc4831072 0x11f4197464186b6 0x4dc6c782c2865f) (w 0x256a3e9c4a51bb6 0x643c287fb89c6 0x8ec0fa87da92b3 0x1e144618d3312b2)))))) (q (q (q (q (q (w 0x1bf221dc0190876 0x266a4acc6c9082e 0x4452149638876 0x20aa4b9c00d000e) (w 0x272c553482b8436 0x25f60ea88fe92f3 0x7c613281f1021d 0x227a132c1d113b5)) (q (w 0x125c2f7497f834a 0x8f401887989303 0xc61fa83fd02a2 0x173a3cdc79b0f31) (w 0x32ea4c3c5d7082e 0x136416489050536 0xc0663983009333 0x1b8c1f386850f6a))) (q (q (w 0x10943cc830707fa 0x2e9c2bc843b0d16 0x75414d81930312 0x266635984291332) (w 0xc1e18384b708a5 0x63c0c9853b0ac1 0x1a0c463866a896f 0x3a41f1499b8d86)) (q (w 0x181433786630722 0x1b8c40b83e0934f 0x644cd89a716fa 0x1b2c5be8678934f) (w 0x3ac21089a70dfe 0x128455f87a11602 0xc0c218846917b2 0xb5426e851f0f32)))) (q (q (q (w 0x14ec638855d061a 0x6240a781530886 0xfe41fa83fd07ce 0x12dc0c78193174e) (w 0x624074830087f3 0x1864373801907ce 0xff435c87990f6a 0x64c5d384b707f2)) (q (w 0x11841354301831e 0x624180868f18e6 0x1ed4373801907ce 0x64c5d386b90f32) (w 0x12dc1fc83fd031e 0x19bc45085f28603 0x1812230cafd039e 0x13742308611118e))) (q (q (w 0xf9c10d82410a42 0x83c1fc84b707fa 0x7540c78193174e 0x118618083f90a4e) (w 0x153c00c88a50b0d 0x83c25b84698a42 0x73c0c78193174e 0x118623083f905f6)) (q (w 0x2dd42c788b318e1 0x1abc34384090b0e 0x14842a78189029e 0x63c0c98ba7096e) (w 0xf82204c3f903aa 0x10241c88ba718e6 0x153c00c83e70312 0x64c5d384b70a42))))) (q (q (q (q (w 0x15e21f0c3f9031e 0x63c0c98ba70312 0xfe410784688813 0x63c25b8193174e) (w 0xd5465f8998841f 0x13743cb84291336 0x172421082fb0d02 0x148410782fb0366)) (q (w 0x26841f083f90812 0x11841f084090cc6 0x1ac15f420f8602 0x40ea869905f6) (w 0xf8613f86508603 0x754293821b0602 0xfe40d2820f0002 0x2afc5888798841f))) (q (q (w 0x2e9c10783b10e4e 0x12dc1fa818f0326 0xc0634a8798841f 0xfe61fe860b0f31) (w 0xa6c164820f11fd 0x1a5a204c1d502a6 0x171a210c60d04e6 0xa7447f446197fa)) (q (w 0x285c4af446983aa 0x376c1da44b788f6 0x17cc10e869a8b1f 0x18663fd823a843b) (w 0x14f424181810ded 0x48a12fc29104be 0x272c2ed88df0176 0x193c0c68647174e)))) (w 0x97c4c18c57027a 0x5dc1d50522 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,12550848575),(12,1982587),(18,6899911046515666509959),(24,76472860120860647828562073),(27,507950),(30,133605495595214),(31,1121530463943147702),(37,1071971074416402571),(38,106115422945461),(39,9335174031210079281335),(42,299617459219596615550576746528),(43,8892262983769162653838),(45,66498447197157976588845200),(51,132505043869835),(53,14362001441),(59,36574175502955779451183151),(60,9187559530828378996889),(61,114910240563337),(63,9150666025084814098529),(70,139104127246507),(72,9334845201358951080026),(80,4464404833902378016800),(82,1139543212044173516),(93,1139534413333717165),(95,100614307520609),(98,14429905043),(102,118211393020039),(113,16980517059),(114,121510464962760),(117,14362820694),(121,136355683680375),(122,576514084792041504),(127,4501550550019692224574),(128,1126006572088516762),(133,4888650045273050160951217225130016),(134,1117024662808698958),(136,990878239617589387),(137,517946396499173414),(142,86321730314382),(157,2028404386284037923462673126735878),(159,74960559017599351705911430),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,614090803299299220424373952544),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(170,107214464712872),(172,576523981604839483),(173,16980140143),(176,11275657350),(178,1121499123834839191),(180,824243954093621272),(181,131957033328807),(194,102266125508746),(195,101167351947411),(202,72845455328593169156866193),(204,113813011087502),(205,1089970077414260850),(206,139100771729565),(207,1089941486487584830),(209,5276264235127957438502),(211,8265069192108703334433),(212,1139547611231297705),(225,106115490013355),(227,131954281685136),(228,702645114417717281),(230,1139544310817661106),(231,516155),(234,1581239),(235,1135040162104877170),(236,1080934287501344830),(242,837769598330101906),(243,1089971177462849682),(244,1089973376486105234),(247,1135030263882932320),(248,56826413419416140163268748),(249,5608458770086332391440),(254,75566866831512464336035991),(256,16241320050),(260,14429921343),(263,1139547610023338157),(266,968376736504135827),(268,133603213631566),(270,864774697379110967),(273,8928800659505318387774),(274,8855085735304879267855),(275,100617461899411),(277,4169428079254035619857),(278,63173790476715710720688274),(279,76167935022434130166677536),(280,35667554893689309088047126),(285,9335174031206992150696),(292,623997044361407779714067169424),(294,1126032411954069677),(295,132506252230813),(296,3712052378170168827653900531400730),(297,549472143847800858),(300,639039),(301,7896071217903967928342),(304,101166412406919),(305,864758206584119358),(306,4612203982416274448413),(315,9335178534809304211644),(316,1139540460647653546),(317,837755300987322429),(318,132506319282349),(319,12885418031),(325,1089941485950525502),(326,1139535512979595432),(327,12416393279),(337,136355549028442),(340,8154023897061214609437),(342,623994321104969183787210891296),(343,1080987069696835665),(344,623994323244863589118613512239),(347,1008889889078911009),(350,292768064666468384),(353,8265006138415116664865),(358,6715263404610951700495),(359,9335178504020361101482),(360,132506990543024),(365,1085491220020101314),(374,6789199049178161004692),(377,132505044328583),(378,7600635086198767337519),(380,576514084523606048),(381,1572993),(382,4612194978517701885969),(383,1126032412826509485),(384,9335065932722649694272),(386,531473140380385302),(387,128107131838632),(389,1049431081818857606),(391,5071204093573932203134266942660634),(392,35666890743346460969328665),(393,72542633375163836296192038),(395,1013426478418354370),(397,113263389532298),(398,8265105220905453953087),(399,1139489880159633542),(400,38690238463189493366661179),(403,76473782548160517324259508),(405,2048241),(407,1121528812326723753),(408,680108420758126662),(409,47153494035810483368894497),(410,138554573062273),(412,549505682576826430),(413,495439944778039310),(414,495439394686681102),(415,6862891440529069260833),(416,7084391982655930638369),(417,1076484020429799631),(418,549504033309073455),(419,4722915988552020377655),(421,130855844044995),(422,1008911880117420065),(427,531473140380483606),(428,139104597450940),(430,508960090381090833),(432,623997346519066691626903617670),(433,74962293209714411527741616),(435,113809789468807),(439,396364601467912214),(440,954878033860771985),(444,1139547061341659341),(445,1013426478418247825),(446,864758206584176687),(451,8855446079355061403737),(453,72543814259588907627249807),(455,4353868498392762753046),(457,138553297805468),(460,138550948356198),(462,117661972979858),(463,133055135768722),(464,133055269986450),(471,4612217506412718727230),(473,9335137999663140503740),(474,576527830432464958),(475,138553498763357),(476,508960090112655377),(477,4722915982503162921015),(478,76473745411448850015985837),(479,7932793588508476964943),(482,1013428127685329041),(484,563003285104230429),(486,14429569159),(487,4722911475606074622008),(488,563016481593065532),(492,7584211006),(493,136905506594969),(495,702640713217318928),(496,117660629778495),(497,549489738181656602),(498,4722897968104921849903),(500,995401632870244488),(504,136902151110809),(505,1139543209426755765),(508,1139534415615557660),(515,138553499295900),(516,1139534413736288408),(518,1139548157698859165),(519,3800466176182080364561),(520,1130473883133919294),(521,4501419935184466886730),(522,7822122132917426733192),(523,463918595744325646),(525,9150512881256066572303),(526,414381199000559645),(527,544988887132012576),(528,7600923335263932358715),(534,4722929497701635285054),(535,864790096045735999),(536,1982691),(537,80273610948710),(538,20771641885501191638727450233615540258),(540,9187523489386238115992),(541,16711630971),(542,8596714223584733315110),(543,1013426476605358134),(544,3800470679781707800623),(547,75564763641458391331954842),(548,819741454247182390),(551,576529479699906619),(556,106115422855322),(558,1135009370880303128),(560,7121262966551993565200),(562,138553566240924),(563,9224444017824461389992),(564,9335169500119573962904),(570,1135009372893569078),(571,74962255901851660701016143),(572,133055337078985),(576,576527830432464974),(578,9298280542512568869048),(580,616566986126356214876519014573),(581,16980238523),(582,15101239453),(594,105565599522880),(595,508960090113040416),(596,4464621031976145002543),(597,8965991419317903925386),(598,113811735650449),(600,1089994267609227360),(601,12282175630),(603,76473524293736337088463017),(607,1121528812259319953),(608,138555110064257),(610,139104395854000),(612,118209782104209),(613,1080963973643624487),(615,4722915988552020713534),(616,67707483715257492971192353),(617,1139547611231699154),(620,136902151110825),(624,626473226745233933762785927346),(632,136903493427381),(633,623989486730117550786159575056),(634,9150688575523980214422),(636,76171551124784806201032882),(637,4501523518525920698394),(648,72543149811963949249708079),(649,133049564938337),(651,121510397894811),(653,1094484123408851079),(660,130855776837774),(675,116009685147786),(678,9335137974922182492328),(680,4722915986902283173935),(681,8375353294700285845542),(683,326705303029424657140298002605847475847230),(685,5132043908952961355353064555905196),(687,1121528261564104848),(693,1116998272919207993),(697,58337459990925591380901914),(699,4722915986902954262575),(700,9335142475223409205418),(702,842257252689756246),(704,14429577351),(705,1121528813466951794),(711,56220658998804295199473688),(714,644075225155715142),(716,508942496047685664),(718,4169401060405050613785),(719,9298276004824792498305),(720,1135039061318180942),(721,9187564047075276095689),(722,9150666023438097121409),(723,10336018579),(724,463901001410535466),(725,12214329398),(726,1126006022265520285),(727,1121499123901980838),(728,139104597057709),(729,1080944184179867760),(730,100065222778896),(731,1008911879848984609),(732,1117005965943611470),(733,9150593952648576835612),(734,35666521691354353029759001),(736,7932942210597533524001),(737,702641815480746012),(744,4722911471756710117408),(749,1094477526070321287),(753,684627416971264024),(765,12885426239),(768,1116972981198831736),(775,106115490021547),(780,1139547611231322284),(783,139101174456496),(784,8855365002463449587776),(786,6936818046562083356826),(787,837749804301860922),(788,136905574187208),(789,562985691509096496),(790,927821796849270862),(791,16980385949),(792,4722875425365625643025),(793,80273610948698),(794,1008886590141939808),(795,544971292731129894),(796,137455128305850),(797,9334921798841869369497),(798,1094477526070411414),(799,76473782584192063927566509),(800,8855274878243026100282),(801,1135006073687965820),(803,73449143448125039587704966),(805,8966085996559346057350),(807,1094506113641406611),(811,130857723052202),(822,614076294640189575601580392472),(825,614090802635468642497459511328),(834,85768752554011),(853,477901379161649354257208656018),(858,9335178530960006799548),(864,4722915986902283313214),(872,819741453911638070),(873,9224466535823470715027),(874,139104395993282),(877,12349448321),(878,9150449853955188408377),(892,4538191809097368838169),(902,1121499123834757255),(904,1080969473349263407),(905,16107815023),(906,74962256262174269264887864),(907,132506722246861),(908,1966191),(909,4722659247634904195089),(910,1117015860474355808),(911,13355892871),(912,113813211979918),(913,136353267245134),(914,136355548946544),(915,1597526),(916,508963937799643153),(917,927843786075037774),(918,4464621029225755320337),(919,102816619348115),(920,1085492319867273425),(921,864776896872423488),(922,139104932995150),(923,137454927315139),(924,100617260548239),(925,8928800659505587011646),(926,8855301932278463569979),(927,10268819591),(928,1974459),(929,12886425663),(930,123157517099104),(931,864758206584176704),(932,8265069192107898028065),(933,864770299802632225),(934,16644751479),(935,136351656632407),(936,136353804632183),(937,16644489335),(938,4722803382616873762841),(939,8965991420966902775942),(940,118209782169742),(941,136902151209113),(942,76171551124784806201073842),(943,508942495175229478),(944,118211795673235),(945,544997684231585830),(946,7158178974346951868550),(947,9335169527061703049402),(948,118209782194321),(949,139104396050640),(950,9335178533711000649930),(951,13892796561),(952,16175079631),(953,14429659278),(954,14429667481),(955,118211392749703),(956,84672663699510),(957,963850593868234838),(958,118207768854664),(959,4722659249834732945440),(960,465519862226156918735029526667),(961,16175079625),(962,16912957563),(963,4464643538427195088921),(964,7084369463005371957271),(965,4243043903368260198426),(966,1134987379708313724),(967,864771402066083904),(968,837755852756664378),(969,1085498367650832557),(970,139100771664029),(971,139103322104002),(972,1139534415615557826),(973,9335065932723656442050),(974,1139548159443738797),(975,1139547611231699126),(976,12617998475),(977,8264798949191549976654),(978,118210050842771),(979,6825975415691614281766),(980,1085491219147604166),(981,136902151151773),(982,128107467563142),(983,13960339595),(984,963875885588340800),(985,819735405792378934),(987,136905573802137),(988,9150593984536427307062),(989,9150593972441799458873),(990,1121496924475826326),(991,13892796555),(992,13893066891),(993,1013409980038627382),(994,1135039059909247105),(995,9334921798839721664636),(996,9335178507319298637978),(997,102816753819802),(998,6899902018972895789110),(999,139101174456477),(1000,102266796171322),(1001,8265006138415117197345),(1002,133055739748507),(1003,1089973926375932043),(1004,12550611091),(1005,139104933011640),(1006,16980492475),(1007,819734300173066256),(1008,12550815883),(1009,864771402401169472),(1010,117661636870283),(1011,702645110793838625),(1012,102814740168794),(1013,14430003350),(1014,4722884457306039967806),(1015,12886392895),(1016,1089988770453708864),(1017,2048111),(1018,1139547611231699122),(1019,4722915982504236867646),(1020,1080966173405634672),(1021,139104933011625),(1022,644071377401937999),(1023,138555109933185),(1024,136355549806721),(1025,9298239976027773534337),(1026,644071375254192175),(1027,1139541562776576173),(1028,139104395731117),(1029,1135039057694302232),(1030,121508719665298),(1031,117661167575174),(1032,508950193299922958),(1033,136905305596117),(1034,9335169526511745499309),(1035,133047752777811),(1036,1135009371148263485),(1037,118211594535112),(1038,837755299443515453),(1039,1134992872366907438),(1040,927847083804196911),(1041,113262583472192),(1042,80273610948654),(1043,128107534762190),(1044,121508115734677),(1045,118209782366265),(1046,9150670558927856730280),(1047,16242098295),(1048,131954281152575),(1049,8929192518855072825478),(1050,113809789468817),(1051,4722915986900672561199),(1052,1126030762283868333),(1053,1761475),(1054,72543814282109105122459792),(1055,136905507078357),(1056,4611978786491785805853),(1057,623996740321928747607938793624),(1058,8301863587869980000400),(1059,517946946456313882),(1060,1499283),(1061,102265051635847),(1062,100061598310439),(1063,136355616891085),(1064,67707557569739948162424879),(1065,1126033510593151158),(1066,9150449852302700060736),(1067,1990897),(1068,1126002723596443802),(1069,35667554709024130031992854),(1070,1139547607473234090),(1071,549504033107746875),(1072,6530642832140206915598),(1073,55617118538808251510825103),(1074,4722915978654872363070),(1075,4464621029225822289967),(1076,8781614063219014484102),(1077,8781587041617827709063),(1078,4464503913093844484121),(1079,563014832191553595),(1080,6604465837232668205078),(1081,4722915985253485469751),(1082,121510465020110),(1083,14429872275),(1084,7084369463007519711265),(1085,869296444452053127),(1086,35667111987164711735386134),(1087,4722875446807511826479),(1088,1085484072456282306),(1089,3800385093794521276433),(1090,13892763783),(1091,133605092925590),(1092,113263053447302),(1093,113263389532307),(1094,139104396001450),(1095,1085484072456175761),(1096,1139543212044034234),(1097,5132066196709334836635984031096977),(1098,139104395952309),(1099,75264487721597472930914498),(1100,16779075755),(1101,9335178538109382312107),(1102,1400971),(1103,463901001410535438),(1105,1117024659453255708),(1107,15101190289),(1108,1117024658647949328),(1109,1135043455203942416),(1110,9224444017824461439114),(1111,9335178534809304047797),(1112,73450545544810724404510870),(1113,121509860958346),(1114,139104932987093),(1115,1117024661466521658),(1116,131951059542065),(1117,4722915986902954401854),(1118,1080943079768596527),(1119,134706416476306),(1120,105563317329944),(1121,1139547611231649965),(1122,118207903088787),(1123,4280162589091381600311),(1124,6825826766117115674646),(1125,118211393167510),(1126,8302003220902328230038),(1127,8301845566324644954248),(1128,4464643538427194843158),(1129,576514084792107040),(1130,7084252354570109820987),(1131,12483256422),(1132,9150670558927856992456),(1133,963883582840430656),(1134,968380584526274698),(1136,9335137999663073304749),(1137,76170591209447962200899616),(1138,9298280542511965020361),(1139,1135039055748030576),(1140,12349530259),(1141,138553498493024),(1142,968389382633021643),(1143,14362992779),(1144,16711688361),(1145,16711557289),(1146,132504104665233),(1147,626456299680560257235109888134),(1148,100617260548230),(1149,14429937811),(1150,8744265651027836411951),(1151,9150454358654328406168),(1152,8302030244699451285698),(1153,1085491219483205826),(1154,12953493680),(1155,131954348826768),(1156,62871522186868501603516555),(1157,869296994879168658),(1158,136355885326525),(1159,10335953035),(1160,106115490029747),(1161,74962256122560483807133840),(1162,16241320039),(1163,4722929497701635285051),(1164,138553499295945),(1165,1094477526070509718),(1166,1116994970424639603),(1167,14429634695),(1168,1761415),(1169,1843405),(1170,4722803382616336891921),(1171,4169459600052776476686),(1172,72543149884003947343372326),(1173,4722911471757045719072),(1174,1204366),(1175,76473782453560183587504307),(1176,1094477526070542490),(1177,123159127646304),(1178,9335169527061702779069),(1179,12953518253),(1180,131954281144384),(1181,968379483135492160),(1182,1080977167783485511),(1183,133602675793983),(1184,35667111987164161644027926),(1185,1085497266461343889),(1186,1116958684795871261),(1187,596759038729620383174513614880),(1188,130855844044939),(1189,9298023757610289201184),(1190,118207634554904),(1191,1008906378531954727),(1192,1089973376619864118),(1193,133053994713211),(1194,13892763787),(1195,5608490317826732245016),(1196,8855364958482313379854),(1197,16712106153),(1198,905307647808536721),(1200,1094498968359362743),(1201,12483256440),(1202,968376736571383955),(1203,9335178535359059796149),(1204,4612217503663067455550),(1205,475412500584520231465588883470),(1206,14429904959),(1207,936852637952909448),(1208,13087727702),(1209,837768498281513083),(1210,139104396083395),(1211,1139543762806620361),(1212,1094477526137757846),(1213,8892402629997260972201),(1214,1116998823077904536),(1215,797193762584780814),(1216,927825093571960856),(1217,16309403835),(1218,1139544862452711644),(1219,7600707124548801265678),(1220,107212048482320),(1221,113261979787408),(1222,900821639964467334),(1223,136905372475561),(1224,139104395853993),(1225,9335178532060927746253),(1226,1071971074416623761),(1227,13892763793),(1230,837755302396936330),(1231,86321730297995),(1233,1139547611231781084),(1234,12886392878),(1236,133605092409491),(1238,576527830432464955),(1239,106115221495953),(1241,139101174431901),(1242,1139516821147680944),(1243,4169428079254035374094),(1245,8929061901821495361670),(1246,2072687),(1247,103916399648918),(1248,4169428084752130891790),(1249,1990894),(1250,1990863),(1251,2048207),(1253,1094477526137757831),(1254,4722915986902752960559),(1255,113809789468811),(1256,1139548160517415093),(1257,4612122917624928018464),(1258,16912441446),(1259,136355683942519),(1260,13624287371),(1261,562999985160208413),(1262,576525631207882811),(1263,8965991420966903046278),(1265,851282596369686674),(1268,136905573720217),(1269,74961296842296065633665086),(1270,7084198295981418356761),(1271,4464621008332886638617),(1272,84122707067015),(1273,10268868743),(1274,4243215057748501389391),(1278,12550643847),(1279,1121528262906503368),(1280,100615448510488),(1281,14429593735),(1282,74962293209714411527602344),(1283,436899747295928345),(1284,16980533486),(1285,1085498367919128681),(1288,508960090381475872),(1289,118207633956927),(1290,8855256877040736411698),(1291,1139544312227045589),(1293,968374534997622918),(1294,1228939),(1295,4464404833902377828377),(1296,4722659247085215547417),(1300,4353697344013394558998),(1301,16309215379),(1306,98968060395688),(1307,12214788186),(1308,35666521691353802938302489),(1310,4612122903329330561056),(1311,8855121781696299016225),(1312,9224466535823403532434),(1313,837749804301860987),(1314,136355549028454),(1316,120956816359563),(1317,124806851911818),(1318,106114483200145),(1319,837768498281513018),(1320,8117522241875204046988),(1322,136905372393641),(1323,619043773083218630849585438749),(1325,9335174003719671251113),(1326,13892788359),(1327,102814740168732),(1328,12952510513),(1330,1121528263443390664),(1333,83570467921944),(1335,62266395009596707683442736),(1336,44131105699797613446176793),(1337,8781614063769106317451),(1340,100615448510510),(1341,6973418749048488607773),(1342,4501537040870077489214),(1345,4464621029226359300121),(1346,1080966725309087856),(1349,134703127920821),(1351,648567828726947869),(1352,132504104689837),(1353,139104932528309),(1355,16711614581),(1356,123708481487005),(1360,132506252378306),(1362,66498742345067553988214924),(1364,9224444023323630477517),(1365,963870386017124486),(1367,8929061901822569136274),(1368,1085491220087062685),(1369,1135044011537268957),(1370,14430126233),(1371,1139532215182966941),(1372,1135044011537342665),(1376,1094492919434543254),(1377,9335178535360469106861),(1378,132504104698001),(1380,1085498367919333575),(1381,1085498367919333552),(1382,14430027929),(1384,1139544311555875029),(1386,1139516821147566234),(1387,75566792792319196128297106),(1389,4464621029226963197977),(1390,136352327721024),(1393,136904768495769),(1394,139102986395821),(1396,75566792796825545340256426),(1397,131953610121328),(1398,1135044011537080521),(1400,842273746773524627),(1403,139102986281117),(1406,4243165518152532975645),(1407,864788446711185552),(1409,1013431425616593053),(1415,1085495067438088337),(1417,8892393620597372199057),(1418,990898032504709268),(1420,1121529911972421813),(1423,819754099772031030),(1424,100063007858742),(1425,131953610055734),(1426,12214722614),(1427,1139540462862303419),(1428,113261912383542),(1430,12550643854),(1432,9224466514930870689962),(1433,139104395796656),(1434,106114684625049),(1435,106114214731921),(1436,106115490029721),(1437,106115020071065),(1441,106115221594269),(1442,7121294492848293650486),(1444,7158165463545855164550),(1445,7121294495598012334134),(1448,869296444452053046),(1450,1103514961828012178),(1452,1117015867252736089),(1453,12550643862),(1454,2072783),(1455,9298023808193931870364),(1456,8265109701964690702432),(1457,76473782561663618685304988),(1458,873796744135131270),(1459,118210050629785),(1460,10537255051),(1461,1013431426086355101),(1462,118207634554970),(1465,14429634707),(1466,139103321997457),(1468,1695931),(1469,4169256924873861890073),(1470,3837386685927263756335),(1471,1085473625619234989),(1472,5792962266562240233496),(1474,138551351009344),(1475,113261912449102),(1476,8929061901821495361679),(1479,118211527385241),(1481,963870386017198219),(1483,873799495061913738),(1487,436899197137412125),(1489,98967590600794),(1491,1139547611231781052),(1492,594278926303804300747912888367),(1493,8265105178570498179094),(1494,1080981022584717456),(1495,56826413423925238221193362),(1496,72846562326919316359364784),(1497,864793943195304000),(1502,1126002723596443818),(1504,121510397894802),(1506,134156727763122),(1508,6752183951195412414550),(1509,1008891537675518010),(1510,136355616522413),(1512,101167351849095),(1514,576525630872182843),(1516,75566793013019769407094922),(1518,139104396050608),(1519,14429692051),(1520,1013422628717961364),(1521,968374534997680271),(1526,619043166591594869076782170258),(1527,133053121708095),(1529,8892199938323725557814),(1530,8855364996965891448886),(1531,4169432588351288246319),(1534,7121262966551994310710),(1535,137451571470475),(1536,68009899714169130555113640),(1538,138553566331036),(1543,1121495823554912392),(1544,12282208403),(1545,84122774093878),(1546,562985691509030944),(1547,2072817),(1548,517963990832963606),(1549,10268844167),(1550,118211594018951),(1553,508942495779250208),(1554,4888650045273050160951217225138208),(1555,4722803382617142657056),(1557,1139543212044009644),(1558,102265051594898),(1559,13893034119),(1561,139104597409980),(1562,53198934853679317580349574),(1565,7084252339176946802713),(1566,1135020364117237831),(1567,873798944500670602),(1569,12282110087),(1572,12282183833),(1575,9298023757610624966720),(1579,1094478076094898346),(1582,76473782579687914745594029),(1585,124806650757288),(1586,842273747646120104),(1592,1126032963588931754),(1594,9334921798841533825192),(1595,1139544861982556347),(1598,136903225057464),(1602,13892821131),(1604,123708011520153),(1605,1121521114201645228),(1607,100065759191064),(1608,810742502202212376),(1610,98967590625448),(1612,927840490828922958),(1613,927841584031326247),(1615,1139516821147631786),(1616,139104932995265),(1618,869296444452053111),(1621,517946396499173398),(1623,8264843986837359870045),(1624,1008905284121591904),(1625,102264246067216),(1626,702645114417979425),(1627,810742502202146832),(1629,98967590600806),(1630,1139543211977187522),(1631,3800421136337515962385),(1632,1116992771199459367),(1634,38689795484596856615796783),(1636,8264974609920868843616),(1639,299617156619161784526542594073),(1643,1121520015293997209),(1644,136904298741944),(1649,1126032411886985386),(1650,106115489964177),(1651,1139541012885921888),(1654,113812004118673),(1656,10537345171),(1657,833228057832972320),(1658,15101141137),(1661,10537279627),(1662,1126006572424061085),(1665,4612230989720387510304),(1666,8892402629996791070865),(1669,4464580493531110973495),(1670,123708078530705),(1671,86321931640974),(1675,136905506693301),(1676,837770146475106442),(1679,123709286793361),(1681,7121240444704224657556),(1682,36574359943371621388525623),(1683,4464404833902042415136),(1684,851281496790737046),(1685,12349530247),(1689,1139547611231649980),(1690,4501523500931586908186),(1691,4464404830053214715921),(1692,1139531664621772981),(1694,4612194960923368480800),(1695,544971292731113504),(1697,16175079569),(1698,1121529912039489715),(1699,1085495067438227601),(1700,16913416315),(1702,136902151209141),(1703,14362787959),(1706,13825335343),(1708,4169401059855294529565),(1709,1139541561501655210),(1710,4464621008333423632416),(1712,8264848490437457002592),(1714,9335178533709792370861),(1715,131955220668463),(1716,9150404794861318774800),(1717,7600923328665922953231),(1719,864771402066083903),(1720,1089984365427613742),(1721,132504104575133),(1723,4501415414540529975325),(1725,6309281904905026920462),(1732,1139544308938367149),(1733,1139547611231264925),(1735,123153557487675),(1739,995412625906122888),(1740,138554572234864),(1741,84672664182919),(1743,810742502202245148),(1744,4722659249833994739744),(1746,1080962878159519856),(1751,10537320587),(1752,98967926169768),(1754,12214788211),(1757,1139535513248047272),(1758,1491007),(1759,9224466529224052015272),(1760,139101174407321),(1762,131953543487632),(1765,138554706968699),(1766,138548129783824),(1769,106115422855313),(1770,8855301930079440609313),(1772,16241868923),(1773,102264782938136),(1774,100065759649816),(1776,102266796204086),(1784,54408008319310178454085665),(1785,139101174341777),(1786,136902151053457),(1791,131955757604976),(1792,138552827412599),(1793,684603224963620951),(1794,927820694115704847),(1795,7600761203479598972961),(1797,1117024663345487984),(1798,8855139800492855271457),(1801,56826155056903920744022156),(1806,4612194978517702271008),(1809,16644980855),(1813,131949382230128),(1814,133054732361806),(1816,113262180917326),(1817,131953878589552),(1820,1080994214576455824),(1826,1135024762096869462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259a09ec1d5002d 0x2dd4379418d83f2 0x1af409681310bba 0x1bcc09c85dc84bf) (w 0x1a3e2618ab88cf3 0x9a413581db0c1d 0x8e402646cb8a82 0x1fec0fa823a809b)) (q (w 0x9da0facd330fb6 0x30ea13bc53907fe 0x4c42f546e7940e 0x1cca37bc5e10bea) (w 0x184a373c6e7026e 0x1b9c34e87b58252 0x2c0c21346e78dee 0x14cc2fd8262884f))) (q (q (w 0x98e34f86650a0e 0x8542a18181088d 0x1a54021814112ca 0x85609282630b02) (w 0x1f8c19b85811065 0x32c31e875915e2 0x1f8c19b883284c7 0x1a6c10a826f03ba)) (q (w 0x150c065863d0d46 0x7763ac82630042 0x70626289910381 0x9340e0842d0d4d) (w 0xcec18686a106aa 0x17ec17d833d1022 0x70617780750936 0x17ec17d87f70d3d)))) (q (q (q (w 0x11ba131c699042b 0x172a19ecb5f032e 0x160434c85090382 0x1a43f1869b006e) (w 0x142fd853f00be 0x2b741da41c18d3e 0x1a7c24c85fb05f6 0x7d646181f4888f)) (q (w 0x14ec23d8aa90149 0xa0c59840a5893a 0x28d40d48a5a8a67 0x138627184e10a66) (w 0x2ec423f816d1975 0x1acc17289030b46 0x112c29084e70a4e 0x9fc32c45339572))) (q (q (w 0x5de0bb830a8b47 0xc2e17d85d10d49 0x45234cc52f01fd 0x2c02880a703f6) (w 0x754617878e822b 0x107e1e9841e83f7 0x1b5c38085d10dd9 0x1a8e1b889948ba3)) (q (w 0x17da3fbc01f10d5 0x154607583d50aa2 0x24541da8b790875 0x75417d833704b2) (w 0x22861d480dc90d7 0x1a22452c1ad17ed 0x2de43c248df9b1e 0x25431e495f96ba))))) (q (q (q (q (w 0x77c4b08a410132 0x17cc29785fe92cb 0x26464f78dda92cf 0x128418c804b08d9) (w 0xf161e284288097 0x5a2236c2ef0ec5 0x1544e64169826e 0x1d8e29b861080ab)) (q (w 0x135a4ccc4451a15 0x10924cdc9e3121a 0x7fc3a949a1807a 0x253409a8014934f) (w 0x8024d5c0c30192 0x37724d8c50710ae 0x1434000812b156a 0x7f429249b983fe))) (q (q (w 0x272629f8ce283fb 0xe5427281fd078d 0xc54126818483fb 0x6161b4853f1392) (w 0x93617283951035 0x80428689a10001 0x45a4e4c1ff0a0e 0x32ec1208191014e)) (q (w 0x45e16488f1058e 0x15bc2b383210d3d 0x7fc51b83eb0a16 0xa6465d432189ba) (w 0x28ac190811711e2 0xf40fa8703049a 0x2724376850d0002 0x141c10084e70a16)))) (q (q (q (w 0x152a190c1ff0ea6 0x159c26e832104f6 0x1bb41f5824b0ade 0x7d43818a371392) (w 0x8042868001007a 0x142c0ff87530a0e 0x9ec29f8a568643 0x141c100850b0c2a)) (q (w 0x7fc51b83eb0496 0xa641cd811684f7 0x256c2908cbb104e 0x10ca08bc24d1a2e) (w 0x2e42eb899f1836 0x1a7c43c81391456 0x1bb4190827b022e 0xf40fa87031392))) (q (q (w 0x141c100850d0002 0x284428581ff0ea6 0x1c0c4e486ed07d6 0x28dc4d88aeb03ea) (w 0x1d4c01e850b0d8e 0x143400085070402 0x141c10089c503fe 0x9ee70186ec822f)) (q (w 0xcc2190cb5b0e85 0x1e82198c2ef0af6 0x584412814f054e 0x85c3978bd103a6) (w 0x9fc4d281250426 0x8c432841d38e86 0x9642bd80ab1426 0xe6e13f85fb0cb2)))))) (q (q (q (q (q (w 0x150c021833d0f41 0x1d04408865a867b 0xcf441280690b8a 0xbbc1c88413061a) (w 0x17c39c82090ca2 0xe6c397812503a6 0x96429784c30862 0x15143a18659134a)) (q (w 0x74e13f860307de 0x24c431e8183187d 0x9fc32689a50cba 0x74e0e9833d8e86) (w 0x197449f8541061d 0x17ec40f86030ada 0x15143a181d301ce 0x25b4328430f84fe))) (q (q (w 0x74c073830f09f6 0x2694297860307de 0x16043ac41d384fe 0x194406587a51066) (w 0x9fc4d28259066e 0xc3e19e84c30e86 0x96413f83310cb1 0x3c419e830f0722)) (q (w 0x74c190874303a6 0xc3e0ea8dbc83a7 0x21b437941d383a6 0x1972190c6710bea) (w 0x7545f7433184fe 0xfb41ae43318662 0xfbe29e87c88737 0x15da209c3310e75)))) (q (q (q (w 0x353430744e78032 0x152e64f828909f7 0x75a301c1f7021d 0x193628986f1182e) (w 0x149a32dc75b0811 0x196c0cd823f08a2 0x15742b084ef0f32 0x66a228c53b0d72)) (q (w 0x120c163823f0472 0x23c40cd445188a2 0x1c2c228829b052e 0x75c32687050b22) (w 0x1bfa0cdc5130de2 0xed432e81d78932 0x6419882010336 0x80603883cc8337))) (q (q (w 0x640cd82fb0825 0xeca0cdc65d03ae 0x7720ebc4c51666 0x4820eec1d51766) (w 0x4f42f543318f02 0x4f60e785e90556 0x16243b886c10bdd 0x73c2fb85fd09fa)) (q (w 0x104e4e1819a8767 0x17a422e83b30bfd 0xf455c43b38e82 0xece1d9842501ca) (w 0x11461d583a51789 0x17b436a87710765 0x179c0ea88c08767 0x220c2f7413d827a))))) (q (q (q (q (w 0xf2c2f581ad05ee 0x17dc1d985f90bce 0xf2c28d84e688bb 0x4f41d985f908ba) (w 0xf2a22ec5e505f6 0x117448a8ddd0a36 0x253407b85e30bee 0x16043d28bc888bb)) (q (w 0x227c2fb44c58762 0x17ac2f281ad09cf 0x179c02f83b30bf2 0x253422e8125098a) (w 0x280c47d85e288bb 0x179a22ec45d0b7e 0x26840cd44c589ce 0x17c06584c489cf))) (q (q (w 0x17940d68121023e 0x13be1d985f90bd6 0x178222ec45d01f2 0x17aa289c5bf0c62) (w 0x17a46ed8ddd10be 0xecc2fc8a6b08ba 0x132407785128c63 0x17ac17d86310eb2)) (q (w 0x17e4005845d0bd2 0x32c1df445d8766 0x22e41af84c50a27 0x1042df85ef0bca) (w 0x117402f806500de 0x17ac1d985f914d6 0x131646285e288bb 0x18c622e894d0245)))) (q (q (q (w 0x13bc31885810989 0x22ea22ec45d129a 0x229c3cc85ef12ce 0x4f42f68cf5084a) (w 0x14041d985f90b22 0x131622e81d50bce 0x17dc2f281af10cd 0x10a41aa83b30bf2)) (q (w 0x13162fe84c50b7e 0x23c4204885d18e9 0x1174204c28909f6 0x374c64844ef898a) (w 0xf424282490472 0x10a449188f1112e 0x131422e83b30bda 0xe22124c42509de))) (q (q (w 0x17fa242c32908f2 0x1e642f085f304ca 0x10942428cf51a1a 0x179c2f689a10336) (w 0x9242f4845d03aa 0x1862132c4290766 0x345c27184c58b62 0x10a444b842489df)) (q (w 0x9961d985ed04ca 0x1644124813d0b1d 0x179c13285fd0a02 0x17dc248845d03aa) (w 0x17da09ec3b30bf2 0x66a124c5e50932 0x2f7c2f142658fda 0x4421d9ccfb1406))))))) (q (q (q (q (q (q (w 0x30445c04111822a 0x10344b341159886 0x1bdc2f6852b0fa6 0x14f4080440d856a) (w 0x17c22c7c0f10526 0x323c2f383b30776 0x323c1da4115822a 0x9242cd81148be3)) (q (w 0x17d415a86f7081a 0xbc44ca4115856e 0x66a124c37105d2 0x32842fc43718f3e) (w 0x10362c985970bfa 0x17fa2c9c9810bed 0x17c2206c58d081a 0x17922cdc1d51bba))) (q (q (w 0x10342fb859b0932 0x48407c8ddb0bea 0x166e50185e300ca 0x66a2f8c53f0335) (w 0x26e41da4631908e 0x2642f285ef0936 0x376c091811f00da 0x17842cd88fb0186)) (q (w 0x10340ea8c8f0bce 0x10362fa81150bd6 0x166e33b85970ce1 0x15e60ea81810af1) (w 0xb1c16483bd11fd 0x17960a9828903aa 0x1d5c3cc80b50459 0x1af44338432845b)))) (q (q (q (w 0xd5411680090d6e 0x10a407b8017006e 0x17940d283bd04ce 0x2a445ff86cb0c1e) (w 0x1f3c3ce82c70592 0x54c144853d03aa 0x27cc3ab422d8af2 0x31dc274840505be)) (q (w 0x183c0c9882904ce 0x1e741648bff0d96 0x54c144853d0f9e 0x64e2f2822d0af2) (w 0x2e9c3cf845f09c1 0x64c144853d03aa 0xef627d8266845b 0xa240ea860f15d1))) (q (q (w 0xa242a589110a7a 0x165c370422d845a 0x32fc36244e18dca 0xabc32a86ed0baa) (w 0x15e60ea89128a97 0x23fc4e8808d1779 0xa2429e81d5058e 0x253c190408d845a)) (q (w 0x17e40568676845b 0xee41ef88d28643 0x23431d82c68773 0x1ca0c9c2890326) (w 0x47c0908b93003e 0x162435e43df83aa 0x18c4ac45e58d7e 0x99a307c3370bb2))))) (q (q (q (q (w 0x16e4367464d90e2 0x19f42c586768b73 0x190a32ac2fb03aa 0x1ada32dccb10b1a) (w 0x66a32ec6bf0b16 0x164433d46b98a82 0x1b0617d81d50cee 0x1b2e376858d0e05)) (q (w 0x754338858d0cf9 0x162433d46f185f6 0x162c2ff46f78cfa 0x1c0c2c586fc8dff) (w 0xbec0ea86f68e0b 0x1a242c686928def 0x18742c686128e17 0x1c0c2c487008e77))) (q (q (w 0x1e0616482fa8b13 0x1aa23cfc4db0335 0x1aa616982d50f52 0x1a223d2ca090335) (w 0x184a3e4c68d0b2e 0x200a40fc6170b2e 0xa1414187c5135e 0x162c37247c585f6)) (q (w 0xc8405686fe9053 0xc8632a82fb03aa 0x165e6d285971961 0x2aaa151c0e90545) (w 0xa6c2cb46ff9096 0xcd417d84d90592 0x5b410781c490bb 0xa6c14b85a4838b)))) (q (q (q (w 0x24b44ce420f85f6 0x1a342c586928b4b 0x15b42b38a388b17 0x7440ae872710bf) (w 0x242c26d819b0d66 0x4c16b82d90d02 0x136e17d81d50cd2 0x21c616b82dd1035)) (q (w 0x11c40aa828309f5 0xbec24e898f1522 0x64a0aac2d505b2 0x136c0aa865d0786) (w 0x55616982d705f6 0x574438885f0001 0x66c35987a903a2 0x14ec29f86810cba))) (q (q (w 0x19a42f681550a86 0xbec0ea82d305aa 0xf9c34283e282ab 0x205c29984251606) (w 0x7444a085650dc6 0x16142b68567015a 0x429f819b0a76 0x1812169c2fb03aa)) (q (w 0x10941f38ab115fa 0x14fc0cd82d30cde 0xb4e17d81d50002 0x1a0c34580ad0461) (w 0x159c16986630d0e 0x14fc0cd854302aa 0x1dc417d81d50002 0xb4e07284248463)))))) (q (q (q (q (q (w 0x8c611887710f06 0x23c45598aed08a5 0xf8e17d84250852 0xf8a229c8290dd5) (w 0x8c629d853f0462 0x232432a8a97118d 0x19542b6856703a2 0x21f438243e38642)) (q (w 0x19542b685670436 0x345c17d44db8642 0x200c0dc82b08a67 0x136c36d82cb0a66) (w 0xf8c0cd89c70b42 0x8c420c82fb0762 0xf447243e388a6 0x10a44e3887501ca))) (q (q (w 0x1f141584453884a 0x13ec10d864c8563 0x271c2d082b1058e 0x419083e30b16) (w 0x15b42b3865508a6 0x8c420c82fb03aa 0x138c29984c48563 0x32545ec432185f6)) (q (w 0x10c44788923001a 0x2dd411889070642 0xc8617d82b102aa 0xc8421285590ab5) (w 0x554158842905f6 0x24dc0e282c88643 0x5545ba83210536 0x8c419582fb0562)))) (q (q (q (w 0x17a420e85e0838b 0x10942a183e71562 0x42f983910656 0x160c17d81d5027a) (w 0x17ba118c1c502aa 0x17dc1aa85bf197e 0x202c2148b750f2e 0x71409e80010462)) (q (w 0x55617d81d502aa 0x68403187710b71 0x24140d281bf1156 0x130417d856d0ad2) (w 0x16442fc41c582aa 0xbec14b87808463 0x225439b8cbc8563 0xc8629d849d08f6))) (q (q (w 0x300421443e3838a 0xac40a983f5083b 0x1ada0e2c425038a 0xf8c0e286bd0b22) (w 0x38c35b41c582aa 0x38e35e85e50b22 0xac617d81bf1a09 0x71437b815d0b11)) (q (w 0x2912190c32102aa 0xc840e286c102ba 0x83c47f41c582aa 0xbec0ea8155038a) (w 0xf8e2a682fa8643 0xf8c0da829b03ad 0x71417d8321093a 0xc8436d859e8643))))) (q (q (q (q (w 0xbec0ea81c5048e 0x1d0415241c582aa 0x54407184251562 0x7140aa84c1029e) (w 0x71417d81bb0f02 0x17f2190c1550982 0x11a417d42318462 0x22a403081a087eb)) (q (w 0x1bec0d281b90276 0x86c11082cb0d76 0x15b42b48567040a 0x1b040ae816305f6) (w 0x28a4129817b02fa 0x29140ae85670aca 0x22dc15182710d82 0xbec0ea88ff0512))) (q (q (w 0x7140a883f51146 0x18c2030c32102aa 0x2ac05680011582 0xa2445b82a300c2) (w 0xbec0ea88ff04e2 0xc841fa88a30d82 0x1860aa81c502a2 0xde40eb84b71269)) (q (w 0x8c209dc49d0376 0x714190813b00c2 0x18617d815501c6 0x130417d80310849) (w 0x209dc0e300c2 0x38e420b85610f36 0x4ec10782c903aa 0x22a4031853b148a)))) (q (q (q (w 0xbec3cb810d08ee 0x106407184c116ea 0x12d4482859e821b 0x4ee17d84291912) (w 0x21120aac1bb1669 0xeb417d859f046e 0x4ec21282e90562 0x4ee17d878302aa)) (q (w 0x1e4c09d8dc107c5 0x38c3c184550e2e 0x1840868155093a 0x203406f40e385f6) (w 0xc2401980050036 0x109421483e90102 0x9043ad83f11912 0x6e17d806101c6))) (q (q (w 0x345c2788ab905d1 0x8e42cb40619942 0x1bac2c686e08103 0x1ac42c686be81c7) (w 0x195c476881a821b 0x147c1d382c50316 0x2b2c16884bb05d2 0x18432d81b508fe)) (q (w 0x3284086849d131e 0x1baa09dc01b05f6 0x231c3704163918e 0x66c38581630b1a) (w 0xba432d84e516fe 0x112c28f844d00c2 0x6c650810d0de2 0x75409d800109ba)))))))) (q (q (q (q (q (q (q (w 0x1e4c17d406185f6 0x8e432d413b893a 0x149c0b1c2fb047e 0x328400d80610276) (w 0x216c385406185f6 0x32840b18a8a82f7 0x6c32d82fb0036 0xb120bec2fb1942)) (q (w 0x147c191853f1072 0x6d409d848909ee 0xbec650849d02a6 0x11344bd418b85ce) (w 0x18423e818b02fa 0xbec650810d093a 0x58c29140618036 0x6c17d8ca100c2))) (q (q (w 0x159c3a0817a821b 0x1bc4365815d0ada 0x5ee00d82fb1942 0x5ec0bec8570335) (w 0x62e02f812282f7 0x218417d85650ae5 0x5742b685690316 0x3a400d86f103a2)) (q (w 0x1eac39d87410e16 0x1b2c42b819b01c6 0x6c226865b02c6 0x2ac08682fb1942) (w 0x18429240e382f6 0x15a42b38552821b 0x1c2c089819a82c7 0x86c0b1827d007e)))) (q (q (q (w 0x110c365815d021a 0x1bc403080e30276 0x6c17d81d51942 0xfc0a9885c807f) (w 0x8fc04040618036 0x35dc40f408185f6 0x1f24138829d03a2 0x18404089b5058a)) (q (w 0x166c19a84e10aca 0xbec0ea801b007e 0x38e01e89a280c3 0x2d7407180610335) (w 0x18600d803f066a 0x20416285550a49 0xcd417d80610906 0x165a030c01b007e))) (q (q (w 0x436549852702e2 0xfc19a84830102 0x43419a41138036 0x43600d803f0102) (w 0x209c57180a71a45 0x2c0248405117e 0x13b463888b3064a 0xa6c2d881890ac2)) (q (w 0x44c071810d02a6 0x14ec17d8b5d00c2 0x12601f801b066a 0x1382030c60f0d91) (w 0x1374271819b118e 0x754000859b0b62 0xcd402481930f92 0x29e01f801b05f6))))) (q (q (q (q (w 0x26cc40f8a7b058d 0x1f6c0cd81d10aca 0x64c3e480a70102 0xfc2cd83350092) (w 0x138417d81d50036 0x200201fc03f0036 0x6c01f87ff182e 0x48200dc56d006e)) (q (w 0x1d740cf403f8dfe 0x6c4f540498036 0x1d4444c80488103 0x229c2a182671ace) (w 0xa0c163823903da 0x75400b80371b8a 0x99c2a082648093 0x754000866f1b62))) (q (q (w 0x29e00d82c102da 0x5c01b8d670821 0x6c0ea80010a1a 0x5b412382c1077a) (w 0xdc6b380a703aa 0x7540688049002e 0x38e28685bc814f 0x1184086c9b70ce9)) (q (w 0x86c07186770cd6 0x2ff416640e383aa 0x80a089c1d50cd6 0x48c05581130a1a) (w 0xdc00080e300be 0x72c0ea821b002e 0x33a053c049014e 0x4840dc80690022)))) (q (q (q (w 0xa140ea83df023e 0x42868510819f 0x26da071c01b03aa 0x1b3a09dc6c31c0a) (w 0x373409d852f0456 0x646df89d50372 0x75400080e31b32 0x171c089810c81c7)) (q (w 0x38c33b866b17fa 0x33c12e80370002 0x34402482c7050a 0x5e0ea8017014e) (w 0x1ba2024c01b0769 0x66a053c70f0a5e 0x229c4d040cf9352 0x4ee00d842c81c7))) (q (q (w 0x1e220b1c01b106d 0x17aa0b8c0ad022a 0x4d42f1417b822a 0x71620b89d48317) (w 0x3312101c01b0775 0x63c55242058036 0x6c439420f8322 0x2e8c0d98e048463)) (q (w 0x2ba401e8ae48473 0x64c0ea8db118ea 0x18c64d423f8a7a 0x6d428842478fbe) (w 0x1b22129c01b0566 0x94c0894225844a 0x1e9c163425382a6 0x63c02f82470246)))))) (q (q (q (q (q (w 0x44c03185b50566 0x44e0ea81b302a6 0x1b3a123c01b13b9 0x8fc11c825d8a5e) (w 0x44c0c7814f02a6 0x1a0c5ea86c28473 0x8e4129423f8036 0x44c0da8d67047e)) (q (w 0x44e0ea8113170e 0x19ac33b8a7d0ce1 0x13c43938d1e8473 0x6c240423f8762) (w 0x99600d82f484a7 0x7a213ec01b068d 0x76c0cd41e98986 0xa16275819a83b7))) (q (q (w 0x66a151c4d50335 0x130c27b42b189ae 0xb063ab819a8567 0xafa162c4cd0335) (w 0x6c15c42bf8036 0x79e26181e68573 0xbe2166c4c3073d 0x6c46942f58036)) (q (w 0xbee29c819a85f3 0x66a190c4e30335 0x6c28e432389d2 0xcd600d8518864b) (w 0xe821a3c3950335 0x6c2a443958986 0x3d600d80f4873f 0x66a0efc1df0335)))) (q (q (q (w 0x78c0cd43a189ca 0x7860f0819a83c7 0x1dfa15dc01b0575 0x130c3f843b58036) (w 0xef626184308777 0x66a1f1c9610335 0x260c0cd43f593be 0x10b64c2819a8823)) (q (w 0x66a218c91b0335 0x2b440cd444d942e 0x115600d89ac88a7 0x11e2230c4c315d9) (w 0x130c4bb44778986 0x56600d815888f3 0x309a23fc9c50335 0x130c4dd44818036))) (q (q (w 0x12d62618aae8913 0x2882027c04f0335 0x130c5c444bb8036 0x131626187d48983) (w 0x21fa1f2c01b07c9 0x130c5f644cd8036 0x135e3fa819a89ab 0x317226dc4f90335)) (q (w 0x272c0cd44e18986 0x139662b819a89c7 0x66a274cba70335 0x130c63844eb9632) (w 0x13c6699819a89db 0x66a27bc7db0335 0x6c22744f99482 0x13ee00d8bd4889f))))) (q (q (q (q (w 0x275a288c4c31ae1 0x6c6d045198986 0x147e261882e8a3b 0x133a1e7c01b079d) (w 0x130c71144cf8036 0x13d626184f48a47 0x2f62299c4c31c59 0x12ac0cd45398986)) (q (w 0x14fe2618dca8957 0x155a2a0c4c31a91 0x130c25845498036 0x153641f819a8963) (w 0x66a03fc01b00fd 0x6c12841cd839a 0x154e261876684a3 0x20ca2aac8b10335))) (q (q (w 0x130c07945578986 0x156600d892481e7 0x66a01ec03d0335 0x362c0cd455b94ae) (w 0x159e6c4819a8acb 0x66a2b4c64b0335 0x28ac0cd456d90a6 0x160e00d89168ae7)) (q (w 0x66a2c4cd450335 0x6c3f641a98352 0x1636498819a8b17 0x66a2c8cdbf0335) (w 0x345c0cd44d389a6 0x166e00d871a8b2f 0x2d522cfc4c31bb1 0x6c43245a18986)))) (q (q (q (w 0x16e626187d68b63 0x88a2dec01b1255 0x8ba111c4c30036 0x8640cd422f8036) (w 0x6626180188433 0x66a2dfc6470335 0x18f40cd45e19136 0x17962618ad68bc7)) (q (w 0xab2307c64f0335 0x176c0cd42ad8036 0x146e28d819a8bb7 0x66a318c8c30335) (w 0x8ec0cd463d8c7e 0x186630c819a8477 0x66a25bc4b70335 0x130c4a8463f915e))) (q (q (w 0x192e3fd819a8c8f 0xa2e00d84c30515 0x66a326c6d30335 0x130c4a9464f92f2) (w 0x9de13b819a8cab 0x66a2a8c01b0aa1 0x6c2e8465b9336 0x15de00d85768ba3)) (q (w 0x66a0ecc01b03b1 0x6c02a41c18382 0x197600d875480ab 0x66a0fac1f50335) (w 0x221c0cd41fd83fa 0x6160c2819a8d0f 0x66a126c24d0335 0x130c43546bb92ca))))))) (q (q (q (q (q (q (w 0x6c261819e8d83 0x1146228819a833f 0x66a242c4c30909 0x6c1dc44c389de) (w 0x38e071819a8037 0x172a0cdc3db0335 0x87c4b143b99ad2 0x12740eb43db9bc2)) (q (w 0x13be39e868c83af 0x122365c13713d9 0x3b41a646d38a06 0x1b6e091811f00da) (w 0x12217cc3b705f1 0xaac2fd46eb891e 0x1bc64a286f28557 0x12237bc2ab0091))) (q (q (w 0x141c02446fb8e26 0x1c166da80488dff 0x194a385c8230091 0x74e330803703a6) (w 0x3582330c1370229 0x2c9402447179406 0x306c60986d08e37 0x11cc1cf46d199f6)) (q (w 0x1cde5ba85c6873f 0xb2239dc5ab0091 0x4dc3328df5168a 0x5cc03d87728eab) (w 0xba41d68d9701be 0x19a43abc0b9171e 0x4ac338475b8652 0x19a455b87990c0a)))) (q (q (q (w 0x2f7c67d87b28ebb 0xce433a47679406 0x19dc3d5867b0673 0xb245628de117fa) (w 0x171c302829d0f9e 0x4dc09a812b0cca 0x33d42e3477f8b56 0x19c41fe8605024e)) (q (w 0x1d762f3875d0efe 0xb2c163829717f9 0x4323bfcdf316a2 0xa6c16486450226) (w 0xc46e08677163e 0x1e643cb87c30f06 0x1dfc2e3812f0ce2 0x43ae85450cd2))) (q (q (w 0x4b439b86708063 0x19c239bc6690262 0x171c3ad812f0852 0x1cdc33280310efe) (w 0x219c33a40318eba 0x69433b83650eb7 0xb2433d88090c8a 0x26cc14e824116a2)) (q (w 0x19c43ae81390cca 0x1e06018860507fa 0x267c4ae809d0f65 0x1e4e67d8c128f07) (w 0x1e0e3348ab70f06 0x366c05a810512b9 0x171c3348ab70f06 0x1d7401886050f02))))) (q (q (q (q (w 0x1d7660d84488063 0x181439b877f0cc9 0x2dd433846d18da2 0x179c33486050256) (w 0x34e45fe47378da2 0x1dfe14e89b30592 0x199409b8d0d0ce1 0x179c01886690efe)) (q (w 0x19c2368c7370da2 0x2bdc5a84737884a 0x109433881350bce 0x1b442e380311366) (w 0x4e431786708eff 0x1b442e3877f0cca 0x1e0609787368eff 0x1b442e3877f0c0a))) (q (q (w 0x4ec33e40318062 0x2c8a368c5ab0062 0x359c322477f91ea 0x65c03683630f07) (w 0x2ff402c8ce5010e 0x1dfc120823716a2 0x2ad43a8405985c6 0x4ac2f381b307e2)) (q (w 0xb8e302812f0b8e 0xb8c5a888630595 0x47c0918099011e 0x179c60d8c130f66) (w 0x19c409785c70256 0x14142cb42e38c0a 0x21c000875117fa 0xb8c03280530ee6)))) (q (q (q (w 0x171c33780590da2 0x19c409585e7025e 0x353a029c6051246 0x1d4a02cc07d0ee6) (w 0x4bc2e3805907e2 0x124302812b0bce 0x223c33586770926 0x19bc297805306d6)) (q (w 0x248c338812f0b8e 0x19f42d5866905ce 0x2ca2029c6050062 0x1241ec867706ee) (w 0x19f4337852f0b56 0x265c11c40598062 0x65c01780d9140a 0x2cd41648b5112de))) (q (q (w 0x14bc2d583f10596 0x164018867d0cde 0x2d443bf804880b3 0x14bc2d580590366) (w 0x166018867d0cde 0x6e43a980791a9d 0x19407d40d9837e 0x2d2c3b985730ef2)) (q (w 0xb2407987510e9e 0x16406c83f1166a 0x4ec3374059884a 0x8e633e80d98b56) (w 0x1642f3812b0e6d 0x1e042e340598c0a 0x101a02cc60500b2 0x1d42171c0590062)))))) (q (q (q (q (q (w 0x2ad424980490f6e 0xe141d283ab0cee 0x33d42d5842905d2 0x19f4334866f0a5e) (w 0x229c491866b0062 0x2992173c2e300b2 0x10a41c0837b070a 0xd8e17180590cd2)) (q (w 0x2061e8803d0101 0x10a41c286770926 0x19f42d5866f0a5e 0xb8c02c83e70062) (w 0xd8c33d82c904e2 0xd8e17188a70cd6 0xe8c21483550869 0x19f433386230816))) (q (q (w 0x14c17180590062 0x7ac0df8677034a 0x19ec1b1864517fa 0x13403e803e80a7) (w 0x2ff40298429047e 0xfe17182e706c6 0xc24019807b0e7d 0x3224120842907d2)) (q (w 0x19dc3ad864480a7 0xe2203ec1a517e6 0x2d4403e8bcd0fca 0x322401983e9046e) (w 0x1dcc33d83550652 0x304c1c980b500a6 0x171c09385e70246 0x16401882e3007e)))) (q (q (q (w 0xce17184290c0a 0x19aa03ec42905c5 0x304c037864502c6 0x16ac2978c051b2e) (w 0x322403d80310cfa 0x14c3a8807d0066 0xfc2e381270bce 0x19bc302805905c6)) (q (w 0x2e4467877883d7 0xfa411b81eb0762 0xcc03e8c8900f6 0xfc2e381270bce) (w 0xce171860500b2 0x19ea01fc3ad01bd 0x6b4314867510ce 0xd541c286770c8a))) (q (q (w 0x109467a83ab0852 0x4b42e381310ce2 0x301430280330cca 0xcc33281310ce2) (w 0x36a019c0310c0a 0x1d7409040599826 0x1a43d9407b8066 0x1ec04e807d80ca)) (q (w 0x8fe3c9803283d7 0xcc11f81eb01b9 0x1f422485a681bb 0x1ec06e802b0066) (w 0x29240b7805880f7 0xcc1638b45166a 0x16458a8b5080b3 0x4e439b40598066))))) (q (q (q (q (w 0x171c02c807d8cca 0x18c086405980f6 0x19ac06ec0010c8a 0x10a41b683090efa) (w 0x19c41278b030cee 0xcc33486650272 0x16602c807b0b8e 0x297422487bf0f65)) (q (w 0x8fe0198cf103d7 0x6ec086c10d0ced 0x43c5a28b350377 0x2da43bc805f0072) (w 0x16411f866b01de 0x16603d85c70066 0x16460989f10f65 0x1d6a02cc03319e2))) (q (q (w 0x19ec2128677055e 0xb2412081a517e6 0x1914051807b058e 0x47c02c81050206) (w 0x41403e80331826 0x1ec2e38c13023e 0x43203ec03300b2 0x19a409c8671049e)) (q (w 0x191403d85c700c6 0x28e01980ef0ef2 0xb1c16581bb1689 0x1de406b80a30cca) (w 0x3bc3228063023e 0x1ec2e3803300fa 0x2740f5866b00b2 0x2a6202cc03300b2)))) (q (q (q (w 0x1f6214807b88c2 0x43228113136d 0x171c5b5803d087e 0x3434212848d0872) (w 0x1f433a8429060e 0x23cc58f80590cd2 0x19da03ec0310066 0x19a4212807d1562)) (q (w 0xf41ef407d8066 0x23fc138810907a2 0x2c0c099836d0cca 0x10a433d85c707ce) (w 0x19a403e8d0d084a 0x179c01980310cfa 0x9c4040407d80b2 0x124c09986650592))) (q (q (w 0x19bc33585c70a5e 0xf9c581836d0702 0x16ac33484250852 0x179c01980310cfa) (w 0x20603e867b00b2 0x2760198669049d 0x199416484d91689 0x19a468685c70266)) (q (w 0x20402c85e70066 0x1f603e809d0cee 0x11d433d85ab0671 0x2ff43aa88ff050e) (w 0x4dc33281350b8e 0x1642f3807d0ce2 0x1cea040c0310066 0xa1c23a87670ea2))))))))) (q (q (q (q (q (q (q (q (w 0x2ff43aa88ff0062 0x199401981350b8e 0x179c03e8671026e 0x351c3358b2100b2) (w 0xb2c0ba80810cee 0x2ff43aa88ff168a 0x199401981350b8e 0x179c03e8671026e)) (q (w 0x2414332407d80b2 0x1f402c85e7026e 0x19f42d586988103 0x19ec3b380010062) (w 0x1254019807d0f56 0x171c0df86770c8a 0x179c09b8665026a 0x19bc338808100b2))) (q (q (w 0x1d9c3a8871a8103 0xcc03e87ab0b56 0x16c1fb841c813b 0x2d0c0fb8be1013a) (w 0x5440198669052a 0x14bc040807d02a6 0x16e018867d0cde 0x19940998d0d0b8d)) (q (w 0xcc334805b013b 0x16e04080590bce 0x179c01986690139 0x16c482808100b2) (w 0x19a4686403380fa 0x16e19b825280b3 0xf203ecb6b0849 0x124c024875101e6)))) (q (q (q (w 0x19bc33b866b0a5e 0x2c0c1fb890306da 0x18bc21284290cfa 0x19da040c5ab0cd2) (w 0x2ac421f803d01ba 0x171c21283f716d6 0x1ea02cc66900b2 0x20421480590c5e)) (q (w 0x125c02440598cd2 0x2064d8804880f7 0x7fc0d288831349 0x28e1c18b12813b) (w 0x186a06bc53d1ac9 0x205206ec6a504be 0x14ec27080f3831e 0x2d643734105893a))) (q (q (w 0x43e33c86a48213 0x7fc4d2849b0ded 0x4e46594113836a 0x1a7a0a8c4a511be) (w 0x5d609c80490932 0x2b241a888050dd9 0x6ee35882e91102 0x5d402484990bad)) (q (w 0x26c408987490376 0x121c17d855d0646 0x269415581a5020a 0x1bac0da815103fe) (w 0x36c4155879502a2 0x26c40a78153036a 0xbec24385610802 0x20241a681d7020a))))) (q (q (q (q (w 0x5d60db81d68227 0x4b44c441138226 0xe1418083f90012 0x10a40dac37f1206) (w 0xc8c40481130377 0xbec24385610aba 0x6ec16d4113820a 0x28120ddc487089a)) (q (w 0x53c0ca896f005e 0xfc084402f831e 0xe9432d82b10126 0xbc4478323085a) (w 0x9142b681bb069a 0x44c14882a10536 0x54c0ff810505f6 0x1a7201fc487029e))) (q (q (w 0x1b9c2dd83dd0252 0xea455a410582f6 0x1152084c0b901be 0x4c34081139486) (w 0x4244478009001e 0x269406e849b020a 0xd344a1802f034e 0x63c1508291090e)) (q (w 0x53c0a9829b048a 0x4160968014805f 0x4c34a860b070a 0x1b542148009001e) (w 0x7fc150829b005e 0x127c01e402f9362 0x42617d87a50ac2 0x4240ddc53b09c1)))) (q (q (q (w 0xbe01f802f090e 0x1a2201fc4990091 0x42633f86070262 0x69c0f5c1631349) (w 0x121c0ff834d1286 0xa8465082ab1362 0xbc148843b031e 0x109417081b483ef)) (q (w 0x6d665086d50852 0x1a5430581290bd9 0xbc0da81f6847f 0x7dc0ba834c83ef) (w 0x1220bac02f1942 0x121c274801902b6 0x28e22580a2848b 0x121c0518ab71125))) (q (q (w 0xe4455a80008147 0x148426e84c7071a 0x74457b8ab70896 0x4e409b817b0b92) (w 0x121c274801903fe 0x914051874b0b1e 0x5d44d882ab03ee 0x1a7a129c02f1942)) (q (w 0x172c39a81d7013a 0x5d412280a304a6 0x7dc65089b10556 0x2743764253805e) (w 0x94c2ea873503ae 0x26c40ba82450146 0xbc0fb8ca10556 0x292017c02f036a)))))) (q (q (q (q (q (w 0xa8424384e9077a 0x27639a833715ee 0x28e04e82a10375 0x5d61558d3f0e15) (w 0x1bdc24c810b0d3d 0x42e15581751102 0x42c69382670949 0x12e2085c49d0556)) (q (w 0x15643668881087a 0x1bcc2ee8cc10932 0x10ac162810b0e02 0x6dc6d889a5111a) (w 0x12740eb8975034a 0x26c40a7815303fe 0xf9c13b809d005e 0xbec2ae856107fa))) (q (q (w 0x202424382a10146 0x26c440486f6813b 0x201c34540a38032 0x12644d2410b891e) (w 0x7fc051810b02eb 0x1a7a051c3bd1012 0x5d434286150f16 0x28c404809d03fe)) (q (w 0xaac00c80808147 0xcd2040c8090146 0x1ec39a40a3843e 0x1bac40a407b8876) (w 0x42e40482ab1362 0x28a0bac73301e9 0x258c2528bdd0886 0x11520dac8091362)))) (q (q (q (w 0x121c27488e1091e 0x18f444581e4836f 0x1cd4202833708a2 0x14840db84af0652) (w 0x6d408586310642 0x2744d8815303fe 0x42e12580810a76 0xeac0dac2ff0809)) (q (w 0x63c2b081b78aba 0x14ec04e84870216 0x63c50580a28217 0x121c06b85610d22) (w 0xd62051c53b1362 0xbfc202832301e6 0x20429d809d0146 0x2c9a051c49d0216))) (q (q (w 0x28c33f8291036e 0x14ec404809d090e 0x1ec34540a38216 0x28c27480d78522) (w 0xaac4d884870216 0xaea051c0811012 0xa4433f80d70dba 0x63c24e881481af)) (q (w 0x14ec05184dd1586 0x18542ad86e281e7 0xa4406b80f300f6 0x13742168ac307ce) (w 0x26c424381ff0146 0x2024155809d005e 0x2a82017c0810a76 0x121c0178081089a))))) (q (q (q (q (w 0x25d2017c48712ea 0x15741d58aa1090e 0x121c01782710ac2 0x15741d581b50a76) (w 0x14ec01782710ac2 0xf2017c487013a 0x323c145407b96ba 0x323c2fc83d903aa)) (q (w 0x7e41ac408183aa 0x2044048c91013b 0xa744d982c902da 0x27447f408182f6) (w 0x75414e8ca11366 0x1b941c38c18813b 0xc4056857f07b2 0x122051c06b03aa))) (q (q (w 0x6404e80a3061e 0xff403580810a0a 0x87406a8c18813b 0x4dc5d540a39956) (w 0x5c405140ad84b6 0x24ca051c06b03fe 0x35624786b10d46 0xc0c290854f0b0d)) (q (w 0xadc024848f01aa 0x2d64358869d05d2 0x73c282801907aa 0xffc200806b0102) (w 0x20405683fd013a 0x3561fe809d00d6 0x1a5c53e84791ba9 0x267c3c740d78032)))) (q (q (q (w 0xba406b8c2f0db6 0x141409b86cb0d2a 0x1b144fa86ec81af 0x1b8434e82b7132e) (w 0x35405580d301ae 0xb0c0e780a30066 0xffc200806b0102 0x7aa051c3fd013a)) (q (w 0x1a403288f71b7a 0x2d92069c2b701e2 0x2b206ac6b10f42 0x13542d0852516b2) (w 0x2ac04980d5018e 0x1ac436280d30236 0x6415b86610ede 0xa4c078819d0a0a))) (q (q (w 0x204051853d013a 0x163a040c06b07fa 0x27405180810d2a 0x24e25082488103) (w 0x2f7c67d8a030f1d 0x5ec34e86cb013b 0x16ca051c08107fa 0x280c56280370aee)) (q (w 0x141c14e801919f6 0x2b64d9820917be 0x48c069c9ab0c69 0x307406940d5879a) (w 0xb341fe80d5078e 0xc405683ff17be 0xcc2056c08103aa 0x3bc5b480390c06))))))) (q (q (q (q (q (q (w 0x2045ef89b3015a 0x7fc0f540ad853a 0x3560618b6081a7 0x73c00c850701a5) (w 0x34c3b4803281a7 0x163c04982c30d8a 0x28c15b81370d62 0x100404080ad02f6)) (q (w 0x1ed2040c3fd07fe 0x30ec34e4093826e 0x172a049c17b0126 0x17ac180812719ea) (w 0x28e04080930c12 0x24c0518b750391 0x122040c081047e 0x75400c85071b7a))) (q (q (w 0x2040ea8031137a 0x184409385f28103 0x5cc16540a38ba6 0x2dcc31a40838106) (w 0x339c02440ad81aa 0xc4283853b09da 0x367a018c1cf03aa 0x1f1a069ccb7025e)) (q (w 0x4c430a40d78a8a 0x186a079c6ed0d3e 0x702085c5dd025a 0x126c3a3411b8032) (w 0x16041dd41718c92 0x63e00f80210862 0x10c40c7801902e1 0x863f18021003e)))) (q (q (q (w 0x199408d86ff0381 0x1f8c324849b0bf6 0xeec0cf40218042 0x126c2fd81dd0b1a) (w 0x227c34f411b9766 0x10c388811b0cca 0x1924010878f00ca 0x8602f84a30fc6)) (q (w 0x1e3a08dc35505e9 0x4e43c741718666 0x185a0c7c0150c6a 0x36a0cec68d173e) (w 0x7cc2ea402d805a 0x206446a86a681b7 0xcdc1ca8218836b 0x16e4af805a836f))) (q (q (w 0x6ee24c83190865 0xd5a0e7c5090aed 0x206433f41dd96b2 0x1e1402441b5836a) (w 0x7ce08b87d083d7 0xb5c21289010851 0x2540db80ea83ef 0x67437241f98196)) (q (w 0x96415e859910a2 0xf24353419d866e 0x6d40ce86090d3a 0xdc1c6858705f6) (w 0x6dc1aa833704b2 0x33ec04980950196 0xe5405b81d503ee 0x25441e80950196))))) (q (q (q (q (w 0x67625080cb03ee 0x18d41ea813705e9 0x7dc04a8a0103f6 0xd540ce81f9018e) (w 0xe7417289fe833b 0x6743d7421d812a 0x9640e78432833b 0x6742d9895f066e)) (q (w 0x25419b8259006e 0x8420cec1f9018e 0xbac1b741cf8436 0x7e41ea838d0156) (w 0x166c00a42119402 0x67424f8211132a 0x73c19b8259006e 0x28040fd82d716ca))) (q (q (w 0x46c04a80c70a8e 0x28040fd83d5026e 0x154208dc1f9012a 0xbd41ea85f70a12) (w 0x257c19b825906aa 0x6dc24f89490272 0x16dc06d82f4836f 0x29ca06dc35506ee)) (q (w 0x25406d839d05ca 0x32c05b81d503ee 0x46c0ce849f03f2 0x9640db803681b7) (w 0x6740fc80b7066e 0x36c04a80cb0236 0x1e94627865c8237 0x127c0ea83950d36)))) (q (q (q (w 0x1d408d85b70bd6 0x7540fb809501b6 0x6740fc80cb016e 0x67424f886881b7) (w 0x31c06d83370f46 0x46e04a80cb03ee 0x25406d83190c69 0x36e08d81f7018e)) (q (w 0xe34055862903b9 0x36c6a7800103ee 0x17c417283a70656 0x46e04a8395073a) (w 0x1ecc0cec50b0865 0x25a45ae878c836f 0x6dc21980370932 0x32418c80d516da))) (q (q (w 0x25419b82590236 0x164208dc0db03ee 0x52c0a4814d0be2 0x25416b8319072a) (w 0x46e08d80b9016a 0x9c1ce82e5101d 0x11c20e7c0950782 0x18cc09d878d05f6)) (q (w 0x142c16b8141028a 0x10cc24c80db0f66 0x96408d8037012a 0x6620eec4a1066e) (w 0x7e608d81cf00de 0x7e40ee80710331 0x10ca0ccc1cf0236 0xd4c03781b7007e)))))) (q (q (q (q (q (w 0x641ca80c90942 0x46c0e780370332 0x36c04a833704b2 0x25600c8704807f) (w 0x16ba06dc2cd0079 0x46e0a98229004a 0x75a0ccc5f10561 0xafc05081a504e2)) (q (w 0x14dc02440a1843e 0x73e13983b4836f 0x1a6a0eec4630fb9 0xdec21141f989f6) (w 0x310c67d878e8423 0x1c3400342459822 0x324061878c8493 0x14ac0ee864c84a7))) (q (q (w 0x5020eec0191b32 0x1adc0c181dd0192 0x15c42ba81a284b7 0xdc0bc84cb0246) (w 0x48a0d1c25b0aea 0x50412d81a30bb6 0x1adc00c818303ba 0x77661e87868347)) (q (w 0x187409584250de9 0x94c0328dcc84b7 0x1a9c08f81210266 0x14ac35f8cfd01e2) (w 0xf412d825f8f0a 0x77436f42738032 0x776387856f04e6 0x49c20388a71b99)))) (q (q (q (w 0x9cc12f861d04b6 0x190c00b84d884b7 0x374c0ee804d0656 0x18740938dcd114e) (w 0x96c29586bf19fa 0x34346e640178f0a 0x1a9c09481330c3a 0x1a9a00bc6bf002e)) (q (w 0x4ac09b861d19fa 0x14ac35f80170dea 0x1d4c1be40178f0a 0x20c20eec719056a) (w 0xc3c3a1425f83aa 0xa4e055830484e7 0x1712052c0a51129 0x15fc02f8065124e))) (q (q (w 0x494187827f04b2 0xbbc0c1888d04be 0x9fc32c896d0ca2 0x9cc07c83bd04b2) (w 0xc3c13f81d3061e 0x60c10687e08307 0x1ad4276418384e6 0xa440c084830a72)) (q (w 0x35bc01281d30a7a 0xc3c13f82730306 0x23444604025877a 0x85c32f80ab016e) (w 0x9cc2bd80250b5e 0x19644b6865105de 0x9612c830f04fe 0x138c41280f90679))))) (q (q (q (q (w 0x94139830f04fe 0x94060872e804b 0xf5c541402584e6 0x322c1f9865f04be) (w 0x1aec0b3856718c6 0x230410485fb0862 0x74c29e8025051e 0x59e139830f04fe)) (q (w 0x197c08dc11b0491 0x9fc18e83d70176 0xa3c460820904e6 0x59c4fa830f004a) (w 0x29e46b781d30ca6 0x3dc07c827f04b2 0x168a0b3c30f04e6 0x9fc3288167061e))) (q (q (w 0x59e012830f0412 0xc3c012820907c1 0xcdc28885e28307 0x60c0b3827304b2) (w 0xa4c0e9c30f04fe 0x15ec1eb865905de 0xa3c460818304b2 0x826187827f004a)) (q (w 0x197c11982290019 0xc3c13f817f0412 0x4920bfc02504e6 0xc3c13f817f14f2) (w 0xcdc288417f82ce 0xc3c13f818304b2 0xf5c119865e8413 0x9cc0c081d3085e)))) (q (q (q (w 0x9414788c10306 0x9fc0bf804314f2 0x9413987cb061e 0xf5c104417f82ce) (w 0x163421782330cbe 0xc3c13f828f1182 0x5fc2a188590306 0x606012827302ce)) (q (w 0x13b4092830d0b29 0x9ac1058181032e 0x942bf854304de 0x59c139817f0b1a) (w 0xc3c13f865905de 0xc3c3f782590306 0x1220b3c5b1004b 0x9409d417f804a))) (q (q (w 0x60613d86d68277 0x252052c0a5064d 0x31941674095804a 0x68c2b38183800e) (w 0x10c447c815f1b32 0x38cc065852b03be 0x12846ad41d38032 0x1f842b985b28413)) (q (w 0x3241e5420d8032 0x9c38f4217841a 0x3662013c20d042e 0x1be42fc420d8916) (w 0x85e0e986770172 0xf1c2c486370e0d 0x185c13886a1042e 0x2a143ca87a115aa)))))))) (q (q (q (q (q (q (q (w 0x1adc0a180370996 0x68c0e986771b32 0x6401381e30396 0x74c50a41a3804a) (w 0x24bc35041d38e0e 0x23744df84f103a6 0xf46cc852b0d6e 0x83401381db0396)) (q (w 0x9e0d180030032 0x88a0d1c49902fd 0x9437d41d3804a 0x836283857283c7) (w 0x1a8471982510d19 0x2a1407681d509de 0x115210bc0e7000a 0x4b42ec806d0e26))) (q (q (w 0x1a3455a8e0b042e 0x75435086171c66 0x3b404b87bd0246 0x142d38099150a) (w 0x38cc22a40ed815e 0x1c6428682178d1a 0xdc38c83e48447 0x1a34124c6e5004a)) (q (w 0x8342d38005150a 0x88c07686770db2 0x19dc2d38005150a 0x6dc37240ed81da) (w 0x45c12441b7804a 0x88c60886768447 0x13bc09482508447 0x17e40ea80c10d42)))) (q (q (q (w 0x3a429b824b01da 0x88e37282230c2e 0x88c33b8117036d 0x9466741b78e32) (w 0x178450f87068447 0x9a413880ed0bf2 0x1a3407b853d04de 0x1c640cf8025036e)) (q (w 0x36640244249804a 0x9438c82490093 0x1a841f780488493 0x1a3407b87190492) (w 0xb02124c025036e 0x4c0028249033e 0x6dc34687190016 0x2340244249804a))) (q (q (w 0x92409488fb0d42 0x1a3438c80ed0bf2 0x9260128617036e 0x1414208860f0ced) (w 0x6dc34686d90a1a 0x9660db868d11f6 0x964124858f0091 0x4c38c81b70d1a)) (q (w 0x36640bf4049804a 0x80e0128202836f 0x762124c0250515 0x9c04641d9804a) (w 0x38ca046cd991c66 0x940d04027804e 0x96601282be8343 0xae212fc0250579))))) (q (q (q (q (w 0x9415d4269804a 0x81e012820684e7 0x25a213dc025075d 0x94420427f804a) (w 0xa3e0128a7c8517 0xda149c0251849 0x944364037804a 0xaae01289288543)) (q (w 0x152215ac025099d 0x942c542b7804a 0x3fe01280fe8573 0x15da13ec02504f9) (w 0x940cf42bb804a 0x58e0128162833f 0x19b2116c0250459 0x9410242bd804a))) (q (q (w 0x9960128264840b 0x1bfa15fc0250da5 0x9405042c3804a 0x9601281ea8143) (w 0x5fa0f5caeb03c5 0x9c0ec42c5891e 0x32408f42cf95d6 0x146c17b81ea85b7)) (q (w 0x15a40f542e1804e 0x2bac0ec41eb804e 0xb840f583370432 0x9e1e58049004e) (w 0x9e01380cb059d 0x19820f5c1ff03e5 0xbec31f41f38832 0xb3e35c86ba8433)))) (q (q (q (w 0x2f02170c53b0ed9 0x13fc3c340db81b6 0x9160ea824485c7 0x83a173c1d51215) (w 0xdcc44b415382a6 0x60e29e8182841f 0x4fa111c4fd0445 0x124403b413f83aa)) (q (w 0x29629d80a480ef 0xcc217bc1d51085 0x37fc0bf42ff8016 0xc1611485268603) (w 0x5fa183c1d301d5 0x148c0bf43098a3e 0x22844c680de861b 0x36d40bf430f8752))) (q (q (w 0xc7621d817e8633 0xc8e235858508dd 0x612193c5f10f3d 0x12e1b4847d0096) (w 0x61626684370341 0xda0d0c21b04e5 0x5fa139c6df081e 0x167c0bf43318e9a)) (q (w 0x2ae05582068667 0x16b414381c304d5 0x4d42fb41c381e2 0x120c11d42078bae) (w 0x5b414e87ab09d2 0x62c00a416d9366 0x5fc24b85f68317 0x259c01985fd0a02)))))) (q (q (q (q (q (w 0xddc08380868477 0x6fc562806d0ede 0x126424d87190d8e 0x65402e426b806e) (w 0x2b140338721010e 0x38340368377037e 0x126c068826b1c0e 0x4dc34f8037092a)) (q (w 0x126410380370932 0x17dc033c0d1006e 0x33c421941958932 0x1264642819504d7) (w 0x29742fb4195806e 0x19c01b8499032a 0x18b424985b2832b 0x2cec0aa8c98866b))) (q (q (w 0xdc24d8d671ae6 0x65603381950b26 0xa5614c8295196d 0x126430a812f0bad) (w 0x1b6a0cac195006e 0x321452e8015015e 0xdc24d85cf069a 0x10640ca806702f6)) (q (w 0x297436d878e8673 0x208a19ec82312aa 0x2d4057878f190a 0xd3419c8139067a) (w 0x19c20c819502f6 0xcf663184668673 0x18b2055c0ab0fd5 0xae43bd416382c6)))) (q (q (q (w 0x14bc28582c48573 0x2df43bd42c58c66 0x16cc593844500f6 0x11fc60b845b0c5a) (w 0x1afc26986bd006e 0x1e7c3d98255058a 0x50416b81450b7e 0x67a12ac5850866)) (q (w 0x10cc12a8503091e 0x10cc284897084ab 0x564313856d0226 0x161424782550c4e) (w 0x1a5212ac4330282 0x12640cf42c58c3e 0x10cc1a9c503006e 0x16cc3af82c486af))) (q (q (w 0xb1616a814505c2 0x694162813b0f19 0x12640bc86330b52 0x16fc3d9815d0a16) (w 0xb5412a85f1115a 0x10cc1ab81450282 0x44c3134179806e 0x9564b886688227)) (q (w 0xb74284881b0ef5 0x5fa162c43305ae 0xb140bf43579a9e 0x1424285825486c7) (w 0xdae009817884ab 0x5fa1b6cd590c09 0x75401989a700ce 0x14bc0e1861086df))))) (q (q (q (q (w 0xdbc295825b0f0a 0xa24303425b8256 0x184410c853712fa 0x19c30d827d007a) (w 0x96c0ea80330256 0x63406d82b084fb 0x11a41738277050a 0x2f7c4d987cf053a)) (q (w 0x67c12d82fb04fa 0x75401989a700ce 0x297c27d860681b7 0x1b450181210c22) (w 0x269c0958067196a 0x96e06d81d50066 0x2f7c6768a030225 0x26ac4424277990a))) (q (q (w 0x321413b827d802a 0x269c09a806717be 0x36c12d81d50066 0x45e08b817e81b7) (w 0x92c21d82c308fd 0x2f7c642827c84b7 0x1e443034277996a 0x280c12d812114be)) (q (w 0x754019827700da 0x36c095813500ce 0x374c0268df084b7 0x1aaa13bcdf50c0e) (w 0x293464a8a4f01e2 0x75413b87ab17be 0x4ae06d8df50256 0x5fa13bc507033d)))) (q (q (q (w 0xac621d827d83d6 0x19c0ea80330496 0x26aa095c0db0256 0x16d21b7c12316d2) (w 0x263c65b437f83aa 0x4641e343839ae6 0x6440a98e13068e 0x1eac14a8cb70592)) (q (w 0x3734147415397be 0xf40a984d902da 0x1eac1c185d90b9e 0xdbc1bf8067033e) (w 0x36c0958cb504b6 0x103465a40db826a 0x9dc019412b8832 0x4ac1d9819503aa))) (q (q (w 0x10417f413581b6 0x1604648818b0532 0xecc1b78bdf11e2 0x54e06d812b0f56) (w 0x5b664280710315 0x26cc17d818d08d1 0x6364b3817e8317 0xf40a989a70316)) (q (w 0x6541b7813502da 0x36c0958bdf0766 0x17d206dc1d50066 0x2f7c38b412b827a) (w 0x3544428634826b 0xbfa0a9cbdf190a 0x48406a80390c06 0x5b614e89b3023e))))))) (w 0x126c0c5c74502fd 0x75407888df006e 0x64606d81530d8a 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,9297717527127064322073),(12,1007731),(13,5756032731472638705696),(16,7084391977708732424256),(18,138550948315246),(19,1080982120619196528),(22,6789163011584847675527),(23,139104395567159),(24,42041379126635295269290386826728005665),(25,12214255649),(27,46),(30,121510464962674),(31,14161666199),(36,16107331696),(37,9224457518178184413298),(38,136902151200949),(39,9335174021861613166706),(41,9187491980132503199888),(42,2474753587291223978450729214271520),(43,8892262983769162653838),(44,123707273224246),(45,13892501614),(48,72543149884016043649269807),(51,61029405171737),(53,14362001441),(59,4464621029225151258671),(60,9187559530828378996889),(61,139103053734002),(62,123708951249053),(63,1117024661265236065),(64,1139532211961094177),(65,7121235938904768626828),(70,1080970023642554480),(72,9334845201358951080026),(73,1008911880117485601),(74,12214755438),(78,968379483538202688),(80,9335137935332045414432),(81,702645114417922081),(82,1139543212849643726),(83,138555109105784),(85,7932978218497321877542),(86,1008924523293098080),(93,1139534413333717165),(95,100614307520609),(98,14429905043),(102,118211393020039),(103,118207567519858),(105,54408008319310177917214753),(106,1008924524165546080),(107,1139516821147426961),(108,819723859577913398),(109,968380032958079009),(110,9335169499568207233057),(113,123709487718514),(114,121510464962760),(117,14362820694),(118,131951664193648),(121,1008911880117076001),(122,53332488618016),(127,549505682375450711),(128,1126006572088516762),(130,44131105699797613446176797),(132,8265006138415385100321),(133,9150287701274698194977),(134,72542264183577182673707022),(135,9150593972439249518625),(136,66498742205441671552966795),(137,6862846396840845164654),(138,1008889883777048600),(139,67077591752759),(141,1121499123834781831),(142,86321730314382),(149,118207701319704),(154,1008924524568256608),(157,68727396483163),(158,123709487775768),(159,9150458859502760444038),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,614090803299299220424373952544),(164,873791246241448070),(165,873793445264703622),(166,873797843311214726),(168,8265006138414580326433),(169,1008924527923798112),(170,132504104542361),(172,63229301415995),(173,16980140143),(176,11275657350),(177,62265066780993349730877487),(178,1121499123834839191),(179,67077122220111),(180,55314075418129009113047068),(181,131957033328807),(182,626465367657270071077928894560),(184,58034195383254618657792033),(186,7084252339178020798496),(187,128102769434758),(188,94018043199622),(189,1008911879848075288),(190,1974386),(191,8188248174),(192,1008923974476546137),(193,76471457997162163891142791),(194,294663885563072229661584252942),(195,101167351947411),(197,1008906380277301344),(198,1134990676900823064),(199,67706930105748257946779681),(200,67707778867651979039146017),(201,139102583791803),(202,869273900369584161),(204,134154512908402),(205,136901345615986),(206,657601420891971639),(207,7919788142),(208,101709188136992),(209,67078128984111),(211,8265069192108703334433),(212,1139547606802047090),(218,1135012671697158205),(219,1135039055412461678),(221,7637866357513452904495),(224,864769752597151808),(225,137451907014813),(226,9297713003737905750030),(227,131954281685136),(228,702645114417717281),(230,1139528917520367730),(231,292766414593589277),(233,67077927714903),(234,1581239),(235,139104395690160),(236,16107126902),(237,102816485367922),(238,9150666024534252462127),(239,102816619585650),(240,100617327632498),(241,131955220758646),(242,837769598330101906),(243,819754100241612915),(244,837768498751094899),(245,12483223607),(247,1135030263882932320),(248,56826413419416140163268748),(249,83569393803297),(250,139104932823154),(251,15101223119),(252,864756007023673403),(253,932345737978658880),(254,9224493551373786759282),(256,14430101639),(257,67077591982135),(258,508942496047759407),(259,684626315043414049),(260,139102114128042),(262,118207365963831),(263,9187491980133577384130),(264,1013430876666085521),(266,864758206047117376),(267,1080966173070065774),(268,1139531664957284466),(270,1121528262973612183),(273,4464575984431777832985),(274,8855364976076176875535),(275,100617461899411),(277,4169428079254035619857),(278,74961665777190732219211823),(279,9297843613625127403552),(280,549502383840256055),(284,1135007169575239734),(285,76171477040520898311102488),(287,878307490923741217),(290,100615851221056),(291,64878904459323),(292,7718420567),(294,118211795861618),(295,132506252230813),(296,453131393597983050157349142554),(297,1135025313731919996),(298,13087203431),(300,35737886392352),(302,1135020364050161742),(303,35738154827808),(304,101166412406919),(305,963875881561735232),(306,113257885909039),(308,35738154893360),(309,707149263398813798),(313,76170222400688170847559697),(315,7718420535),(316,1139540460647653546),(317,563014832325771329),(318,102262769565751),(319,563014831990120539),(322,139104664068210),(325,562985691307573277),(326,1139535512979595432),(327,549504033309335631),(329,596759038729620380975490334752),(336,544983387358937113),(337,1126034062429274226),(340,8154023897061214609437),(341,8855364976074700480550),(342,76171181775474298347446304),(343,1080987069696835665),(344,136901680807991),(345,1135041810500321395),(346,67078330368103),(347,4868288383326301803093576500609112),(348,64682918420222607610462299),(349,67078129066031),(350,74960485185570016552927256),(351,67077927714919),(352,7158178972145177116786),(353,67077927714871),(354,7600936840569283461239),(358,116562393710707),(359,1017931176080760946),(360,132506990543024),(361,123709488218312),(365,14429667463),(368,1139543212849643722),(369,544983388365709337),(371,106115355795602),(374,6789199049178161004692),(377,132505044328583),(378,53332220182560),(379,76171477090079192420417688),(380,9298167905234562252832),(381,16980598898),(382,4612194978517701885969),(383,6936786505969716887691),(384,1080981566501290094),(386,136904768413877),(387,963872583026892910),(388,117655932395630),(389,74960484802728311279583264),(390,136347630067822),(391,64383085321282157165019270),(392,35666890743346460969328665),(393,72542633375163836296192038),(395,1013426478418354370),(396,100063746351214),(397,113263389532298),(398,136901680873582),(399,1139489880159633542),(400,139104933027954),(401,129757540335786),(402,545000433077911608),(403,124258908258418),(405,2048241),(407,1121528812326723753),(408,136353804140654),(409,102262501171310),(410,8855364977177434046575),(412,79172287078433),(413,495439944778039310),(414,9224444004628845396136),(415,6862891440529069260833),(416,7084391982655930638369),(417,1076484020429799631),(418,549504033309073455),(421,130855844044995),(422,1008911880117420065),(425,942183),(427,117659958984814),(428,139104597450940),(430,508960090381090833),(432,623997346519066691626903617670),(433,62266874597943570114494574),(435,113809789468807),(437,107213860454534),(438,450657326576244450456389468192),(440,1139547610090487922),(444,1139547061341659341),(445,1013426478418247825),(446,864758206584176687),(453,72543814259588907627249807),(455,4353868498392762753046),(457,138553297805468),(460,138550948356198),(461,4169401059852140388369),(463,1067421839351775292),(464,136905641074802),(474,292766965087731744),(475,138553498763357),(476,9150449851753615007760),(478,1859699),(479,7932793588508476964943),(482,123709487759505),(487,544992736429408312),(493,837769594503962681),(495,7896134311184134504592),(497,1017928977057505394),(506,7158178972147391709298),(516,9335174021312260038808),(521,1949810),(522,7822122132917426733192),(523,463918595744325646),(525,9150512881256066572303),(527,544988887064903712),(528,7600923335263932358715),(531,1013424278791012509),(536,842273746773524594),(537,80273610948710),(541,16711630971),(544,3800470679781707800623),(547,1116998268891955247),(550,1139540463198052466),(551,68727396483131),(552,121510330515570),(553,1139534964968824946),(554,67078129041467),(556,106115422855322),(558,1013428126544494616),(562,138553566240924),(566,4464621029226292305958),(571,118211527385203),(575,1695858),(576,436899747497443360),(578,72543703606147162779549811),(580,6863013036624933077107),(594,105565599522880),(595,508960090113040416),(596,4464621031976145002543),(597,7158165463546593362034),(598,113811735650449),(600,1008908579367706720),(601,12282175630),(602,6863013045421294633075),(603,76473450434690902668943474),(605,292764215570333721),(607,1121528812259319953),(608,6863013036624933150835),(609,139104932601970),(610,121510196109427),(612,118209782104209),(614,508963937866612783),(616,67707483715257492971192353),(617,1139547610090717298),(619,1139547610090455154),(620,136902151110825),(621,76171551124775457265172594),(626,846779546565165170),(627,123709488218226),(628,1139547610761625714),(629,1121511768487010418),(630,1126029662772084851),(633,623989486730117550786159575056),(634,9150688560678224183411),(635,139104932528242),(636,9224389968030252286066),(637,64878568759355),(649,7932924195096693964879),(651,121510397894811),(652,136353804116083),(654,292766964349526048),(655,14362271859),(657,16643973235),(660,130855776837774),(665,113257684557902),(671,138550948356211),(672,16912441459),(677,8855446074956477890647),(678,136905305530482),(681,9335169526510940274803),(682,68010010394640720778674290),(683,7933027775691516592243),(687,1121528261564104848),(690,1139547606533513330),(691,1139513522344271986),(693,1116998272919207993),(694,1126007121710071922),(697,14429610098),(700,9150666030585996312720),(702,842257252689756246),(704,14429577351),(705,563014831990071355),(708,1121512317907263602),(711,139101241565341),(712,9224335906142623694962),(716,508942496047685664),(718,4169401060405050613785),(722,102265051529354),(729,1080944184179867760),(731,1008911879848984609),(732,842273196212314227),(734,544988887400505376),(736,7932942210597533524001),(737,702641815480746012),(744,9150593984531058524192),(749,842273745229897842),(753,842273745968218226),(754,75564763627946491797192819),(760,2056306),(768,1116972981198831736),(775,1076463127560872050),(780,1139547607003398258),(784,8855365002463449587776),(786,6936818046562083356826),(787,837749804301860922),(789,562985691509096496),(790,927821796849270862),(791,16980385949),(793,80273610948698),(794,1008886590141939808),(796,137455128305850),(797,9334921798841869369497),(800,8855274878243026100282),(801,1135006073687965820),(803,837769594504372278),(805,139104932405362),(807,842274297670189170),(810,107214866964595),(811,130857723052202),(825,614090802635468642497459511328),(834,85768752554011),(835,118211795402866),(839,1135044011469906035),(852,132506252238926),(860,16845856882),(864,9187410894443254759527),(874,139104395993282),(877,8265073695707928616993),(888,1117015860944019485),(904,1080969473349263407),(905,16107815023),(906,74962256262174269264887864),(908,1966191),(910,1117015860474355808),(913,136353267245134),(914,136355548946544),(915,1597526),(916,508963937799643153),(917,927843786075037774),(918,4464621029225755320337),(920,1085492319867273425),(922,139104932995150),(924,100617260548239),(926,8855301932278463569979),(927,10268819591),(928,1974459),(930,123157517099104),(932,8265069192107898028065),(934,16644751479),(936,136353804632183),(937,16644489335),(939,8154429269412163371161),(940,118209782169742),(944,118211795673235),(945,85770161840156),(946,7158178974346951868550),(948,118209782194321),(949,139104396050640),(951,13892796561),(952,16175079631),(953,14429659278),(954,14429667481),(955,118211392749703),(961,1080977172481302582),(962,16912957563),(964,7084369463005371957271),(966,1134987379708313724),(967,864771402066083904),(968,837755852756664378),(971,139103322104002),(974,1139548159443738797),(975,1126024165750882418),(976,12617998475),(978,16980492402),(982,128107467563142),(983,13960339595),(984,963875885588340800),(985,819735405792378934),(988,9150593984536427307062),(989,9150593972441799458873),(990,1121496924475826326),(992,13893066891),(993,1013409980038627382),(998,6899902018972895789110),(1001,8265006138415117197345),(1004,12550611091),(1007,819734300173066256),(1008,12550815883),(1011,702645110793838625),(1012,102814740168794),(1013,14430003350),(1017,2048111),(1019,1071971074416238727),(1020,1080966173405634672),(1022,644071377401937999),(1026,644071375254192175),(1028,139104395731117),(1032,508950193299922958),(1033,136905305596117),(1038,837755299443515453),(1040,927847083804196911),(1045,118209782366265),(1046,9150670558927856730280),(1050,113809789468817),(1053,1761475),(1059,517946946456313882),(1060,1499283),(1061,102265051635847),(1062,100061598310439),(1063,136355616891085),(1066,9150449852302700060736),(1079,563014832191553595),(1080,14430093507),(1083,14429872275),(1085,869296444452053127),(1092,113263053447302),(1094,139104396001450),(1096,1139543212044034234),(1102,1400971),(1103,463901001410535438),(1106,4169432588351288385583),(1107,15101190289),(1110,9224444017824461439114),(1114,139104932987093),(1118,1080943079768596527),(1122,118207903088787),(1125,118211393167510),(1126,8302003220902328230038),(1131,12483256422),(1132,9150670558927856992456),(1133,963883582840430656),(1135,123157785567328),(1137,76170591209447962200899616),(1139,1135039055748030576),(1140,12349530259),(1141,138553498493024),(1143,14362992779),(1148,100617260548230),(1149,14429937811),(1150,8744265651027836411951),(1153,1085491219483205826),(1154,12953493680),(1156,62871522186868501603516555),(1158,136355885326525),(1159,10335953035),(1164,138553499295945),(1166,1116994970424639603),(1167,14429634695),(1168,1761415),(1169,1843405),(1180,131954281144384),(1181,968379483135492160),(1182,1080977167783485511),(1187,596759038729620383174513614880),(1189,9298023757610289201184),(1190,118207634554904),(1195,5608490317826732245016),(1199,1695867),(1201,12483256440),(1203,138548666654744),(1205,475412500584520231465588883470),(1208,13087727702),(1209,837768498281513083),(1214,1116998823077904536),(1215,797193762584780814),(1219,7600707124548801265678),(1221,113261979787408),(1224,460559638333750857985344004128),(1225,9335178532060927746253),(1226,1071971074416623761),(1227,13892763793),(1228,36574175471427284665638967),(1231,86321730297995),(1235,16643973175),(1241,139101174431901),(1246,2072687),(1248,4169428084752130891790),(1251,2048207),(1255,113809789468811),(1257,4612122917624928018464),(1258,16912441446),(1260,13624287371),(1261,562999985160208413),(1268,136905573720217),(1271,4464621008332886638617),(1278,12550643847),(1281,14429593735),(1288,508960090381475872),(1293,968374534997622918),(1294,1228939),(1306,98968060395688),(1310,4612122903329330561056),(1311,8855121781696299016225),(1313,837749804301860987),(1317,124806851911818),(1319,837768498281513018),(1320,8117522241875204046988),(1322,136905372393641),(1326,13892788359),(1327,102814740168732),(1328,12952510513),(1330,1121528263443390664),(1335,62266395009596707683442736),(1336,44131105699797613446176793),(1346,1080966725309087856),(1351,648567828726947869),(1352,132504104689837),(1370,14430126233),(1378,132504104698001),(1382,14430027929),(1386,1139516821147566234),(1389,4464621029226963197977),(1390,136352327721024),(1407,864788446711185552),(1409,1013431425616593053),(1415,1085495067438088337),(1424,100063007858742),(1425,131953610055734),(1430,12550643854),(1434,106114684625049),(1435,106114214731921),(1436,106115490029721),(1444,7158165463545855164550),(1452,1117015867252736089),(1453,12550643862),(1454,2072783),(1455,9298023808193931870364),(1457,76473782561663618685304988),(1459,118210050629785),(1460,10537255051),(1466,139103321997457),(1468,1695931),(1469,4169256924873861890073),(1470,3837386685927263756335),(1474,138551351009344),(1475,113261912449102),(1483,873799495061913738),(1489,98967590600794),(1492,594278926303804300747912888367),(1494,1080981022584717456),(1495,56826413423925238221193362),(1497,864793943195304000),(1509,1008891537675518010),(1518,139104396050608),(1519,14429692051),(1521,968374534997680271),(1530,8855364996965891448886),(1543,1121495823554912392),(1544,12282208403),(1546,562985691509030944),(1547,2072817),(1549,10268844167),(1553,508942495779250208),(1557,1139543212044009644),(1558,102265051594898),(1559,13893034119),(1561,139104597409980),(1562,53198934853679317580349574),(1566,1135020364117237831),(1567,873798944500670602),(1569,12282110087),(1572,12282183833),(1585,124806650757288),(1598,136903225057464),(1602,13892821131),(1605,1121521114201645228),(1608,810742502202212376),(1612,927840490828922958),(1615,1139516821147631786),(1616,139104932995265),(1618,869296444452053111),(1623,8264843986837359870045),(1624,1008905284121591904),(1625,102264246067216),(1626,702645114417979425),(1629,98967590600806),(1636,8264974609920868843616),(1643,1121520015293997209),(1644,136904298741944),(1654,113812004118673),(1656,10537345171),(1657,833228057832972320),(1661,10537279627),(1665,4612230989720387510304),(1670,123708078530705),(1671,86321931640974),(1676,837770146475106442),(1679,123709286793361),(1682,36574359943371621388525623),(1684,851281496790737046),(1685,12349530247),(1690,4501523500931586908186),(1691,4464404830053214715921),(1694,4612194960923368480800),(1697,16175079569),(1703,14362787959),(1706,13825335343),(1710,4464621008333423632416),(1715,131955220668463),(1717,7600923328665922953231),(1725,6309281904905026920462),(1740,138554572234864),(1751,10537320587),(1754,12214788211),(1757,1139535513248047272),(1760,139101174407321),(1766,138548129783824),(1769,106115422855313),(1773,102264782938136),(1776,102266796204086),(1785,139101174341777),(1786,136902151053457),(1791,131955757604976),(1792,138552827412599),(1794,927820694115704847),(1806,4612194978517702271008),(1813,131949382230128),(1816,113262180917326),(1817,131953878589552),(1820,1080994214576455824),(1826,1135024762096869462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b40f781d50315 0x1b140c880370936 0x2eba0a9c0db02a6 0xe40a9828703e2) (w 0x47c09080d50086 0x36c0ea8bdf0322 0x2f2c48786348073 0x54e501824b11f6)) (q (w 0x125437087450275 0xbec1428b6282db 0x5b437a8031039a 0x1bbc34488df03aa) (w 0x184c09385d5158a 0xb9c01b80db0256 0xb2466482c68063 0xc40b686f51be6))) (q (q (w 0x54c0ea8ac50dde 0x48402389d90016 0x49c2ea803700ca 0x36c09580390c26) (w 0x5b414b86f48063 0x6e40d986ef1962 0x30d2023c1d5037e 0xdc01880470106)) (q (w 0x280c03281210076 0xe430981270baa 0x280c05680db0256 0xe430981270baa) (w 0x5fa018c0db0256 0x46446240399ace 0x139a023c5a501f6 0x229c316849b0462)))) (q (q (q (w 0x11c5ef87911486 0x280c01881d50066 0xb0c03684e6808f 0x30c5018a430107) (w 0x30c036862d0936 0xcc023811f0242 0x11e501803103aa 0x18b4297849b0105)) (q (w 0x48456a806d0f1a 0x280c47d81790c66 0x139c29782c28107 0x1e34453862d0936) (w 0x23ec0bc8633193e 0x7b451a40ad9406 0x95c16482c70372 0x11c6e98083015a))) (q (q (w 0x11e01881d50066 0x359c21282c30079 0x1e142328909070a 0x2dd445380f90076) (w 0x11c0078cfb121e 0x11e01881d50066 0x20e2e481270c0d 0x12642eb81270c29)) (q (w 0x269c0bf40ad81de 0x2b429b81168233 0xcc07780a30106 0x11c06d812b03aa) (w 0x1bc27380308107 0xcca056c0830242 0xcc05681178a0e 0x4840378d5503aa))))) (q (q (q (q (w 0x49c30b40838106 0x17c4bf40ad8bb2 0x204c2d285d705ee 0x10a418b8797084a) (w 0x201430a416d8ee2 0x5b409381af0b4a 0x7540198771015a 0x11c01880db0256)) (q (w 0x212c16d416d8106 0x11c0b685a500e6 0x49c30540838106 0x36c09580830b9a) (w 0x240c2424083808e 0x109421483f7007a 0xc4041883b00fa 0x49c30e4083808e))) (q (q (w 0x140409d416d8bbe 0x28c24a81d50066 0xa1c144816d015a 0x11c041850f0af2) (w 0xf2051c0db0256 0x1f0407c84250b72 0x1cc09040ad83aa 0x1604039416d85b6)) (q (w 0x540938a5e8323 0x5b40c881230192 0x28c056877111f6 0x20c02380db0256) (w 0x49c2ee40a38062 0xe4c07240ad8c36 0x10942148409041e 0x11c06d812b015a)))) (q (q (q (w 0x28e05180310106 0x1cc021862505fd 0xa1c4fe807d058e 0xc40518b2d01e2) (w 0xec43938083008e 0x641324031806e 0x11e00c81e28087 0x11442c386b905cd)) (q (w 0xc5c0fb83430166 0x10a4212803d0aaa 0x28e1de8c2a8107 0x2f443d802d000d) (w 0x1dcc1a48acc805b 0x2b601e80310f4a 0xb443d89b30151 0x86418f802d800a))) (q (q (w 0xbec34380ad0f3a 0x1dd43b980410172 0x298442340a98062 0x327c2198627113e) (w 0xdc0ea817903ce 0x2cd411e82ec815b 0x2b2047c08f0022 0x1dcc020805f14ba)) (q (w 0x1a056c77501ce 0x2b4039887b04c2 0x1dcc02080b9011e 0x38e42b140078eea) (w 0x202403c82c909ea 0x2e4003814f0536 0x1c26283c6800f 0x2e43ba81d50066)))))) (q (q (q (q (q (w 0x1e05480311b82 0xb240d2889f0865 0x462054c84704e2 0x79405484d71486) (w 0x355404781450c4e 0x1b406b8df3006e 0xcc6e080071406 0x10402f80b903aa)) (q (w 0xc43ba80e70ee6 0x14bc0ce817e800f 0x23c3c681491746 0x1fac50187750082) (w 0xdc3b9806d1aaa 0x83401240a98172 0x35540548dd30296 0x280c3f587750082))) (q (q (w 0x2e401b877300da 0x5140a184da8153 0x2f642682aa815b 0x37a06dc5810ee5) (w 0x5fa06fc2c70206 0x34c29780df194a 0x52431a8ba3032a 0x1dcc020808f0f1a)) (q (w 0x1fac05480830eea 0xc400380db0172 0x52a047c1d50066 0x10406d808f0ae6) (w 0x2e43f587750ee6 0x34a4163408f8062 0x23c01882370172 0x2a604c8ab4811f)))) (q (q (q (w 0x18b2069c0310eea 0x1b413f80370936 0x1094172830f0c6a 0x18cc55a84c5059a) (w 0x34c3c680410172 0xc43ba87730082 0xcc0478507000e 0x1e01880db03aa)) (q (w 0x1a7c2eb81390dd9 0x172c09386088063 0x2a407d408f8392 0x34e00380930153) (w 0x115206dc20d02fd 0x126c4908635041a 0x37e0038037034e 0x126c06f80db02e1))) (q (q (w 0x312441a8033034e 0xdc084892101a6 0x1c04980b9069a 0x34c032812281a7) (w 0x1c04980b9069a 0x24ea06dc13501a7 0x37e00380b903e6 0x141c55a839702c5)) (q (w 0xcc4908687006e 0x272072c0df0ed2 0x34c00380e503e6 0x3960698cfb01b6) (w 0x34c07dccfb01bd 0x68c01b40db81b6 0x10cc093c1eb0207 0x36c08ec99f023a))))) (q (q (q (q (w 0xcc49080e500da 0x47206dc0d30ed2 0x1b43b480331242 0x5bc01a40e581f6) (w 0x44201ac085010e 0xca401a408581de 0xf404084031232 0x37c0328051010a)) (q (w 0x9f2028c9210172 0x2f7c31680370936 0x3943b480331242 0x36c0728051133e) (w 0x146069813501a6 0x1c4908bdf031d 0x1c2db80b91b5e 0x2c0a028c0d300a2))) (q (q (w 0x1f4212803d08ee 0x2ad409989568103 0x3c34a85cd0fd6 0x248400383b105ae) (w 0x34e047813c810b 0x109400380810eae 0x4cc33f40db810a 0x1c06940df8b92)) (q (w 0x10941fd80da81a7 0x10405440db8852 0x34c05c8773023e 0xf12054c05101b6) (w 0xe0416940db8172 0x10a41ba80510152 0xb32028c0510152 0xfc1e140998132)))) (q (q (q (w 0x2a605980ce807f 0xf41fe823f0f2d 0x1c3c28019084a 0x14400387d300a2) (w 0x267c3b181088167 0x4c40a880a91486 0x248400384a511be 0x6405980b900a2)) (q (w 0x1e5c27340cf80a2 0x33c3c280190fd6 0x14605980510172 0x52c09987731921) (w 0x54039814d0292 0x14447d878f010a 0x170200ac921000e 0x23ec3c780db1a1a))) (q (q (w 0x20ec490800700a2 0x2042144015802a 0x243c08f80b901a6 0x14400a800f01f2) (w 0x33b4538894c802b 0x543e0878f16b6 0x2484003805111f6 0x170c06d81048103)) (q (w 0x1f043c780810b82 0x23ec4908007002a 0xd0408f401580a2 0x24c1a680b902a6) (w 0x540288921000e 0x4d409b809c8103 0x2045b3817b0b6e 0x1e0038051002a))))))) (q (q (q (q (q (q (w 0x5fa00ac14d0159 0x110c1e74051894a 0x21609d86f48103 0x1a9c34f852f02cd) (w 0x1b8204ec69b0d2e 0xbbc1884085810a 0xb540bc8470815b 0x13ec52740b38026)) (q (w 0xa7c1ac40cf9746 0xf4c00d40d3850a 0x28442de86cc8037 0x39612e86c281b7) (w 0x373207dc20300d5 0xe7c4a341058456 0x3aa084c4df04ea 0x6c412c4111883e))) (q (q (w 0x4ae17185ea823b 0x36e2de80db0e0d 0x264a052c49d0149 0x9cc2ef41358a76) (w 0x4f624c80368273 0x12da0a1c3151199 0x1d4c0bf414f86f2 0x1dac18188d882c7)) (q (w 0x232c174416788f6 0x19fc56e81f882db 0x15540a1834e82df 0x235c0bf41438942) (w 0x1a44298870e82e3 0x6763208682832b 0xc620d2c2710b31 0x6240eb41af8876)))) (q (q (q (w 0x626448888d1856 0x67a07dc00701f5 0xfc0b641b19ace 0x114c01fc2e905e2) (w 0x5fa09ac4a1026a 0x3c059416d9646 0xbf438140b38012 0x134c04d82e68367)) (q (w 0x2f7c219409b89ae 0x276c30a41cd990a 0x7320ebc6e30d16 0x297413541cd8402) (w 0x32140e684810302 0xfac34581d103ae 0x1c0c23f86e30dda 0x7ac0bf80370932))) (q (q (w 0x5b20e6cb5d12be 0xd4c33a416d9bc2 0x7460e6847f03aa 0x74413b8d55006d) (w 0x25cc016814883af 0x2e43ce8a1d0d0e 0x4446e0803d0152 0x235c1ad8adb1bb6)) (q (w 0x9f471885f11c66 0x9f44b181d103ae 0x9f446f827d0f0a 0x36ec0d484d8805b) (w 0x26e04d845709d2 0xb60eb817d0059 0x5f401681d10e25 0x1e0c18c402d83ae))))) (q (q (q (q (w 0x754016864703a2 0x19f470e866e8153 0x1d4c04d85868223 0x4440ea8de102fe) (w 0x19dc3c180a90be2 0xb40e8866b0ce2 0x28c0be409b83aa 0x75406c40a39012)) (q (w 0x36d40ea866b1642 0x28c33e817d03aa 0x75401681d10136 0xd2c1c58528805b) (w 0x26e16f82dd0942 0xcd419386550585 0xb5c16c82e70136 0xb40098009001e))) (q (q (w 0x12742f884708137 0xb540bc809b03ae 0xb64004800f0026 0xbbc171409b805a) (w 0x2a63428d348147 0x36629d87f3022d 0x364088c07b0849 0x3c16a88ac822f)) (q (w 0x258a0bcc4a105b2 0x1e5a0d4cddb0542 0xcf20bcc53b02f2 0x8ac01b41d18636) (w 0x9f47198e311966 0x45c0bc80eb16ea 0x15b40f58171022f 0x26c29d80d903aa)))) (q (q (q (w 0x121426141718e32 0x21c42148b75084a 0x14e029842483af 0x1e140f2c1eb03b1) (w 0x9da0b8c17103cf 0x78c25084130e32 0x347a0f6c1eb0876 0x3434212846514ca)) (q (w 0x5c436a809a83e3 0x4c0ad811283e7 0x7ac0f98009001e 0x7ce3c2812682b7) (w 0x35540f9839902fd 0x7ac0f9c771006e 0x7ac0f9809a83ef 0x4820adc15b02e2))) (q (q (w 0x1dc4132417180be 0x10ec0f9c1eb006e 0x24007836a83f3 0x1ae003806a841b) (w 0x76044801d0f59 0x1c644af80fb0135 0x2ce16c80b28113 0x33a107c7130405)) (q (w 0x1ac2868dc1166e 0x33e6f987130136 0x6a60ae81a9041d 0x38c4719822b1965) (w 0x1ac0d480cf041e 0xa3c36340cf8136 0x33c37686fd11ae 0x26c035850d006e)))))) (q (q (q (q (q (w 0x143401240cf8112 0x143406780248353 0x224389809b00d6 0xa92067cc170113) (w 0x21c1688197020e 0xddc0df8ac5120a 0x68a043c06d0ede 0x1e1401b806b0a1a)) (q (w 0x1852083c0cf0136 0x81c0978a5d04d6 0x21c08386ed0bae 0x22404d800711de) (w 0x99401b4087819e 0x26c035850d0113 0x21e0678785010e 0xada04dc23b0bdd))) (q (q (w 0x18c0c240cf96b2 0xcc334802c820f 0x235a016c1d5010e 0x21e0168119022e) (w 0x21e04387850231 0xb404386d503ed 0xb40fc81ec810f 0x3642b64087810e)) (q (w 0x1afa06cc1d50a76 0x1a0435b80d910de 0x6a206cc087134e 0x1ac06c849d05c2) (w 0x21c16a82d902b6 0x20ec10186ac81b3 0x21e04380d90876 0x1dc46aa40d98e32)))) (q (q (q (w 0x364043802d006e 0x7543a9816c810f 0xaa433e40d9810e 0x19a433186d5084a) (w 0x21c01680590c0a 0x19ec06c817d03aa 0x206cc1d5010e 0x19ac0eb85c70456)) (q (w 0x19a40bc8b75006e 0x19dc06c8675005a 0x198a08bc08703aa 0x2c8c08cc67502b2) (w 0x56e0ea8087025f 0x19bc2738d4f0b05 0x19f40ad84130942 0x21c3318b23022e))) (q (q (w 0x113a016c02d03aa 0x104c33e84990a06 0xb424e8ca1006e 0x75404386750cc6) (w 0x640f2402d81b2 0xb4123867e810f 0x21c1de855281b3 0x1a7c25282b4810f)) (q (w 0xb40284117805a 0x1a9449c811680a3 0x35747194117805a 0x1c4c0f5805082b7) (w 0x47608e85d482db 0xda028c71300a1 0x77410f8e331846 0x7fc01b8b5d02da))))) (q (q (q (q (w 0x1a8446d807682db 0xdf203bc02d0d3e 0x5e638981eb005a 0x5e446b89991c65) (w 0x5b4003806b00ee 0x2df203bcb5d006e 0x1bb437786c50e3a 0x2d740b6806b00ee)) (q (w 0x258c0ee4077806e 0x1dc01686a503fe 0x12941be4077806e 0xb434f849903d6) (w 0x1104362416d806e 0x28403b41798dda 0x258c0d140a182da 0xdc0f580a10e02))) (q (q (w 0x1b40b383508143 0x5fa0d4c49d06ee 0x6a4018849902a2 0x28401b81eb005a) (w 0x6f464c415180ee 0x11040d3874901a6 0x2f72069c06b005e 0xf4c46b80d30102)) (q (w 0x1ac10f8265005a 0x5e40f581890856 0x624215808702a2 0x2840358077006e) (w 0x1104366408182da 0x204380810f0352 0x62421580a100d6 0x1de0168077006e)))) (q (q (q (w 0x79a040c13b0d35 0x1a1c01f408780ee 0x1a9c298827c8143 0x4f4016867f00ee) (w 0x1c0a069c02d0d3e 0x1a2a087c1eb0346 0xdc0878d030346 0x1e14069807703d6)) (q (w 0x29740dd410f80ee 0xddc036834f1a1e 0xce424c8d5501e6 0x45424e81eb02fe) (w 0x43c0698037026e 0x1dc3c2802d010e 0x1bb40f78102810f 0x21e03b81eb010e))) (q (q (w 0x21c0ca81030e01 0x9f203bc1eb00ee 0x236c0954087937a 0x1a7c681870281a7) (w 0x9f401b84990d16 0x1292081c02d010e 0x40c01b815b005a 0x11344818292821f)) (q (w 0x2cc00c84a507b6 0xb4087849d08f6 0x40c295807703fe 0x32ca081c1030f0a) (w 0x1e5c718822b16ea 0xdc03588d71c66 0x15b403b8103010e 0x21c29d81ff0032)))))))) (q (q (q (q (q (q (q (w 0x21c31c86d4810f 0x79c043c0770a76 0x21c3c2807703e6 0x1dc093870080ef) (w 0xac403bc07712c6 0x40e01e81f4810f 0x1dc087c43b03b1 0x204353412783d6)) (q (w 0x4ae19b87348103 0xfe2b681fd007d 0x32ec219802b181d 0x3cc08a80571a1e) (w 0x19c25f806d0d3e 0x23bc04383390932 0xb40938077006e 0x1bb2015c1cd000e))) (q (q (w 0x10ec0f5802b0346 0x9ea015c077006e 0x1a2c33f86930932 0x2a202bc02d03d6) (w 0x6d402b817f0932 0x7ac016812b00fa 0xdc19b86a90876 0x104c03b81270056)) (q (w 0x7ac0448127093a 0x177a015c0770876 0x184202bc61d025a 0x8341914067951e) (w 0x13a203bc2d905aa 0x1f62cc827111fa 0x17fa043c62f0391 0x1b52054c5df0266)))) (q (q (q (w 0x744ca40f38d2a 0x1b424f8b0f06ee 0x37e06f85e8803b 0x45637682b50de5) (w 0xba208cc02b0231 0x382093c68f0ec2 0x149c1598177013e 0x8d44f482270162)) (q (w 0x1d4c6f0837c813f 0xdc38c802d0056 0x23e404b84888163 0xc32070c0cb0eb2) (w 0x762095c95f0e32 0x4f637986ed09fa 0x17c405980cb0285 0x78447c41438942))) (q (q (w 0x23bc0a8c13f0182 0x257c03f813d0286 0x4ac2f880b30162 0x1ddc198413d8942) (w 0x257c38c813d018e 0x1bc0a8413d8162 0x17c4059813d00e2 0x1be05884a10256)) (q (w 0x184a058c791067d 0x2ce2db863519f6 0xac33a849902c5 0xac6f0412b806e) (w 0xb4223412b8256 0x104a09ec95f006e 0x1c0a0a1c49f0a46 0xdcc20987970212))))) (q (q (q (q (w 0x1acc38080bf0dda 0x50c02d84990d16 0x257c037849f006e 0x212a084c13d0256) (w 0xbcc0048373084e 0x3341aa85d0827b 0x4f401b805b0932 0x42409580c706ce)) (q (w 0x274c381414380de 0x50c1a881670dc6 0x126438086ed07a6 0x1c424f803700b6) (w 0xc06681fb01d6 0x31c1b3813d000a 0x1d3403781090256 0xe084812b019a))) (q (q (w 0x4c43008c110c35 0x1b6a002c855017e 0x1c661786350182 0x23bc61780050ee2) (w 0xcc003806f005a 0x24a001c02b0006 0x134403682450966 0xd342568092800b)) (q (w 0x2fe0d7800280df 0xdc0158677092a 0x42669e867c819b 0x4ae38c831d0005) (w 0x1662098c1590d3d 0x74c035413d836a 0x54624c81588287 0x23e20acc4990d81)))) (q (q (q (w 0x147c065848910ee 0x3360668c2f0256 0xac33181090ced 0x336066847e8213) (w 0x68a095c2bb0091 0x2fa0adc6751a9e 0xdc01586750932 0x17c4025803e817f)) (q (w 0x10ec01b815b017e 0xfe066802b0006 0xcbc25e8aff0cad 0x49c18a847d06d2) (w 0x25c4070848900da 0x30bc01683b10196 0xc24f841316ba 0x3860ac87028097))) (q (q (w 0x127c209804b060d 0xc21d80cd007e 0x25c41a809e824f 0xfac24088f90302) (w 0x126421986e30182 0xdc47780e1024e 0x104c0258b5d185e 0xc066849f007e)) (q (w 0x1a240a886ec807f 0x127c01b8413007e 0x4c433f403f819a 0xb434f8499005a) (w 0x6845cb404b806e 0x1ebc0da8a5502c2 0x93c1b9802d0312 0x1aa40258c2f077a)))))) (q (q (q (q (q (w 0x33400180bf066e 0x73a001c47f007e 0x19dc02c8605035a 0xac01686650cc6) (w 0x265c0b4876e807f 0x3044642818f00e2 0x30bc037800501fa 0x143b880cc800b)) (q (w 0xac01680030066 0x1b3a002c1030007 0x4ba025c683147a 0x359c06c406f8056) (w 0xda038c003006e 0x145426640978576 0x1cac0ce8c23094e 0x6b404b891d0a6a))) (q (q (w 0x148c001803700e2 0x25e00181e280e3 0x1a7a04fc10f00e1 0x27e04f8503005a) (w 0xc140f48cf30425 0x32c25a83cb02d6 0x1a0c21083b4817f 0x61a066c003005a)) (q (w 0x3341ad83bf19e6 0xc6b380bf1822 0x4f205fc1ad0196 0x2fc04f40cd805a) (w 0x1c6037803700e2 0x3ac2828003008d 0x39c128404780e2 0x2f8c3b487590e7a)))) (q (q (q (w 0x32c02486a1117a 0xabc112833a8093 0x1472038c6c91ace 0x12403887690e7a) (w 0xdc06583cb05d6 0xc346802d0d42 0x12603780470ff2 0x1fe40018d67060d)) (q (w 0x11e02380370092 0xabc2ea80630675 0x184a024c6c51ace 0xbac024406f839e) (w 0x32c03787690796 0xac33880030d12 0x1bbc016869d035a 0x12c41838037008e))) (q (q (w 0xc01b8d67008e 0x28f403e867c808f 0x19ac0d68de103ba 0xac01686650cc6) (w 0xb40b740498006 0xe2037c0031ace 0x111445240718006 0x38c446b896306b6)) (q (w 0x1da4425409f8006 0x61402f841b0eb2 0x1c8c1ad80550e02 0x1bc0d6809f012e) (w 0x11c0248d6700fe 0x1a9a02ac003006e 0x1a5c34d80051c3a 0x1540238003005a))))) (q (q (q (q (w 0x1be0878054800b 0x1b8a025c0030095 0x12c03181850366 0x1da415784f300de) (w 0x140d68103019a 0x11c016804900aa 0x1600180371ace 0xbd4084807d0f71)) (q (w 0xb4332866b17ea 0xdc02380030056 0x18841854049800a 0x2292025c003005a) (w 0x1b1c2228c1b055e 0x106a02ac6cd0ce6 0xbd41e98b591836 0x17441ad82ef0676))) (q (q (w 0x1fc025805506b6 0x3ac00180371ace 0x852024c049000a 0xc01b8d67005a) (w 0x12421d800501d6 0x1b1c28482ba8097 0x1a2a02ac43b0006 0x1c42848e01182a)) (q (w 0x12c0d6805500fa 0x1407580490876 0x85a002c037008e 0xc01b8d670e4a) (w 0x1c4451e4049800a 0x14346802d0d42 0x3a4128404b806e 0x1b9402587690c2e)))) (q (q (q (w 0x1c2413a80cb0876 0xac33b80490206 0x1a843468003008e 0x14180802d000a) (w 0x10ec00180371ace 0x237c0ec40058092 0x1437686f309fa 0x1a2408188e28093)) (q (w 0xdc0d680470006 0xb4002869d0dde 0x43c02440478092 0x142402380ea8093) (w 0x1600286ed0092 0x1a0c345872d0b91 0x842023c0030d22 0x12024c54d007a))) (q (q (w 0x1a3201fc037007e 0xc0284047808e 0xd144c889628097 0x4fc03284b3042e) (w 0xc3898c431092 0x14601b803f0096 0xf2c2ab80290969 0xa600180cb018a)) (q (w 0x1e1465980910e51 0x38c446b853712c6 0xb40e3871302fe 0x14410b80470006) (w 0xc7400187130096 0x1662023c0030e26 0x142434f804b903a 0x212426480eb1bfe))))))) (q (q (q (q (q (q (w 0xfc01b802d1a1a 0x61201fc005008e 0x1a7c2e58d6b06be 0xc38986a10d2e) (w 0x41a028c02d0e22 0x1a0c34585c906be 0x139c07540558006 0x1be00185030a12)) (q (w 0x1c0a014c0290a3d 0x1442cc82750c5e 0xdc016871100aa 0x11c037803f0e26) (w 0x1440258003000a 0x14023806f007e 0x11c03786fd006e 0x290c1a24005800a))) (q (q (w 0x4c34a86b7058a 0xdc0028009001e 0x452002c003005a 0xcc621807f11be) (w 0xc389802b000a 0xabc3fe84b2807f 0xb43a485b70062 0x14019806b0006)) (q (w 0x1f9a01fc03f0056 0x33ec25980b109f6 0x212409f8065121e 0x1c3a680030e26) (w 0xac00280331886 0x18bc6164047822e 0x212408b8087016e 0x9401580050066)))) (q (q (q (w 0x1c3a680030e26 0x9601f8047000a 0x12cc47480411691 0x2ca01fc2351892) (w 0x3f46088245026e 0x310c01f817b0126 0x12cc26084aa808f 0x31240778235016e)) (q (w 0x11c1a685b71822 0x11e0158033005a 0x10ec00187130285 0xd2025c005004a) (w 0xe84190837b08ca 0x194487803b0a4a 0xfc68688e91692 0xe8468f40359886))) (q (q (w 0x87410581988077 0x48c0208d18807f 0xd401d803f023e 0xac01980070096) (w 0x1401280471a1a 0x3bc6958b48806b 0xe24581832d14a2 0x2eb46088cd718fa)) (q (w 0x28fc350403b8852 0x1a5c4b5869e807f 0x9c41028003005a 0x3bc5b482ff00be) (w 0x1c2f885910296 0x8a4119821b00d6 0x12c01b8c110076 0xd40168cd7007e))))) (q (q (q (q (w 0xcc01280470006 0x37a01fc02b000a 0x18ac0544051805a 0x31c2b281230382) (w 0x17c401f87110b22 0xb4003804b006e 0x8cc10d8cd700a2 0x11c01a803b0452)) (q (w 0x1401980250006 0x23c2f5403b8056 0xd466b803b0392 0xcc0168025008e) (w 0x44a012c02b000a 0x4c001800f066a 0x1ac27f80250012 0x1601286bd000a))) (q (q (w 0x4c007800906c5 0x3c19a80050876 0x9400480130006 0x62429f837c800b) (w 0x148c1de8005005a 0x9601b80031aaa 0xc335849b0231 0x5fa015c0370056)) (q (w 0xdc0158d550052 0xe012843b0006 0xe001817d0009 0xa002c1390e05) (w 0x76c00140258496 0xae14180028053 0xa016c5430005 0x3e400140358582)))) (q (q (q (w 0xfe07880028077 0xa023c0f70005 0x9b4001404b84ce 0x156137800280a3) (w 0xa037c1df0005 0xa4400140718512 0x1fe3ec800280fb 0xa047c7cd0005)) (q (w 0x1fa400140918c76 0x25e1f180028127 0xa04fc3f50005 0x2a4400140a98862) (w 0x2ce22c80028163 0xa027c04f0005 0x40400140bf96f2 0x960128bca819b))) (q (q (w 0xa06ccbb30005 0x139400140df91f6 0x39e275800281c3 0xa074c7410005) (w 0x2a1400140eb9ba6 0x3c65b3800281df 0xa07bc1c30005 0x9e400140f98fc2)) (q (w 0x4062be800281fb 0xa083c5b90005 0xa3400141098f42 0x44e0b28002821f) (w 0xa08ac5e30005 0x183c00141178bca 0x49e2ed80028233 0xa05dc0bb0005)))))) (q (q (q (q (q (w 0xb3c001412f8c9e 0x4e60c980028263 0xa026c04d0005 0x163c001413d8ace) (w 0x5461a080028287 0xa06bc0d70005 0x2d6c00141598f82 0x86010800282b7)) (q (w 0xa0b0c7650005 0x60c001411b8236 0x9e013800282c7 0x58a001c1530005) (w 0x14367407d80fa 0x22d404c40058dea 0x5440124099878e 0x54e0158b3882a3))) (q (q (w 0x181433e828104bd 0x1a920b1c66500b2 0x3f463140d381a6 0x19aa07ec88d08f6) (w 0x30f440841659422 0x59e47385df0d9e 0x1aa0b4cdb506f9 0x3ac5d1416b8492)) (q (w 0x17cc2e98153166e 0x45e0a0811682db 0x32c5f180990eb1 0x147c15d4099818a) (w 0x25404c816f8db2 0x99204cc019006e 0x32c08f41779b6a 0xec48f8a1a82f3)))) (q (q (q (w 0x262c0b780cb02f2 0xdc00c809902ee 0x17ac3c4838e8133 0x5be1d8869d11b6) (w 0x1a8204cc2490131 0xd6c28940218042 0x14cc28f8e2b0dda 0x5de04a819f0a06)) (q (w 0x14cc7158a110dd9 0x640bf83b70a06 0x26604c8177007e 0x32c4e780c51435) (w 0x147c02d4177985e 0x16e04a809902ee 0x11c0498a1b0571 0x254617805b0076))) (q (q (w 0x1c640b587190132 0x16c00c830c80b7 0x45a02dc0e90e32 0x63a049c02d020e) (w 0x1b41a685b719e2 0x56408f8121003e 0x26606f8092812b 0x262034c0690241)) (q (w 0x64044409982f2 0x5ae0008505022f 0x30fc02a41778132 0x5e6487811f02c2) (w 0x6460b87190611 0x60e0a080548303 0x146401c416182c2 0x49401cc11301d2))))) (q (q (q (q (w 0x2d7c0cb84ed008a 0x58444e80f90212 0x26400c80370302 0x1cc0924045805a) (w 0x5e4022800b0182 0xe2005c02d02ee 0x30440b080f90a82 0x50c0ad81770196)) (q (w 0x2fc01680370016 0x5ac01cc2db0017 0x1fdc1b981d8808b 0x11425083670032) (w 0xe400085050016 0x59c722403980b6 0x147c6aa817f0a5a 0x2ec092805f01d2))) (q (q (w 0xd9c034811b0b02 0x10a022c0c7024a 0x8c1b383cb0a32 0xe402280c7024a) (w 0x2e01b805b0016 0x17404583850361 0x6e4165892302e6 0x3dc08380370ede)) (q (w 0xb4066802b0022 0x37c00085050166 0x47c090801f0126 0x4aa008c1d500b6) (w 0xf7c00c842906e6 0x37c00085050022 0x7c0ea80370126 0x4602d811f0242)))) (q (q (q (w 0x7c008807f0125 0x2c0ea811f0242 0x126c15f84328017 0x11c01d80370c5a) (w 0x5a2005c00b0032 0x4601b8d550032 0x31c09185810611 0x355400580190022)) (q (w 0x8ac350400b806e 0x4634b869f0b96 0x45a00fc21b0559 0x2fc00581d51b6a) (w 0x117c28b80508017 0x90c619802901ce 0x13dc32581f5021e 0x8e1b883210be2))) (q (q (w 0x1812014c00b02f9 0xae33e80590516 0x1b12016cc23004d 0x2dec013403994de) (w 0x40c28580808087 0xdc410800b0d3e 0x252c60b8714808b 0x1a7435283dd000e)) (q (w 0x1994022856b0bd6 0x43d8816e808b 0x35ac44f4045808a 0xdc02480518e22) (w 0x12634f800b02fa 0x40088b750139 0x2c01b817d0092 0x482008c0450cca))))))))) (q (q (q (q (q (q (q (w 0x280c022c02101b2 0x1a7c0ae831301be 0x34c0004049806e 0x4433286970092) (w 0x4600585f10656 0x13c6458a4b025d 0x2c03780f9027a 0x13240ab83128093)) (q (w 0xdc06580c50152 0x13e00580e90d2e 0x4c452587390245 0x2c03780f9009e) (w 0xfac2ce40118022 0x354319894d04a6 0x422027c0c30192 0x13e003804f034a))) (q (q (w 0x49402a805f1af5 0x16600585f1006e 0x5fc4b3859d11d5 0x16e6b3803f076e) (w 0x359c1e3858900b1 0xdc0088027035a 0x28443a2405d8016 0xfc02d83b700d3)) (q (w 0x4401b804f00ba 0x2c0818027000e 0x4401381ad0072 0x5ea01cc00b006e) (w 0xd6c117404f826e 0x359c0428011009e 0xdc6b381b7006e 0x40118d4f1752)))) (q (q (q (w 0xe601b800b0072 0x4400580070059 0x16e01c856b006e 0x17649e82e30e0d) (w 0xdc61186770bf2 0x4401b822d009e 0x16c00080390ad6 0x88c37640398052)) (q (w 0x1172027c5f50de6 0xe40be80110086 0x8a021c00b006e 0x2dec4b340238016) (w 0x353c011817f1b32 0x35540be80110086 0x1842021c00b006e 0x4cc2978dcd1a1a))) (q (q (w 0x5fc4b380170252 0x10c0038d4f0046 0xdc01c8d550022 0x2c08181628087) (w 0x8c0b1405b8066 0xcc33b81ad00b6 0x2c01b817d0086 0xda011c0390022)) (q (w 0x17c4195800b005a 0x8c2b580110016 0xdc611805c8087 0x16c61185f880b7) (w 0x2dd457f405b806e 0x53c01780fd105a 0xbe24e800b08f6 0x12ec0d58d431b99))))) (q (q (q (q (w 0xaf202ec17f006e 0x16c017805d12ce 0xdc6aa80430002 0x269c2b580390022) (w 0x2dd4043402f8046 0x28c37440438022 0x5c4ea852f0d86 0x269c0bf801780d6)) (q (w 0x10c0c680371aaa 0xdc6aa89a70072 0xda017c023005e 0x19ec2f3803313de) (w 0x113439882928087 0xac24e847b014a 0xcc33d80430cee 0x2c011856b005e))) (q (q (w 0xb2011c0390022 0x2c03780371056 0x3840af807c8057 0x4c406384630152) (w 0x3e4024802b027e 0x1e94005811900de 0xb600580230022 0x292c0ad801f0425)) (q (w 0x1bc07c802b0262 0x44016800b006e 0x49c09140118046 0x212409881451496) (w 0x1c005806f01f2 0x4601180290022 0x4200fc2bb004d 0x29a008c00b08fe)))) (q (q (q (w 0x44ea89670446 0xae50888ea8047 0x40c01380e5076e 0x17c42c384a101ee) (w 0xb6008800b02fa 0x3941db802b0119 0x12840be802d0272 0x2c2f8858701ee)) (q (w 0x8644be402b8022 0x2c008807100f6 0x8841ee8324805b 0x29c4b388eb088a) (w 0x5f4046802d13aa 0xac2b780110016 0x8e09c8022805b 0x440ea8037005a))) (q (q (w 0x2fc273402b8056 0x394082808c805b 0x4e400081f113aa 0xdc05f817d005a) (w 0xbe008800b03aa 0x8c01cc00b0059 0x440ea8037005e 0x2e1a015c02b0047)) (q (w 0x9c1db817f00d2 0xac07b81d50206 0x161c247817d017e 0xbe00585f10022) (w 0xd5a021cdf50b21 0x7542c3848f005e 0xac008800b0be2 0xdc0be801e805f)))))) (q (q (q (q (q (w 0xbc4d3802b0016 0x2d6417c804e803f 0xbc00f81390002 0x17c407b81d5006e) (w 0xd5a00fc0110016 0x161c24781d5005a 0xb600585f10022 0x59200fc02b003e)) (q (w 0xfb40be8677017e 0x17c407b86050cde 0x4400f81d50016 0x7c00881d50ce2) (w 0x4e411c402b8072 0x7c33a849903aa 0x7540158d4f006e 0x3ac021401f8022))) (q (q (w 0x152a015c04d0be2 0x5f423f802b196a 0x17c407b806b000e 0xbe0058011003e) (w 0x143406780170135 0x1c1db803300d6 0x1ac01b822d017e 0x17c407b80070272)) (q (w 0x2c00881d5003e 0x2b44ea4017805e 0x143447580e512ce 0x6fc00e8d5502fe) (w 0xcc035850d006e 0xbc5ac813903aa 0x4400b801f000e 0x5c65a804e802f)))) (q (q (q (w 0xcc0358037005e 0x75400f85f101ee 0xb200bc00b0022 0x7c01980170046) (w 0x13a2008c01103aa 0x192c30c810f0906 0x5e008800b0336 0xdc200ecd5d014d)) (q (w 0x96200bc00b002e 0x243c2d9401f8e22 0x8e0768c1b01de 0xb604a8a5d02a1) (w 0x1943168caf1421 0x2c01380030ee6 0xe008807f1836 0x10cc316805f1381))) (q (q (w 0x1fc60d890f0242 0x13e2017c0010022 0x17c401d8035028a 0xbc31a40398016) (w 0x8c01c802f921e 0x306c0a1807f0006 0x14434f40038022 0x1eec08e40438cca)) (q (w 0x1ba41cd85dc8093 0xdb4335404d8c36 0x12402680bd1aba 0x4400580f1004e) (w 0x132013c0370086 0x9c000854b0036 0x40308003002e 0xdc00182af004e))))) (q (q (q (q (w 0x3492001c143002e 0x1140808023088a 0x9421987b30c02 0x1fc036812102b2) (w 0x6e3a980111836 0x1a842e5836502e9 0x11c02c40258d3a 0x82444e809f028a)) (q (w 0x2e409a82010142 0x502013c0110016 0x17c402c8055015e 0x12600580350022) (w 0x186c2ee86f106b9 0xee4611404d883e 0x1360268365009f 0x402681470ce1))) (q (q (w 0x1c440a18025004e 0xdc38c80170036 0x34dc38340278006 0x9401386770bb2) (w 0x5c01b80030036 0x8c00840038286 0xf2c44484148037 0x2c05c80f1049a)) (q (w 0x8e008807f1836 0x8c01c890f0091 0x8e008807f1836 0x96250815906c1) (w 0x11400d81ad0046 0x2c2f88c1b00fe 0x8e01b87190022 0xedc07a88eb0315)))) (q (q (q (w 0xc38c801101e2 0x381420b86c2804f 0x353c002813b0dc6 0xdc38c80270002) (w 0x11fc0018023055e 0x306c01740038016 0x306c00d81510022 0xc03f802d000e)) (q (w 0xfc0b840058022 0xd343a482af082e 0x1ac01680050062 0x60a001c0110006) (w 0xa40014005806a 0x373469b80a68007 0xdc0798042804f 0xb6001879716ea))) (q (q (w 0x1762017c00b0221 0x8ac3664031809e 0xe2021c7010e0e 0x1fc0918121016a) (w 0x34dc02140498022 0x4343e1404d806e 0x2dd42a28031009a 0x40168017006e)) (q (w 0x1e5c017804900be 0x1cfa017cc170006 0x8603f80450042 0x84011821b003d) (w 0x44005817d19b2 0x7e01b8003005e 0x6c0d6801d02c5 0xc010802f006e))))))) (q (q (q (q (q (w 0x9c0b1401b8022 0x840ee801b0e22 0xbc00f80370022 0x2e14131401b8006) (w 0x6a00ec0371aaa 0xfc153401b8052 0x52c0a680550096 0x29740ac80350282)) (q (w 0x4241388268803f 0x11b42eb402380e6 0x9e2ec87df0b9e 0x185c30a822b0c19) (w 0x9c017c06b025a 0xb45ba806b004f 0x5c31780dd006e 0xc36a801b0006))) (q (q (w 0xe44878004802f 0x1fc00585f11836 0xba002c0070022 0x8c4c380b502b6) (w 0x3364214821b06aa 0x17c0358011006e 0x42a016c0070092 0x10a013c06b004e)) (q (w 0x2d401183b9043e 0x124016802702b6 0x84019806b000e 0x6c00287110022) (w 0x19a010c0370006 0x1c00e80570276 0x14019806b0a1a 0x3554127801b002e)))) (q (q (q (w 0x1601b80030042 0x1fc0028797003d 0x4400585f10006 0x4fc09384b28007) (w 0x4543de803b008e 0x2c001806f016e 0x1e7404840038022 0x4400585f1058e)) (q (w 0x2c01e800300e2 0x1605f80030272 0x366200bc0e501f5 0x5fc4758dcd06ba) (w 0xdc6b38005076e 0x52403c80148037 0x17c43b987750082 0x4460d807f0016))) (q (q (w 0x2c015401d8006 0x36c475401f8006 0x400f875102fe 0xdc6b381d5003a) (w 0x17c407b8005076e 0x64200ec0030016 0x443ba87730076 0x353c00d4021803a)) (q (w 0x3dc0ea801d0042 0x6e001800b0be2 0x7c01c890f0029 0x1fc00585f11836) (w 0x157a003c0070022 0x5600880030482 0xdc6e680630389 0x3fc02185dc803b))))) (q (q (q (q (w 0x152c00a8017003a 0x1ac0198007055e 0x75401b8d670036 0x1e0148003000a) (w 0x14bc219850b0345 0x5240a6878d1746 0x1fc0ac808f0296 0x14003833714ba)) (q (w 0xc0ea8011006e 0x5b42978642800b 0x1d406b8b3701d6 0x44001815301a2) (w 0x41af801c800f 0x4e46cc8dcd03aa 0x2c00280070106 0x92000c0030022))) (q (q (w 0x17c400080e514ba 0x14041813900fe 0x600180110016 0x1dc4427800d03a1) (w 0x10940aa80b1093a 0x54c00380530002 0x2c2f88011000a 0x38c2c840018006)) (q (w 0x140a98b3701d6 0xc00585f10022 0x1d440008088800f 0x14c0ea800b0106) (w 0xc0088005000e 0x12c48682a28003 0x56401a8141028a 0x14c000842514ba)))) (q (q (q (w 0xc002807f000e 0x600585f10022 0x24000400385b2 0x1e16b8000800b) (w 0x2004c00f0001 0x954000400b8026 0x2ac09c8694801b 0x5740e586bd0952)) (q (w 0x19a4239879f09a6 0x14bc04b80770d7e 0x342d9852b0032 0xc00086af0d66) (w 0x140058009000e 0x1acc006833502fe 0x400580050012 0x14ac4e380e9006e))) (w 0x1acc24c800d02fe 0x370002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h87 h95 h108 h109 h111 h114 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1363 u155 155),Z2375,Z3942⟩,⟨Z398,Z1516,(R u117 Z2787 117),Z4052⟩,⟨(R Z695 u142 142),(R u98 Z1826 98),(R u63 Z3025 63),(R Z4156 u115 115)⟩,⟨(R u117 Z1058 117),Z2055,(R u63 Z3246 63),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1404,(R Z2460 u176 176),(R Z3982 u87 87)⟩,⟨Z491,Z1546,(R u127 (R u117 Z2846 117) 127),Z4075⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1922 34),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1154 u151 151),(R Z2116 u109 109),Z3328,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1439,(R Z2620 u179 179),Z4014⟩,⟨(R u79 Z550 79),Z1643,(R Z2911 u128 128),Z4103⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,(R u127 Z3163 127),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1229 u87 87),Z2211,Z3896,(R Z1229 u87 87)⟩⟩,⟨⟨Z306,Z1492,(R u117 Z2736 117),(R Z4033 u87 87)⟩,⟨(R Z615 u108 108),(R u98 Z1732 98),Z2978,(R Z4124 u109 109)⟩,⟨(R (R Z966 u87 87) u115 115),Z2025,(R Z3227 u128 128),(R (R Z966 u87 87) u115 115)⟩,⟨Z1277,(R Z2297 u173 173),Z3918,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,(R Z2379 u109 109),Z3946⟩,⟨(R Z404 u80 80),Z1530,Z2795,Z4056⟩,⟨Z707,(R u98 Z1838 98),(R u63 Z3035 63),Z4164⟩,⟨(R u82 Z1103 82),Z2060,(R u63 Z3265 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3988⟩,⟨(R Z510 u66 66),(R u63 Z1557 63),(R Z2881 u184 184),Z4080⟩,⟨Z789,(R u98 Z1942 98),(R (R Z3123 u108 108) u128 128),Z789⟩,⟨Z1187,(R u98 Z2152 98),Z3632,Z1187⟩⟩,⟨⟨(R u65 Z238 65),Z1446,Z2665,(R Z4019 u87 87)⟩,⟨(R u79 Z556 79),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2945,Z4110⟩,⟨(R u82 Z901 82),Z2003,(R Z3199 u190 190),(R u82 Z901 82)⟩,⟨(R Z1233 u87 87),(R (R Z2220 u108 108) u123 123),Z3902,(R Z1233 u87 87)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1496 u95 95),(R u117 Z2748 117),Z4037⟩,⟨Z628,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2997,(R Z4131 u109 109)⟩,⟨(R u82 Z999 82),Z2040,(R u63 Z3234 63),(R u82 Z999 82)⟩,⟨Z1286,Z2330,Z3924,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1389 u95 95) u123 123),(R u63 Z2390 63),(R Z3951 u109 109)⟩,⟨(R u65 Z443 65),Z1535,(R u63 Z2811 63),Z4063⟩,⟨(R Z719 u80 80),Z1867,Z3075,(R Z719 u80 80)⟩,⟨(R u82 Z1114 82),Z2076,(R u63 Z3269 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z187,Z1428,(R (R Z2538 u114 114) u115 115),Z3996⟩,⟨Z541,(R u63 Z1568 63),Z2897,Z4086⟩,⟨Z793,(R u98 Z1949 98),(R u63 Z3128 63),Z793⟩,⟨Z1202,Z2170,Z3661,Z1202⟩⟩,⟨⟨Z275,(R Z1470 u157 157),Z2693,(R Z4023 u87 87)⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z2958,(R Z4114 u109 109)⟩,⟨(R u82 Z907 82),(R Z2009 u111 111),Z3212,(R u82 Z907 82)⟩,⟨Z1248,Z2228,Z3907,Z1248⟩⟩,⟨⟨(R u79 Z344 79),Z1500,(R u117 Z2752 117),Z4041⟩,⟨(R u79 Z647 79),Z1777,Z3007,Z4138⟩,⟨(R u82 Z1009 82),Z2044,(R u63 Z3238 63),(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),Z2341,Z3929,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1393 u95 95) u123 123),Z2435,Z3958⟩,⟨(R u65 Z450 65),Z1540,(R u63 Z2824 63),Z4068⟩,⟨(R u79 Z761 79),(R u117 Z1894 117),(R Z3093 u188 188),(R u79 Z761 79)⟩,⟨(R u82 Z1121 82),Z2100,(R u63 Z3273 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1433,Z2604,Z4009⟩,⟨(R u79 Z545 79),(R Z1628 u160 160),(R Z2906 u128 128),Z4098⟩,⟨Z797,(R Z1982 u167 167),(R u127 Z3151 127),Z797⟩,⟨Z1225,(R Z2192 u171 171),Z3813,Z1225⟩⟩,⟨⟨Z289,Z1480,(R u117 Z2729 117),(R (R Z4028 u87 87) u115 115)⟩,⟨Z599,(R u98 (R u65 Z1695 65) 98),Z2963,Z4120⟩,⟨Z922,Z2018,Z3223,Z922⟩,⟨Z1267,Z2235,Z3914,Z1267⟩⟩,⟨⟨Z385,Z1509,(R Z2778 u53 53),Z4047⟩,⟨(R u79 Z658 79),(R Z1795 u115 115),(R Z3017 u114 114),Z4147⟩,⟨Z1023,Z2051,(R u63 Z3242 63),Z1023⟩,⟨(R u82 Z1329 82),Z2369,Z3936,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1364 u155 155),(R Z2376 u109 109),(R Z3943 u87 87)⟩,⟨(R Z400 u80 80),Z1527,(R u117 Z2788 117),Z4053⟩,⟨Z703,(R u98 Z1828 98),(R u63 Z3029 63),(R Z4157 u115 115)⟩,⟨(R u117 Z1069 117),Z2056,(R (R u63 Z3247 63) u191 191),(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3983⟩,⟨Z497,Z1547,Z2859,Z4076⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1155 u151 151),Z2117,Z3488,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1441,Z2647,Z4016⟩,⟨(R u79 Z551 79),(R (R Z1653 u80 80) u95 95),Z2912,(R Z4104 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1990,(R u127 (R u117 Z3165 117) 127),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1230 u87 87),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3899,(R Z1230 u87 87)⟩⟩,⟨⟨Z310,Z1493,(R u117 Z2739 117),Z4034⟩,⟨(R (R Z616 u80 80) u108 108),(R u98 Z1735 98),Z2992,(R (R Z4127 u109 109) u115 115)⟩,⟨Z970,Z2028,(R Z3229 u128 128),Z970⟩,⟨Z1280,(R Z2299 u173 173),Z3921,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,(R Z2380 u109 109),Z3948⟩,⟨(R Z405 u80 80),Z1532,Z2799,(R Z4059 u115 115)⟩,⟨Z715,(R u98 Z1841 98),(R u63 Z3036 63),Z4165⟩,⟨(R u82 Z1107 82),Z2063,(R u63 Z3266 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z172,Z1425,Z2488,Z3992⟩,⟨Z512,(R u63 Z1560 63),(R Z2883 u184 184),Z4081⟩,⟨Z790,(R u98 Z1943 98),Z3124,Z790⟩,⟨Z1190,(R u98 Z2160 98),Z3635,Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1447,Z2690,(R Z4020 u87 87)⟩,⟨(R u79 Z557 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2946,Z4111⟩,⟨(R u82 Z902 82),(R Z2005 u111 111),(R Z3200 u190 190),(R u82 Z902 82)⟩,⟨Z1235,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3903,Z1235⟩⟩,⟨⟨Z333,(R Z1497 u95 95),(R u117 Z2749 117),Z4038⟩,⟨Z637,Z1746,Z2998,(R Z4132 u109 109)⟩,⟨(R u82 Z1000 82),Z2041,(R u63 Z3235 63),(R u82 Z1000 82)⟩,⟨Z1288,Z2332,Z3925,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1390 u95 95) u123 123),(R u63 Z2394 63),Z3952⟩,⟨(R u65 Z446 65),Z1536,(R u63 Z2814 63),Z4064⟩,⟨(R Z720 u80 80),(R Z1875 u53 53),Z3079,(R Z720 u80 80)⟩,⟨(R u82 Z1115 82),Z2077,(R u63 Z3270 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1429,(R u34 (R u18 Z2551 18) 34),(R Z3998 u109 109)⟩,⟨Z542,(R u63 Z1571 63),Z2898,(R Z4092 u115 115)⟩,⟨Z794,(R u98 Z1950 98),(R u63 Z3136 63),Z794⟩,⟨Z1222,Z2173,Z3756,Z1222⟩⟩,⟨⟨Z277,(R Z1471 u157 157),(R (R Z2696 u114 114) u115 115),(R (R Z4024 u87 87) u109 109)⟩,⟨Z572,(R u98 (R u65 Z1689 65) 98),(R Z2959 u123 123),Z4115⟩,⟨(R u82 Z910 82),(R Z2010 u111 111),Z3220,(R u82 Z910 82)⟩,⟨Z1262,Z2229,(R Z3908 u109 109),Z1262⟩⟩,⟨⟨(R Z349 u87 87),Z1503,Z2753,Z4042⟩,⟨Z650,Z1779,(R Z3013 u114 114),Z4139⟩,⟨(R u82 Z1010 82),Z2045,(R u63 Z3239 63),(R u82 Z1010 82)⟩,⟨(R u82 Z1323 82),Z2345,(R Z3930 u109 109),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1394,(R Z2456 u176 176),Z3959⟩,⟨(R u65 Z452 65),Z1541,(R u63 Z2826 63),(R Z4069 u109 109)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1900 u109 109),(R Z3094 u188 188),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1126,Z2106,(R u63 Z3274 63),Z1126⟩⟩,⟨⟨(R u65 Z225 65),Z1436,(R Z2615 u179 179),Z4010⟩,⟨Z546,(R Z1629 u160 160),(R Z2907 u128 128),Z4099⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u167 167),(R u127 (R u117 Z3152 117) 127),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1226,(R Z2193 u171 171),Z3854,Z1226⟩⟩,⟨⟨(R Z296 u66 66),Z1481,(R u117 Z2730 117),(R Z4030 u87 87)⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2964 u123 123),Z4121⟩,⟨Z934,Z2019,(R Z3224 u128 128),Z934⟩,⟨Z1268,Z2240,Z3915,Z1268⟩⟩,⟨⟨Z386,Z1510,(R u117 Z2781 117),Z4048⟩,⟨(R Z669 u109 109),(R Z1796 u115 115),(R u63 Z3019 63),Z4149⟩,⟨Z1025,Z2052,(R u63 Z3243 63),Z1025⟩,⟨(R u82 Z1331 82),Z2370,Z3937,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1366 u155 155),(R Z2377 u109 109),Z3944⟩,⟨(R Z401 u80 80),Z1528,Z2793,Z4054⟩,⟨Z704,(R u98 Z1829 98),(R u63 Z3030 63),Z4162⟩,⟨(R Z1070 u87 87),Z2057,(R u127 Z3254 127),(R Z1070 u87 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1421,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3984⟩,⟨Z498,Z1551,Z2869,Z4077⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1936 98),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1182,(R u98 Z2148 98),Z3491,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1442,Z2652,(R Z4017 u87 87)⟩,⟨Z554,(R (R Z1654 u95 95) u128 128),(R Z2934 u185 185),Z4105⟩,⟨(R u82 (R u65 Z866 65) 82),Z1991,Z3177,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1231 u87 87),(R (R Z2218 u108 108) u111 111),(R Z3900 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1494 u95 95),(R u117 Z2745 117),Z4035⟩,⟨(R (R Z617 u80 80) u108 108),(R u98 Z1736 98),Z2994,(R Z4129 u109 109)⟩,⟨(R u82 Z997 82),Z2031,(R u63 Z3232 63),(R u82 Z997 82)⟩,⟨Z1282,(R Z2300 u173 173),(R Z3922 u87 87),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1381,(R u63 Z2385 63),Z3949⟩,⟨(R u65 Z434 65),Z1533,(R Z2805 u114 114),Z4061⟩,⟨Z716,Z1852,(R u63 Z3037 63),Z4166⟩,⟨(R u82 Z1109 82),Z2064,(R u63 Z3267 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z175,Z1426,(R Z2511 u53 53),Z3994⟩,⟨Z522,(R u63 Z1562 63),(R Z2884 u184 184),Z4082⟩,⟨Z791,(R u98 Z1944 98),(R u63 Z3125 63),Z791⟩,⟨Z1191,(R u98 Z2161 98),Z3639,Z1191⟩⟩,⟨⟨Z249,Z1452,Z2691,(R Z4021 u87 87)⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),Z2947,Z4112⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R Z3201 u190 190),(R u82 Z903 82)⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3905,Z1236⟩⟩,⟨⟨(R u79 Z335 79),Z1498,(R u117 Z2750 117),Z4039⟩,⟨(R u79 Z645 79),Z1752,Z3003,(R Z4135 u115 115)⟩,⟨(R u82 Z1007 82),Z2042,(R u63 Z3236 63),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),Z2333,Z3927,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1391 u123 123),(R u63 Z2396 63),(R Z3955 u115 115)⟩,⟨(R u65 Z447 65),Z1538,(R u63 Z2815 63),Z4066⟩,⟨(R Z721 u80 80),(R u117 Z1881 117),Z3091,(R Z721 u80 80)⟩,⟨(R u82 Z1119 82),Z2093,(R u63 Z3271 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1430,(R u34 (R u18 Z2557 18) 34),Z4000⟩,⟨(R u79 Z543 79),Z1606,Z2901,Z4095⟩,⟨Z795,Z1955,(R u63 Z3137 63),Z795⟩,⟨Z1223,Z2183,Z3773,Z1223⟩⟩,⟨⟨Z281,Z1478,(R (R Z2697 u114 114) u115 115),(R Z4025 u87 87)⟩,⟨Z584,(R u98 (R u65 Z1692 65) 98),(R Z2960 u123 123),Z4116⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2011,Z3221,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1264,Z2230,Z3909,Z1264⟩⟩,⟨⟨Z353,Z1504,Z2767,(R Z4044 u115 115)⟩,⟨Z652,Z1781,(R Z3015 u114 114),Z4140⟩,⟨(R u82 Z1011 82),Z2046,(R u63 Z3240 63),(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),Z2367,Z3931,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1400,(R Z2458 u176 176),Z3960⟩,⟨Z486,Z1542,(R u127 (R u117 Z2834 117) 127),Z4070⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1905,(R Z3096 u188 188),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R Z1151 u151 151),(R Z2112 u109 109),Z3317,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1437,(R Z2616 u179 179),Z4011⟩,⟨Z547,(R Z1630 u160 160),(R Z2909 u128 128),Z4100⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u167 167),(R u127 Z3154 127),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1227,(R Z2195 u171 171),Z3866,Z1227⟩⟩,⟨⟨(R Z298 u66 66),Z1483,(R u117 Z2732 117),(R Z4031 u87 87)⟩,⟨(R (R Z613 u80 80) u108 108),(R u98 Z1730 98),Z2965,Z4122⟩,⟨Z935,Z2020,(R Z3225 u128 128),Z935⟩,⟨Z1273,Z2242,Z3916,Z1273⟩⟩,⟨⟨Z389,Z1512,(R u117 Z2782 117),Z4049⟩,⟨Z671,Z1799,(R u63 Z3023 63),(R Z4154 u115 115)⟩,⟨Z1037,Z2053,(R u63 Z3244 63),Z1037⟩,⟨(R u82 Z1332 82),Z2371,Z3938,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1367 u155 155),(R Z2378 u109 109),Z3945⟩,⟨(R Z403 u80 80),Z1529,Z2794,(R Z4055 u109 109)⟩,⟨Z705,(R u98 Z1837 98),(R u63 Z3031 63),Z4163⟩,⟨(R u18 Z1089 18),Z2058,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1423,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3986⟩,⟨(R Z509 u66 66),Z1552,(R Z2880 u184 184),Z4078⟩,⟨Z788,(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z788⟩,⟨Z1184,(R u98 Z2151 98),Z3496,Z1184⟩⟩,⟨⟨(R u65 Z237 65),Z1444,Z2664,(R Z4018 u87 87)⟩,⟨(R u79 Z555 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2935 u185 185),(R Z4108 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1994,(R Z3198 u190 190),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1232 u87 87),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3901,(R Z1232 u87 87)⟩⟩,⟨⟨Z330,(R Z1495 u95 95),(R u117 Z2747 117),Z4036⟩,⟨Z618,(R u98 Z1739 98),Z2995,(R Z4130 u109 109)⟩,⟨(R u82 Z998 82),Z2039,(R u63 Z3233 63),(R u82 Z998 82)⟩,⟨Z1285,Z2329,Z3923,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1388 u95 95),(R u63 Z2388 63),Z3950⟩,⟨(R u65 Z437 65),Z1534,Z2806,Z4062⟩,⟨(R Z718 u80 80),Z1854,Z3071,Z4167⟩,⟨(R u82 Z1113 82),Z2065,(R u63 Z3268 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z185,Z1427,(R Z2513 u53 53),Z3995⟩,⟨(R u79 Z539 79),(R u63 Z1566 63),Z2891,(R Z4084 u109 109)⟩,⟨Z792,(R u98 Z1948 98),(R u63 Z3127 63),Z792⟩,⟨Z1192,(R Z2166 u108 108),Z3641,Z1192⟩⟩,⟨⟨Z261,(R Z1469 u157 157),Z2692,(R Z4022 u87 87)⟩,⟨Z562,(R u34 (R u1 Z1668 1) 34),Z2948,Z4113⟩,⟨(R u82 Z906 82),(R Z2008 u111 111),Z3209,(R u82 Z906 82)⟩,⟨Z1247,Z2224,Z3906,Z1247⟩⟩,⟨⟨(R u79 Z341 79),(R Z1499 u95 95),(R u117 Z2751 117),(R Z4040 u109 109)⟩,⟨(R u79 Z646 79),Z1763,Z3004,Z4137⟩,⟨(R u82 Z1008 82),Z2043,(R u63 Z3237 63),(R u82 Z1008 82)⟩,⟨(R u82 Z1319 82),Z2339,Z3928,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1392 u95 95) u123 123),(R u63 Z2399 63),Z3957⟩,⟨(R u65 Z449 65),Z1539,(R u63 Z2823 63),Z4067⟩,⟨(R Z723 u80 80),Z1882,(R Z3092 u188 188),(R Z723 u80 80)⟩,⟨(R u82 Z1120 82),Z2094,(R u63 Z3272 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1432,Z2603,(R Z4006 u115 115)⟩,⟨(R u79 Z544 79),Z1607,Z2904,Z4096⟩,⟨Z796,Z1958,(R u63 Z3140 63),Z796⟩,⟨Z1224,(R Z2191 u171 171),Z3774,Z1224⟩⟩,⟨⟨Z287,Z1479,(R u117 Z2727 117),(R Z4026 u87 87)⟩,⟨Z594,(R u98 (R u65 Z1694 65) 98),(R Z2961 u123 123),(R Z4118 u115 115)⟩,⟨Z917,Z2016,Z3222,Z917⟩,⟨Z1265,Z2233,(R Z3912 u115 115),Z1265⟩⟩,⟨⟨Z382,Z1507,Z2768,Z4046⟩,⟨(R u79 Z656 79),Z1790,(R Z3016 u114 114),Z4145⟩,⟨(R u82 Z1012 82),Z2047,(R u63 Z3241 63),(R u82 Z1012 82)⟩,⟨(R u82 Z1328 82),Z2368,(R Z3934 u115 115),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1401,(R Z2459 u176 176),(R Z3981 u87 87)⟩,⟨Z489,Z1545,(R u127 Z2840 127),(R Z4073 u115 115)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1911 34),Z3112,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1153 u151 151),(R Z2115 u109 109),Z3325,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z227 65),Z1438,(R Z2619 u179 179),Z4012⟩,⟨Z548,(R Z1631 u160 160),(R Z2910 u128 128),Z4102⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,(R u127 (R u117 Z3161 117) 127),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1228,(R Z2196 u171 171),Z3895,Z1228⟩⟩,⟨⟨Z300,Z1490,(R u117 Z2733 117),(R Z4032 u87 87)⟩,⟨(R (R Z614 u80 80) u108 108),(R u98 Z1731 98),Z2966,Z4123⟩,⟨Z951,Z2021,(R Z3226 u128 128),Z951⟩,⟨Z1274,Z2282,Z3917,Z1274⟩⟩,⟨⟨Z391,Z1514,(R u117 Z2783 117),Z4050⟩,⟨Z674,(R u34 Z1802 34),(R u63 Z3024 63),(R Z4155 u115 115)⟩,⟨Z1057,Z2054,(R u63 Z3245 63),Z1057⟩,⟨Z1341,Z2374,Z3939,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
