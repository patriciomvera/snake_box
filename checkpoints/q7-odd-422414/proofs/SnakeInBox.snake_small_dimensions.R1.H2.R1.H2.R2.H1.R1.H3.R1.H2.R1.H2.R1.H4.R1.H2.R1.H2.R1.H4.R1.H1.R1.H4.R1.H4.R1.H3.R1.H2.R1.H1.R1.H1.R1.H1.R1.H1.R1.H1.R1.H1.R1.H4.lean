import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2577926 : Store4 := (node (node (node (node (node (lf 155655) (lf 797232803100295312) (lf 14832803997) (lf 12214255646)) (node (lf 2951695242168969052172) (lf 103916399648923) (lf 15906726115) (lf 105565599039546)) (node (lf 121508719763613) (lf 1679561) (lf 136905574121688) (lf 16241279077)) (node (lf 11879653543) (lf 12396716465226540220488) (lf 3285391) (lf 11879653543))) (node (node (lf 13355786375) (lf 133603213598867) (lf 106994141352965631956762658) (lf 12215148598)) (node (lf 14161207443) (lf 35738221912093) (lf 1695919) (lf 12885729344)) (node (lf 35736342732817) (lf 7047028807) (lf 8658067521) (lf 16643981424)) (node (lf 129204227498123) (lf 1744981) (lf 105562780467216) (lf 129204227498123))) (node (node (lf 9597722763) (lf 65424767508531) (lf 65427989127207) (lf 16241279011)) (node (lf 12282175639) (lf 4362592303) (lf 134156727894226) (lf 15705071722)) (node (lf 811043) (lf 50033081278475) (lf 3260709) (lf 811043)) (node (lf 15906349229) (lf 14564253847) (lf 102264782405656) (lf 15906349229))) (node (node (lf 43432789811215) (lf 31339772715033) (lf 66528037642281) (lf 133052584837166)) (node (lf 50029859676187) (lf 12953551008) (lf 8121147447) (lf 136353267253326)) (node (lf 56628003282983) (lf 14832738445) (lf 3162443) (lf 56628003282983)) (node (lf 35737416622121) (lf 16711884953) (lf 95667980976156) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 32439284441139) (lf 6376087583) (lf 1597470)) (node (lf 7674638256168252850316) (lf 103366643826842) (lf 68727060930667) (lf 12482986042)) (node (lf 8117414155484147122316) (lf 1630279) (lf 576529479565541436) (lf 1015909)) (node (lf 15637815465) (lf 14027432081) (lf 3277175) (lf 15637815465))) (node (node (lf 13355901063) (lf 1482805) (lf 8929278099347788546210) (lf 12886237248)) (node (lf 29139004497941) (lf 68723570745373) (lf 576522881958805552) (lf 12885819456)) (node (lf 10805813401) (lf 14027399367) (lf 14167680481138641338432) (lf 16644014200)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 126453501706256) (lf 8633859947400709554314))) (node (node (lf 11476787339) (lf 4353710855362368126998) (lf 531481937547149350) (lf 1335420)) (node (lf 1253401) (lf 4228341791) (lf 2007157) (lf 16241942642)) (node (lf 1859747) (lf 113813212455051) (lf 3211559) (lf 1859747)) (node (lf 279249568330498062) (lf 14497136790) (lf 113259898847256) (lf 279249568330498062))) (node (node (lf 96216999387275) (lf 66524816023605) (lf 136904835915945) (lf 105565330604086)) (node (lf 50031738740763) (lf 614467) (lf 13798705064518622167094) (lf 15435874394)) (node (lf 88859811120682653817520134) (lf 423382350740144142) (lf 3211601) (lf 88859811120682653817520134)) (node (lf 62126769446959) (lf 14564270233) (lf 13087506460) (lf 62126769446959)))) (node (node (node (lf 1335435) (lf 92487031319405306755432466) (lf 14832771233) (lf 15435874334)) (node (lf 5570224147) (lf 35738222026805) (lf 68727060930605) (lf 128655343566906)) (node (lf 18144022470681) (lf 15503794375) (lf 1056863) (lf 133056342933606)) (node (lf 58827026571307) (lf 63228026200147) (lf 3309953) (lf 58827026571307))) (node (node (lf 40133852274697) (lf 7852204085) (lf 958565) (lf 737315)) (node (lf 954862087519248530) (lf 103916399665309) (lf 64329148424243) (lf 13825065027)) (node (lf 106113677861009) (lf 14564335817) (lf 3293443) (lf 106113677861009)) (node (lf 7315234859) (lf 14832836821) (lf 136349106503696) (lf 7315234859))) (node (node (lf 7453250302387237781643) (lf 12282380454) (lf 15638257831) (lf 11677491246)) (node (lf 720660063086346376) (lf 1581121) (lf 112434676557187076642734132) (lf 1597564)) (node (lf 1482921) (lf 7315529805) (lf 3277107) (lf 1482921)) (node (lf 11879702699) (lf 1777877) (lf 126454038577176) (lf 11879702699))) (node (node (lf 113811198697611) (lf 66524816023577) (lf 59930565173323) (lf 12214550582)) (node (lf 85772310036618) (lf 1663171) (lf 4722911483303528562776) (lf 16643981402)) (node (lf 100617059360903) (lf 14027448519) (lf 3277145) (lf 100617059360903)) (node (lf 62125695639569) (lf 423388948615282714) (lf 126454307012636) (lf 62125695639569)))) (node (node (node (lf 873787397950750854) (lf 133603213615283) (lf 14497218720) (lf 16643981342)) (node (lf 10134659219) (lf 68723570860085) (lf 1925327) (lf 12885450816)) (node (lf 35736342749209) (lf 15503777927) (lf 778303) (lf 133056611369066)) (node (lf 90068884478223274941366282) (lf 14295916691) (lf 10939924496) (lf 90068884478223274941366282))) (node (node (lf 1138699) (lf 16443154611) (lf 2007269) (lf 15704342563)) (node (lf 100615582834835) (lf 851282596235411612) (lf 531487984525656114) (lf 1876163)) (node (lf 864779649611399312) (lf 15638012041) (lf 3244315) (lf 864779649611399312)) (node (lf 11879686315) (lf 16443416725) (lf 10200834072) (lf 11879686315))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 1044962122311188646) (lf 15369355310)) (node (lf 972865490711117960) (lf 4722659250934043246624) (lf 1103514964915290292) (lf 126457662455886)) (node (lf 1876149) (lf 14832771277) (lf 3195205) (lf 1876149)) (node (lf 792729753094504590) (lf 2040025) (lf 136349643374616) (lf 792729753094504590))) (node (node (lf 927837190414786694) (lf 279256166205636634) (lf 59380809351242) (lf 12214730806)) (node (lf 3394471143134332141580) (lf 11953940565911115726914) (lf 136905574121688) (lf 15704342629)) (node (lf 3288670247) (lf 62127843434569) (lf 3309923) (lf 3288670247)) (node (lf 97318524493969) (lf 51133398294557) (lf 136349911810076) (lf 97318524493969))))) (node (node (node (node (lf 155659) (lf 864788446912544912) (lf 14832738461) (lf 12482723870)) (node (lf 114910844559497) (lf 103916399583387) (lf 15772442795) (lf 12482797626)) (node (lf 121508719730837) (lf 1745097) (lf 68727329366077) (lf 16242221170)) (node (lf 11342766217) (lf 14027448525) (lf 3342709) (lf 11342766217))) (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 106994141370980030466244642) (lf 12482723875)) (node (lf 12013756563) (lf 68723839311917) (lf 128658297176238) (lf 15369502784)) (node (lf 35736342700049) (lf 5973352521) (lf 8658034801) (lf 1015920)) (node (lf 102816082649227) (lf 5973385299) (lf 13087408144) (lf 102816082649227))) (node (node (lf 11476770955) (lf 65424767508519) (lf 65427854647335) (lf 16241680498)) (node (lf 12282159251) (lf 4362592287) (lf 134156727894194) (lf 917571)) (node (lf 1368227) (lf 58829979607051) (lf 3309861) (lf 1368227)) (node (lf 8707709976289488486540) (lf 14161600663) (lf 105563317338136) (lf 8707709976289488486540))) (node (node (lf 43433863553039) (lf 66524279136297) (lf 108807751456828358694338600) (lf 136351119769646)) (node (lf 50031738724379) (lf 106115489988768) (lf 7986896999) (lf 13825441870)) (node (lf 56628540153895) (lf 1695823) (lf 3244363) (lf 56628540153895)) (node (lf 26941189333009) (lf 16711885013) (lf 100066027552796) (lf 26941189333009)))) (node (node (node (lf 1335431) (lf 32439284424723) (lf 6375989279) (lf 13825064990)) (node (lf 7674638256168252833928) (lf 103366643761306) (lf 62129722712141) (lf 12483076154)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 576529479028670524) (lf 1876092)) (node (lf 15637749897) (lf 14027399313) (lf 3342711) (lf 15637749897))) (node (node (lf 13356032135) (lf 3825639475) (lf 827491) (lf 1597603)) (node (lf 46731190542357) (lf 106115557187765) (lf 576522881690370096) (lf 133053792796736)) (node (lf 106113677893777) (lf 14564270279) (lf 3162371) (lf 106113677893777)) (node (lf 8633913991695749628042) (lf 14832804051) (lf 128652524994576) (lf 8633913991695749628042))) (node (node (lf 11476885643) (lf 4353710855362368028694) (lf 531481387455791142) (lf 100067235512366)) (node (lf 3246771085906328846344) (lf 4228309039) (lf 68727597867123) (lf 16643981379)) (node (lf 10773348927599370633250) (lf 1053954476615417994) (lf 3162411) (lf 10773348927599370633250)) (node (lf 279249568330465294) (lf 14094483606) (lf 10201284632) (lf 279249568330465294))) (node (node (lf 113809185431691) (lf 66524279119897) (lf 136904835670185) (lf 12214362166)) (node (lf 85231410240267290920763402) (lf 680003) (lf 2039929) (lf 15704342618)) (node (lf 100617059377319) (lf 423382350740111374) (lf 3162451) (lf 100617059377319)) (node (lf 62125695688721) (lf 16711884953) (lf 113260167282716) (lf 62125695688721)))) (node (node (node (lf 1597579) (lf 102816619602099) (lf 14765719760) (lf 15704342558)) (node (lf 3422773267) (lf 35738222026797) (lf 110016382146554406048989228) (lf 12483166266)) (node (lf 18144022470673) (lf 13490512007) (lf 1056831) (lf 136354877866086)) (node (lf 58827831877675) (lf 63228026183699) (lf 83572547584016) (lf 58827831877675))) (node (node (lf 84122371432583) (lf 7852236853) (lf 1876195) (lf 1335386)) (node (lf 1237015) (lf 103916399599773) (lf 65428660183091) (lf 13826023502)) (node (lf 10805780625) (lf 15638077641) (lf 3326211) (lf 10805780625)) (node (lf 4094042157) (lf 16443449557) (lf 9664692240) (lf 4094042157))) (node (node (lf 1155085) (lf 12282380438) (lf 128108608413863) (lf 13087653934)) (node (lf 972865490711134356) (lf 4722659250934311747632) (lf 136905641320661) (lf 13825163342)) (node (lf 1876137) (lf 7315496973) (lf 3211577) (lf 1876137)) (node (lf 11879702695) (lf 16711885013) (lf 128653061865496) (lf 11879702695))) (node (node (lf 113811198697607) (lf 94300641405253634983526424) (lf 59930565173291) (lf 15369420854)) (node (lf 1286173) (lf 1728707) (lf 4722911483303528562744) (lf 1015898)) (node (lf 127005875364007) (lf 936862535504150670) (lf 3318163) (lf 127005875364007)) (node (lf 62126769446929) (lf 423388948615217178) (lf 128653330300956) (lf 62126769446929)))) (node (node (node (lf 2617368583) (lf 102816619585683) (lf 120960776274080) (lf 1015838)) (node (lf 12013707411) (lf 33539064438813) (lf 1925295) (lf 13087801408)) (node (lf 35736342749201) (lf 8486430125394151096454) (lf 70376663793726) (lf 136355146301546)) (node (lf 90068884532266470469812234) (lf 133604958691475) (lf 95667175669776) (lf 90068884532266470469812234))) (node (node (lf 5033287691) (lf 16443220149) (lf 1892455) (lf 15704809578)) (node (lf 10268893331) (lf 864795044384964764) (lf 134706483716307) (lf 15435874371)) (node (lf 319523) (lf 1663051) (lf 3178789) (lf 319523)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 10939990040) (lf 12684992683))) (node (node (lf 112710479093899) (lf 31339772813337) (lf 1908841) (lf 126455514972206)) (node (lf 1269787) (lf 106115557105825) (lf 1117027413064843444) (lf 128656685744206)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3260741) (lf 1026919682631073954)) (node (lf 1450033) (lf 1777817) (lf 10201563160) (lf 1450033))) (node (node (lf 1187857) (lf 279256166205571098) (lf 59380809351210) (lf 133053121708086)) (node (lf 103914654638235) (lf 1646787) (lf 16712106216) (lf 15705350250)) (node (lf 3825541159) (lf 44535523123217) (lf 3342691) (lf 3825541159)) (node (lf 106114751783057) (lf 51133398229021) (lf 10469998620) (lf 106114751783057))))) (node (node (node (node (lf 9518817198302440800262) (lf 864788446912512144) (lf 121510263619740) (lf 12885426206)) (node (lf 7674566190327676371080) (lf 102816351084699) (lf 1062978719843958954) (lf 13087752250)) (node (lf 8117288054694580748428) (lf 1745101) (lf 576529479565672540) (lf 16643981413)) (node (lf 15637749927) (lf 14027448521) (lf 3162487) (lf 15637749927))) (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 8634112179769926238370) (lf 12483584058)) (node (lf 14161436819) (lf 68723839311901) (lf 576522881959002192) (lf 126456722931776)) (node (lf 88521223381137) (lf 7047094345) (lf 8658034753) (lf 136355683172466)) (node (lf 129205167055019) (lf 6241820755) (lf 113259361976336) (lf 129205167055019))) (node (node (lf 13624254603) (lf 65424633258023) (lf 531481937547378758) (lf 16643981347)) (node (lf 12282159239) (lf 4228341815) (lf 134156727763122) (lf 1597552)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 3326245) (lf 1400995)) (node (lf 1433647) (lf 14497235142) (lf 10201096216) (lf 1433647))) (node (node (lf 43432789794823) (lf 66524279136281) (lf 108807751488355205353373736) (lf 11677958190)) (node (lf 50029859659795) (lf 12953452704) (lf 7986896951) (lf 827482)) (node (lf 30239724199943) (lf 44535523139655) (lf 3293515) (lf 30239724199943)) (node (lf 62125695688745) (lf 14564368537) (lf 102265050841116) (lf 62125695688745)))) (node (node (node (lf 1597575) (lf 63225878470707) (lf 14832836817) (lf 737310)) (node (lf 1204243) (lf 102816283967642) (lf 68726792478765) (lf 15369453626)) (node (lf 17044242358287) (lf 56630151012359) (lf 563013732344234044) (lf 128658296356966)) (node (lf 1044931881915957384) (lf 941365585509941392) (lf 3187075) (lf 1044931881915957384))) (node (node (lf 13745036271623) (lf 4094074931) (lf 860261) (lf 13825064995)) (node (lf 86321931657363) (lf 106115557187757) (lf 1990771) (lf 136352327729216)) (node (lf 10805813393) (lf 15638012103) (lf 3227907) (lf 10805813393)) (node (lf 3288703019) (lf 16443416787) (lf 9664593936) (lf 3288703019))) (node (node (lf 13624369291) (lf 4353710854812276670486) (lf 128108608643271) (lf 102266258800686)) (node (lf 3246879176145877778452) (lf 4228309023) (lf 68727597867093) (lf 16644595832)) (node (lf 1482915) (lf 1679437) (lf 3244331) (lf 1482915)) (node (lf 279249018239107086) (lf 1777753) (lf 10201374744) (lf 279249018239107086))) (node (node (lf 113809185431687) (lf 35737953443865) (lf 1049465172316979368) (lf 13087719478)) (node (lf 102814874558611) (lf 811075) (lf 66528440393833) (lf 917594)) (node (lf 100616656707719) (lf 423381800648753166) (lf 3227987) (lf 100616656707719)) (node (lf 62126769446957) (lf 136903761928345) (lf 10469720092) (lf 62126769446957)))) (node (node (node (lf 1335443) (lf 100617462112403) (lf 14765719712) (lf 917534)) (node (lf 5570453523) (lf 35738222026781) (lf 130307833233612) (lf 136351925076026)) (node (lf 35736342749213) (lf 15503843527) (lf 974943) (lf 15436054630)) (node (lf 58827831894059) (lf 12470512450370236071954) (lf 85771570872336) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 12685058227) (lf 1908965) (lf 15435874339)) (node (lf 17044108140551) (lf 106115557138589) (lf 531488535422451794) (lf 737347)) (node (lf 12953329817) (lf 14027399305) (lf 3350935) (lf 12953329817)) (node (lf 7315267629) (lf 16443482325) (lf 85772107743256) (lf 7315267629))) (node (node (lf 24740957921293) (lf 100617260679318) (lf 15504007367) (lf 113261375242286)) (node (lf 972861642219094152) (lf 4722659250934311747616) (lf 136905641320629) (lf 13825253454)) (node (lf 1482925) (lf 14027432139) (lf 3350935) (lf 1482925)) (node (lf 11745452199) (lf 14564368537) (lf 10201464856) (lf 11745452199))) (node (node (lf 783705509597364358) (lf 1531963) (lf 59930564976683) (lf 126456051843126)) (node (lf 2213753419977885646860) (lf 1859779) (lf 4722911483302723125304) (lf 15435874405)) (node (lf 127005875298439) (lf 1712209) (lf 3162467) (lf 127005875298439)) (node (lf 106114751783085) (lf 423388398255423514) (lf 10469900316) (lf 106114751783085)))) (node (node (node (lf 2582715319200744800263) (lf 133603213631667) (lf 1859683) (lf 11677319203)) (node (lf 10403111059) (lf 68723570860061) (lf 1892559) (lf 113262583201856)) (node (lf 18143888220177) (lf 1646665) (lf 8658067577) (lf 15704490090)) (node (lf 102816082665643) (lf 16309182611) (lf 100065222246416) (lf 102816082665643))) (node (node (lf 5033385995) (lf 1499191) (lf 65427989127267) (lf 917539)) (node (lf 100615582834823) (lf 4362592315) (lf 134706483585203) (lf 15436636262)) (node (lf 352291) (lf 50033081294923) (lf 3195173) (lf 352291)) (node (lf 12685025453) (lf 14564352199) (lf 95667712540696) (lf 12685025453))) (node (node (lf 1171471) (lf 35737953558553) (lf 66528037642343) (lf 128654538260526)) (node (lf 17044376608787) (lf 106115489988768) (lf 8121147507) (lf 13825343566)) (node (lf 1368103) (lf 14027432077) (lf 3293509) (lf 1368103)) (node (lf 35737416622125) (lf 16711885001) (lf 10469228572) (lf 35737416622125))) (node (node (lf 44531361882121) (lf 279255615845777434) (lf 59380809154602) (lf 136351656640566)) (node (lf 121506840682651) (lf 1679555) (lf 16712106200) (lf 917605)) (node (lf 3825606697) (lf 62127843434513) (lf 3342697) (lf 3825606697)) (node (lf 106114751766673) (lf 68725718605853) (lf 1335326) (lf 106114751766673))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 6376087631) (lf 548894)) (node (lf 7674638247921714299016) (lf 103366643826858) (lf 1941613) (lf 113262180548666)) (node (lf 8117414157133615939724) (lf 1026937276964864194) (lf 576529479565672508) (lf 16644874360)) (node (lf 11879653513) (lf 14027448465) (lf 3252619) (lf 11879653513))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 8929260084949279064226) (lf 12885426211)) (node (lf 15944596496403) (lf 68723570810909) (lf 576522881959002160) (lf 128655746220096)) (node (lf 106113677893785) (lf 5436416009) (lf 8657969217) (lf 16241361010)) (node (lf 129205167022219) (lf 7852433491) (lf 9664413712) (lf 129205167022219))) (node (node (lf 10403045515) (lf 4353710855362368127014) (lf 531481937547378726) (lf 16644333688)) (node (lf 819738705199775878) (lf 4228341807) (lf 133605831098546) (lf 16241279043)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 3162407) (lf 1466531)) (node (lf 279249568330498086) (lf 14497235094) (lf 13087473688) (lf 279249568330498086))) (node (node (lf 43433863667727) (lf 35737953542169) (lf 136904835915977) (lf 102266795671606)) (node (lf 50029859659787) (lf 581699) (lf 7986798647) (lf 1876058)) (node (lf 56628540203047) (lf 423382350740144198) (lf 3178833) (lf 56628540203047)) (node (lf 35737416622097) (lf 16711885001) (lf 105563585773596) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 92487031301390908245950482) (lf 14832836769) (lf 1875998)) (node (lf 5570207763) (lf 1548349) (lf 68727060930637) (lf 126456320278586)) (node (lf 1318945) (lf 13893181639) (lf 1056887) (lf 15435956326)) (node (lf 1400875) (lf 1728595) (lf 3219847) (lf 1400875))) (node (node (lf 22541666230281) (lf 4094107701) (lf 893029) (lf 13825761358)) (node (lf 954862087250813074) (lf 106115557187741) (lf 65428794531891) (lf 12885917760)) (node (lf 12953329821) (lf 13490512009) (lf 3285391) (lf 12953329821)) (node (lf 4094009387) (lf 14295916693) (lf 133050571571216) (lf 4094009387))) (node (node (lf 13624500363) (lf 100617327796375) (lf 15638257863) (lf 105564793733166)) (node (lf 3246879176145877778440) (lf 4228243487) (lf 68727597867061) (lf 1015875)) (node (lf 1417385) (lf 5436448843) (lf 3162419) (lf 1417385)) (node (lf 97318524510375) (lf 1549304248486494280) (lf 15369175064) (lf 97318524510375))) (node (node (lf 113811198713999) (lf 66524816023593) (lf 1925227) (lf 113261912113206)) (node (lf 102814874558603) (lf 1630403) (lf 66528440393785) (lf 16241279066)) (node (lf 127005875314855) (lf 14027448523) (lf 3342675) (lf 127005875314855)) (node (lf 62126769446953) (lf 423388948615282762) (lf 15369207836) (lf 62126769446953)))) (node (node (node (lf 1597587) (lf 133602945179827) (lf 14765654176) (lf 16241279006)) (node (lf 3025491222364862709779) (lf 68723839311931) (lf 1925351) (lf 12483264570)) (node (lf 18144022437905) (lf 13893165191) (lf 974911) (lf 15704391786)) (node (lf 58827026554891) (lf 16309199059) (lf 9663922192) (lf 58827026554891))) (node (node (lf 900812294652502150) (lf 12148170901) (lf 1941733) (lf 15436374118)) (node (lf 30238650343447) (lf 106115557073053) (lf 531488535422451762) (lf 1597530)) (node (lf 12953329809) (lf 15638143177) (lf 3293453) (lf 12953329809)) (node (lf 7315365933) (lf 14832803989) (lf 10200793112) (lf 7315365933))) (node (node (lf 9887797121270329483274) (lf 12282282134) (lf 15504007335) (lf 11677679662)) (node (lf 972865490711134344) (lf 4722659250934311682080) (lf 136905641074869) (lf 15369617486)) (node (lf 1876141) (lf 14832738507) (lf 3178821) (lf 1876141)) (node (lf 11745419407) (lf 1777865) (lf 133051108442136) (lf 11745419407))) (node (node (lf 927837190414786698) (lf 279256166205636650) (lf 58830516477995) (lf 128655075131446)) (node (lf 3394345040695296950284) (lf 696393) (lf 136905641238745) (lf 15436914790)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 3228003) (lf 8486285992611741450374)) (node (lf 106114751783081) (lf 1810525) (lf 133051376877596) (lf 106114751783081)))) (node (node (node (lf 9597689991) (lf 133602945163411) (lf 63229100089443) (lf 11678277678)) (node (lf 12013723795) (lf 68723839311925) (lf 1892527) (lf 12885639232)) (node (lf 35736342732825) (lf 5436416071) (lf 8658067569) (lf 16241279088)) (node (lf 129205167038635) (lf 1089987672217763986) (lf 102264245534736) (lf 129205167038635))) (node (node (lf 5033517067) (lf 31339772796967) (lf 65427989127239) (lf 1335408)) (node (lf 10268893319) (lf 4362592311) (lf 133605898215603) (lf 15704342595)) (node (lf 417827) (lf 58829979639883) (lf 3227941) (lf 417827)) (node (lf 12684992653) (lf 14564352151) (lf 100065759117336) (lf 12684992653))) (node (node (lf 25840603766799) (lf 66524816023607) (lf 66528037642313) (lf 11677859886)) (node (lf 32437673631771) (lf 12953551024) (lf 8121147495) (lf 133054732320846)) (node (lf 30239724216359) (lf 15906611405) (lf 3342661) (lf 30239724216359)) (node (lf 26941189365777) (lf 14564270233) (lf 10940022812) (lf 26941189365777))) (node (node (lf 1771031555610981269512) (lf 103916399648939) (lf 58830449360938) (lf 12214829110)) (node (lf 121508719730843) (lf 1745091) (lf 16712007896) (lf 1876080)) (node (lf 7046897705) (lf 62127843385361) (lf 3244397) (lf 7046897705)) (node (lf 106114751733905) (lf 68725718556701) (lf 11677319198) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cae0f581f30c9d 0x1cac2cd81e90b41 0x1cbe19883068e5b 0x12aa398c4df0889) (w 0x17c0e447338e5a 0x1cde0f382d88e6b 0xa2239cc1670895 0xf7c183473b81b6)) (q (w 0x117426f84f087bf 0xb0415f864a8e7b 0x1d0613882d88e7f 0x91a3a1c4df0a35) (w 0xa2a123c2bf04be 0x8741434745831e 0x1d260f482d88e8f 0x193a3a5c2950be9))) (q (q (w 0xb34302474d858e 0x2fc1e4474f8cd2 0xaf415f86668ea3 0x10410281c28ea7) (w 0x56c024807100d6 0x138433a40418022 0x139c389475589be 0x1cca3aac7550cfa)) (q (w 0x6540e4473388ba 0xb0415e864c8eaf 0x51c11080188eb3 0x14ec2c6854e8eb7) (w 0x129a107c14b041e 0xf220f2c1e508c2 0x1122230c3290662 0x1d7626f854f88ba)))) (q (q (q (w 0x1cea3afc45d09e9 0xa5c16a473b851e 0x1d8e1f084fe8ec3 0xb5a3b2c2c305ad) (w 0xfac2804767857a 0x140621a84390e0e 0x623b4c2c50c05 0x3bc319c6b70c66)) (q (w 0x6235bc68901da 0x623b5c6490da2 0x62314c69b0c52 0xae2312c6850c4a) (w 0x1db617082e5037a 0x151417c85350abd 0xf7e1ea83de8edf 0x1dc634e84a10c9d))) (q (q (w 0x9323b9c383060d 0x13843374775841a 0xb2430247778dc2 0x188400c42bd857a) (w 0xf8427e47798cda 0x1df60c2815a8ef7 0x52c2a9858f0a79 0xaac0fb815a8aa7)) (q (w 0x199c33986210c96 0x7d40ad4621837a 0x1dfe38586490cca 0x1504108852f0aa1) (w 0x1dfc0fb86648423 0x1c2c324815a8a5f 0x192627086188aa3 0x14d42a2477f8c02))))) (q (q (q (q (w 0xafc30045358296 0xb7c0dc82868a8b 0x13543be4781855a 0x50c27e84ff0872) (w 0x1e0e02582868efb 0xbcc1e547858512 0xb2c327478785de 0x1ab426e86aa8f13)) (q (w 0x19a427086ac8f17 0x148428e86ac8f1b 0x148c29386ac8f1f 0x8ec0c4815a8f23) (w 0x1e4e0de84fd09fe 0x17523cac357082d 0x9423cbc5db0a3e 0x14043c98143028e))) (q (q (w 0xb8417284eb07d6 0x8d41284501826a 0x17fc164864c8f27 0xb3c16386028f33) (w 0x102c2ff479b8f32 0xa542fd479d8caa 0xa542f8479f852e 0xa9433247a18d1e)) (q (w 0xb042ff47a38bc2 0xb3c32747a58c0a 0x1bc23d2c7a50586 0xb623d3c6190812) (w 0x154c13947a98586 0x187c329801884e7 0x1acc31780188aa7 0x185c20f86128c5f)))) (q (q (q (w 0x2c611b80b08f57 0x8de21984390981 0xf1a3d6c2cf0395 0x5da1eac3d50732) (w 0x37c2f847af8286 0xa1a3d8c68f0c22 0x13ea3d9c2ab0426 0x94a3dac4350872)) (q (w 0xb523dbc0b90436 0x65413d47b9854a 0x83413c47bb853a 0x1efe22e84a48f7b) (w 0xa1a3e0c4890a09 0x7223e1c18f040e 0xa7413d47c583b6 0x1f2614e850a8f8f))) (q (q (w 0x14ec295c58d0a55 0x65c3e5c14b000a 0x132c30c41978322 0x1f3e14785068f9b) (w 0x14223e6c7cd0c35 0x132c28447d1853a 0x1f56244850a8fa7 0x1f5e12e825f0bb1)) (q (w 0x198a3ecc2b905bd 0x14123edc695032a 0x10cc21347dd87ee 0x97c16c44278292) (w 0x1f8612f86048fbf 0x72a3f1c1eb0391 0x16342b547e582ce 0x15862c685608ad7)))))) (q (q (q (q (q (w 0x16b23f3c1db0951 0x7140f4865f03ce 0x1454288875e8fd3 0x1fb613286ac8fd7) (w 0xc3c3f7c3d1060d 0x1a7a3f8c3cb078e 0xf223f9c6050812 0x12a23fac3d7061e)) (q (w 0xa742f347f78912 0x1fee22e84f28ff3 0x96012802b06e5 0xc1a3e3c5190f8d) (w 0xf2a3fec3d107ae 0xf9c18347ff862e 0x200e1d583069003 0x80a3e3c1950f8d))) (q (q (w 0x762101c205029e 0x116c27f42058376 0x201e22e84a6900b 0x1292404c18909fd) (w 0xe143b9480b8912 0x171c2dd80188ee7 0x20361b883c48b77 0x804172480f8832)) (q (w 0x155a408c15102aa 0x14ae17c80050a56 0x2ac0538031005a 0x155e08e80cd019e) (w 0x204e24f849b0849 0x82e104820b0f95 0x10523e5c23b09b5 0x130a40ac3c70756)))) (q (q (q (w 0x87412c4817883a 0x10641ac84149033 0xd2c1b787949037 0x117425547958932) (w 0x207e0f581ca903b 0x942410c21d0519 0xa2a411c15102ee 0x1dbc0a54825855a)) (q (w 0xb940de82e08edf 0x20a61be881c904f 0x20ae27c84c90a11 0x1092416c3fd0a15) (w 0x87412944258866 0x1d461ef8750905f 0x13e2418c3b50981 0xc1c419c46b07ba))) (q (q (w 0x8440a548358756 0xd641b080868423 0x30c0628018810f 0x20e610e84c6906f) (w 0x20ee164829704f1 0x20f609b8389082d 0x14aa41fc4dd0a35 0x9ea19ec33d0682)) (q (w 0xf641e3452b81be 0x1ee629087b89083 0xe32421c52505a9 0xc0c2098415025a) (w 0x149c28d4845860a 0x21262448478908f 0x86010832f006d 0xfca093c12705c1))))) (q (q (q (q (w 0xf8c400432f81d2 0xcfc07083f29003 0x213619f847e9097 0x213e11c823b050d) (w 0x21462c981130b69 0x22c044801f006d 0x214e10e84c2803f 0x1304263823909b5)) (q (w 0x215e291865e90ab 0x134c1e9c3d309f9 0x1cc422e865e90b3 0x216e0d388208e63) (w 0xb9242ec79b0a35 0x6043d7485f83fe 0x157e2af82f890c3 0x197a431c2cd0c95))) (q (q (w 0x1cc432d48658e7a 0x13d613284f48e63 0xecc433c4810981 0x194c18d83c510d3) (w 0xb3428d486b8932 0x2196432865a90db 0x21be14e80e304f1 0x17fa438c3750949)) (q (w 0xa41e3487381c2 0x21a64348875878a 0x20ea43bc481098d 0x134c27e483b81d2) (w 0x21a6434886a90f3 0x210a435c13505c1 0xa1c326487b8f46 0x21a624b886890fb)))) (q (q (q (w 0x21fe43a831b0789 0x13f2440c4c90a09 0xf64209488387b2 0x221e10e885c910b) (w 0x196411c888509b5 0xc1c1af835b10ce 0x219e43486590ca6 0x94c434c0270f5d)) (q (w 0x219c43b488984a2 0x21b4443864a90cf 0x874325486d8bfe 0x21a243bc79b059a) (w 0x21a6128825302a2 0x21f2445c0e907e1 0x13f243ec28f052e 0xa2c326488d875a))) (q (q (w 0xd7c1ad8412911f 0x22461cb83d9060e 0x224e18388011119 0x1964329889110cd) (w 0x198c264873c9123 0x221c27a864a8e7b 0x16f4203873d0986 0x117426f83db0cae)) (q (w 0x195439ec3cd0cc6 0x215c24084990826 0xd6e1ad835f0cc6 0x197a240c1330b79) (w 0xd6e32d889106b6 0xea4443c3ab0825 0xd6c32c8653060e 0x197c22e887110ce))))))) (q (q (q (q (q (q (w 0x22443318857090e 0x20bc325435b8cb6 0x219e2ff879b059a 0x146a448c51f0cc9) (w 0x28412948958f4a 0x226623484fe912f 0x197a1adc49706b5 0x2276332889b8a3e)) (q (w 0xfc244fc8710825 0x126443f48a181b6 0x229632983d91147 0x942453c0e904f9) (w 0x61423648a98efa 0x166a456c4ff1157 0xdd41be8417025a 0x15762ae82f8915f))) (q (q (w 0xb52458c4090a35 0x13c2459c271023e 0x13c622e84df0a46 0x87445ac0c104a5) (w 0x137c29188b0916f 0x54401381769163 0x131426d825104a6 0x1e6c166864b043a)) (q (w 0x196430f85ff1162 0x229432f86630cb6 0xf6443f41778cae 0x22c60308368914b) (w 0xdaa45cc5210a35 0x38c1f948bb80c2 0x22fe1d884fc917b 0x21ea451c6531145)))) (q (q (q (w 0x4dc2de864f04e2 0xc14422838d0266 0x21ee20a810f0826 0x5da460c48f0949) (w 0x4d43d2417787a2 0x21de43b85fe9187 0x21fa0bbc1771145 0x218c2ff48a387a2)) (q (w 0x231614782de90c7 0x231e20b83b10831 0x5da464c2af0511 0xc541e24177892e) (w 0x195c20388a09197 0xa3442e48cd8caa 0x195432b8407119a 0xfdc32d84df071e))) (q (q (w 0x197c332851f0932 0x233e0bb84bf0906 0x17fc16682530c95 0x17841fe88cc91a3) (w 0x195c143828d01f6 0x197c28f841510ba 0x1954203865b09be 0x12fc46840fb8cae)) (q (w 0x3ec28d8177077e 0x233c32d84df071e 0x195c24c8655080e 0x120c32f86650a3e) (w 0x198a07dc177097e 0x5dc25d80fb1106 0x196c39e865e81f7 0x233613888428e7b))))) (q (q (q (q (w 0xd54442873d0825 0x3ec1ad848506ae 0xe5c18384990caa 0xd6e32c865302ee) (w 0x198a39ec0e107e1 0x21961e683d910ca 0x198c26f840710d9 0x195c32d84bd1106)) (q (w 0x192c41b886690db 0x194c30f85ff059a 0x22a2433c79b034e 0x192c12988370342) (w 0x187c26f84e70cc6 0xb620d0c65b0ca6 0x68428d461f84ba 0x195432b840710ce))) (q (q (w 0x47c46641a18932 0x132443281a0906f 0x5dc1ad886d0986 0x3ee07d84990caa) (w 0x5de129802704a1 0x3ee32f889101f5 0x109a0d0c0610b35 0x26c058435b85ea)) (q (w 0x2c60a484248137 0x1362113c147044d 0x52421444258872 0x8960a38224884f) (w 0x6a21cfc2f3073d 0xbbc18d41a9828a 0x88e0a382228637 0x6aa214c43909b5)))) (q (q (q (w 0xbc41a541ab828a 0x11b621a846c8697 0x204a21bc4370929 0xed43e544958292) (w 0x136e16887a489b3 0xd1a0ccc13d0331 0xba41a2434785d2 0x66e09e819a868b)) (q (w 0x1192231c42d08c5 0x10c42684465885a 0x124e217849289a3 0x5a21cac2eb0729) (w 0x50421041698276 0x108e0a084228843 0x7921eac0bb07a9 0x4fc10741e58a46))) (q (q (w 0x5360a68822841f 0x1fc23e5c4011089 0x4f40cb47f18f0e 0x9261668248832f) (w 0x14aa19ec2e90679 0x102c45d452b8592 0x208e0a988349027 0x12298c5310009)) (q (w 0x14b400245338a66 0x14b629d814a800b 0x52a29dc53d0295 0x15040a5453d8a7e) (w 0x52e2a1814a8a7f 0xbe22a0c55905f1 0x162427442f98ab6 0x15662c584e88a87)))))) (q (q (q (q (q (w 0x14a2274c58509d1 0x16342ba45298b22 0x151e2c685468ab7 0x13a22a5c58d0a95) (w 0x163c29d44e98b1a 0x15062c785408a77 0x15b22bac5870aed 0x161c002456d8b0e)) (q (w 0x14f62c3853c800b 0xbe229fc5810a7d 0x15cc29b42f98b02 0x15962b985648a6f) (w 0x1572298c5730a61 0x1554299455d8ae6 0x50e0a180188a67 0x620a4c1490031))) (q (q (w 0x51c00c4145828a 0x15562fe8018828f 0x622b9c6370031 0x18fc00c45778c86) (w 0x16162ef80188b03 0x622c3c6470031 0x166400c45898c76 0x2e005815a8033)) (q (w 0x56a008c01102b5 0x18ac0ad4015802a 0x1086176842082b7 0x1082211c2ed0845) (w 0x10ac21144218856 0x162e17a80b08847 0x1252213c433084d 0x10e426c44958866)))) (q (q (q (w 0x52617a814889b3 0x15520adc6b902b5 0x1af42b945558c12 0x15de36485768ae7) (w 0x16122c0c6c50b01 0x1b342c345858bd2 0x162636085888b0f 0x91a00cc5a30031)) (q (w 0xb1c3dd424789c2 0xbc61788794858f 0x1cca197c409065d 0xbcc411458d8a46) (w 0x16461ab84128b1f 0x3ea2ccc7430cc5 0xdc443f40fb892e 0xecc1da8413078a))) (q (q (w 0x3ec32980b10982 0x129424486648bbf 0x198c07d865d08ba 0x194c32c865f1126) (w 0x224c33145fd8cb6 0x104c1ba85fd10ae 0xc1c2ef83ab0752 0x17822efc6530cb2)) (q (w 0x130a2fec3fd025e 0x3ec32980b110ee 0x4400581468c57 0x18ee20485fe8c6f) (w 0x190e3a1863f8cae 0x1ee2315c65b0c56 0x18ac331464784e2 0x1ae619f83ee8c57))))) (q (q (q (q (w 0x198a315c8830c55 0xf64315885709fa 0x18ae31588570cc6 0x1b06182865910a9) (w 0xfdc20187d10bc1 0x194c05886c08e67 0x128a058c0fb0bbe 0x122432f46c18706)) (q (w 0x132432e83f70a0a 0x1e5607d862b0cca 0x1e54209838310fd 0x2c41ec85df0ca6) (w 0x1e5602581a88163 0x100c1f888730bc1 0xe3c32b841307ee 0x177c05886c10a32))) (q (q (w 0xefc12947bb81f6 0x12f43dd88631047 0xfc23ddc62b0162 0x195c28488358e76) (w 0x18ec1fb8665071e 0x1ccc326463b8cae 0x1d9a31dc6650c76 0x1b04209464d852e)) (q (w 0x132407d85df0c76 0x2c631580b1097a 0x1eec32d86430cc5 0x17fa058c0b107b2) (w 0x100c2f083f71096 0x2c644e80b08bbf 0x131a315c3ab1061 0x212231dc4c3075a)))) (q (q (q (w 0x195432f8643867e 0x199432b865d093a 0x197a360c62b083a 0xcfc20e86651092) (w 0x1cce07d865d0cae 0x1ccc3ddc49d0ca9 0x17f439547338162 0x195c2fec4a90a0a)) (q (w 0x134c43d86628e57 0x18ec36083b310ee 0xc1c05887330982 0x20c607d86530cb2) (w 0x197c2cd84890e55 0x19941ba8831070e 0x13241d98413082a 0x1b0432e87330982))) (q (q (w 0x2c43298659060e 0xff41f746c181f6 0xcfc3e585e10cca 0x195c24e865d0caa) (w 0xc1c360838f0752 0x3ec05886530cb2 0x1b0424e879c8d83 0x107442446c18162)) (q (w 0x1cce15185348e57 0x1e7639687a305ad 0x212a416c29d1059 0x21162f0883187fa) (w 0x1d020d0c1a106d1 0x22c23a0c5bd0e5a 0x4b420b485786fa 0x684432c4030712)))))))) (q (q (q (q (q (q (q (w 0x20c42f08403115e 0x68632e833f0cbe 0x17fa433c2a505ad 0x3ee07d86c10342) (w 0x1eea0d0c8450bfd 0x15ba058c0b101f6 0x2c2a940fb8a66 0x1312299c011002a)) (q (w 0x81c40b456f871e 0x2c605886648d83 0x154a0c1c1830069 0x9423ddc0c3018a) (w 0x2c432b48178302 0x21161ce83ca8163 0x2c644e863f0161 0x132c26e841f0969))) (q (q (w 0x76c14782e2896b 0xcf61c9833c90db 0x126432e841f0e61 0xec443f83c50612) (w 0xc1c05886610756 0x198c32d86530cb2 0x1f0424b865c8727 0x198c1fb86650996)) (q (w 0xe4c32f80b10cc2 0x1cc61da88be8727 0xe4c3298659060e 0x12c625883f08727) (w 0x21ba439c0e307e1 0x38c14e85090962 0x21ee15782e08963 0x22461c681371129)))) (q (q (q (w 0x104c058866109ba 0x193a449c393082a 0x1d0609781290e82 0x225633184991125) (w 0x199244ec12d0e59 0x196c1e2838f096a 0x104c449849d06e2 0x19741c980b10cc2)) (q (w 0x1fba25ac8950cc6 0x12d625a86530cb2 0x13c23f7c4970cb5 0x122428348938996) (w 0x12d631f84b4912b 0x1dba454c3fd0fa1 0x802247c491091e 0x124617282e1037a))) (q (q (w 0x210e13882971085 0x12d41f183930829 0x22be3298659060e 0x104a39ec3fd0e79) (w 0x13242fe48b1871a 0x196c27188908bfb 0x22bc0588661092e 0xc1c1f183930826)) (q (w 0x224625a86530cb2 0xf8c32a87cb0341 0x12d43298659060e 0x195c448865d0cca) (w 0xdd42fe83d28343 0x122420983870b36 0x22bc32b84990cba 0xf8c1c981a10cbe))))) (q (q (q (q (w 0x194c32c8307096a 0x132427e41a18cca 0xf4e1fe84b08727 0x225a0d0c63f0341) (w 0x43c3a044b1814a 0x1ae432e44b5825a 0x14ce32c85328bfb 0xe7a3a0c38f07dd)) (q (w 0x22461e483c50142 0xfc2249c57f0925 0x14d42be457f871e 0x22be18883c4912f) (w 0x10a245dc4cb0f81 0x8ec214486990d2 0xc6618c83c8917f 0xa2c466c2350449))) (q (q (w 0xc4c18348cf851a 0x234e077828a91a3 0x22ca3cec79d0c9d 0x1e723d1c5e10f46) (w 0x166c2f0864f0242 0x1e743d184808f3b 0x122432e44818c9e 0x1cb432d84a9092e)) (q (w 0x2c41ba838b0b1a 0x9bc0f782d28b1b 0x142426784cd091e 0x12d4240479d8a16) (w 0x12d61bb88c08903 0x1e8e18183291121 0x22ce331883f0cc1 0x230618183111121)))) (q (q (q (w 0x198c32f858d0831 0x22cc05883d70cca 0x1634240865e8b1b 0x125c2fe44818cc6) (w 0xe3c32b87430cb6 0x10641fb8329078a 0x2c41eb8663082a 0xe3c39e458d9166)) (q (w 0x104c32b8329078a 0x17fc20280b107ae 0xc0c2c6812f0bc2 0x120445980b10602) (w 0x87412844818cca 0x17f619f83688b1b 0x66629e854d0331 0xf22459c4e30a35))) (q (q (w 0x31418c48d58626 0xec41ac872e8633 0x1cbe23384fe8763 0x95a46bc42509f9) (w 0x30427f83c908a6 0xa2c051822491b3 0x125c1ad4225850e 0x1fbe27187ee86b7)) (q (w 0x198246dc33309fd 0x135c27e48b39166 0x237611d842489af 0x237e18183050341) (w 0xd561aa83571109 0x238623681510849 0x1fbe33087ef0a35 0x12242ef88711109)))))) (q (q (q (q (q (w 0x13fc0d0845b0cbe 0x195c3f7865d0e5e 0x22420d0c6650902 0x201422245df8612) (w 0x196c271841f0bbe 0x1fbc32e86610342 0xcf20d0c8df0902 0xf64240433d8722)) (q (w 0x135427e41a18342 0x1fbe10e82888bbf 0x1064202812f1139 0x4b42024871910a) (w 0x12aa44ec8850832 0xccc22d830110e2 0x120446f80b107ce 0x22742cd48718342))) (q (q (w 0xc0446f887106fa 0x684058833307ce 0xab416f48718902 0x238e10e8888913b) (w 0x2c4472c3e709fd 0x197c43884810342 0x1b403585528343 0x154e11d82888903)) (q (w 0x21c6181830f1121 0x239e0f681ef0a69 0x23a61ce80c3078d 0x200a475c2210519) (w 0x220427e48ed86ae 0xe7a477c4891103 0x108423f48f18752 0x23ce3ad828888ff)))) (q (q (q (w 0x195424e88b30cb5 0x12f443e48b38342 0x10402487650b1e 0x223a2c7c64f0cb2) (w 0xdcc19d804f065e 0xf142ef87bb0b1e 0x139c325830f0fea 0x106408783010cae)) (q (w 0x2c41f3841307ee 0x194c32c88df0ee6 0x40439685ff0a36 0x1014096812f01fa) (w 0xf9c21b84190826 0x1dcc45980b10602 0x196c329865911be 0x195424c865f093a))) (q (q (w 0x196c2cc86650342 0x6860d08655093a 0x6822c7c20704a1 0x20020d0c6651136) (w 0xed446e45998706 0x21f627e82e10f77 0x223e27d83b30849 0x80244dc23b09f5)) (q (w 0x107422348b38302 0xe4e1c9850891eb 0x23de01380a10285 0xa2a47cc3170791) (w 0x63c0e448fb8346 0x23fe1ed83c891fb 0xa32480c2710cf9 0xa9433f4903834a))))) (q (q (q (q (w 0x241e0f482d6920b 0xa7c16a82310a11 0x7740f0852c8463 0x394073853083c3) (w 0x100c200830681cb 0x1de2298c41301cf 0x242633980150022 0x241620189050bc5)) (q (w 0x1932484c00b1211 0x19cc484490b83ce 0x243615a82e09213 0x82487c2210511) (w 0x860428089030e 0x22c0c58339003d 0x86426a84c2803f 0xa2c0518286810b))) (q (q (w 0x22e19f83f28113 0x72a051c19508f5 0x238427e418782ba 0x9c43a4433989fe) (w 0x7cc25548e18fe6 0xf1447b83c89223 0x245604f81469227 0x131c26082390445)) (q (w 0xf1c195831a922f 0x68c46749198796 0x246e0f9864c919f 0xf2248ec17304ad) (w 0x247e18b87ff0752 0x167a490c311060d 0x116c253492383d6 0x1ed4383492589fe)))) (q (q (q (w 0x24a62a5852c924f 0x111a30fc1e90c3d 0x18c0e5492b883e 0x24be2888766925b) (w 0x9da2c7c15d0b1d 0x82616282090532 0x106414cc4010ee5 0x15042b483809263)) (q (w 0x15a60f382d68a83 0x2442499c41f096d 0x165a488c52706fa 0x169249ac06300ce) (w 0x24d649a860b00be 0x19a249bc37d0955 0x180239fc73f0f12 0x1ea23c4c2cf0596))) (q (q (w 0x37c2f5493983d2 0x17d249dc6870c16 0x24f6349861501be 0x129249fc5270e45) (w 0x3f420249418a3e 0x1a724a1c4130832 0x19c302494583d2 0x2c2bb49478d3a)) (q (w 0x2a4a4c7030022 0x18da4a5c1f703ea 0x524a6c1f703ea 0x2c312494f8c1e) (w 0x18024a8c68d0022 0x183c00847698ed2 0x183c00549538aaa 0x199a4a7c94f12a6))))))) (q (q (q (q (q (q (w 0x25424a9c2cd0592 0x254c3b44951802a 0x1e263c488628ed3 0x15163a782c30a89) (w 0x1f523a7c37d0fed 0x144c27948638a26 0x5431449538a2e 0x2556351800b0022)) (q (w 0x1a7a3a7c5130e9d 0x1d343404957867e 0x256624a84c28e9b 0x19a23a6c7590e99) (w 0xb163a98681058a 0x108629a857b0841 0x100c20b835d0215 0x1d661ce89188217))) (q (q (w 0x1bba4adc17104b1 0x206c202495d8996 0xdec1b5495f882a 0xaac17049618a32) (w 0xb8431082e492c7 0x259617285448c43 0x7dc0fa8963129d 0x25962a2878912ca)) (q (w 0x15144b282cd0c41 0x18863c481c504ea 0x1a7a2b7c4c90add 0x10124b2c671057e) (w 0x18524b3c3010606 0x141a4b4c679059a 0x184a4b5c4890a26 0xf3420a496d8912)))) (q (q (q (w 0x21d4063496f87ee 0xff43064971878e 0xe241c5830692e7 0x13f419b88aa92eb) (w 0xc0c456497789f6 0x22b64bb84250766 0x43c4bcc3750831 0x1ac036855492f7)) (q (w 0x25f60f4880680db 0x184a4bfc7ab096d 0x12944c0c4890932 0x18541ba845b0a3e) (w 0x183c304859909fe 0xce41d688a49307 0x260c199860909ee 0x2418d44f78c36))) (q (q (w 0x202a4c1c39f1122 0xfdc284480b8a3e 0xc4017876e930b 0x261e28f88948063) (w 0x1da24c4c49d08d9 0x7dc172498b84ea 0x12f40528226931b 0xccc23640a58472)) (q (w 0xc0c182838c931f 0x1c724c9c4131323 0x8e41284995867e 0xf14196887e932f) (w 0xb6c10282b89333 0x7d40ad894c840b 0x8e410282df03ee 0x162c263499b849e))))) (q (q (q (q (w 0x184c4318614933b 0x27c113499f8936 0x253a4d0c25704a2 0x18424d1c2b7056a) (w 0x269e26f89a5892e 0x149c4d4c1f30951 0x26b616686129357 0x26be1e2832d09fd)) (q (w 0xa2414581a31229 0x7f40ff89089363 0x105c1e887729367 0x26de3fe8418936b) (w 0x9e24dcc0df058d 0x109a4ddc29d01be 0xbd424a442785ea 0x23de17988f6892b))) (q (q (w 0x1202455c4351155 0xbcc476406f80de 0x1936290864c8903 0x18da3fbc51f0fed) (w 0x14743e94637802a 0x1f5628f87d48fa7 0x212a476c0c512b5 0x102439e484b880e)) (q (w 0x256e20388308e7b 0x25f23d1c3310f45 0xf744d7497d8a46 0x1d460068750935f) (w 0x246a42ac23710a9 0xafc30f491b8a4e 0x25de3da89768c3f 0x215a4dec51d107d)))) (q (q (q (w 0x10bc24748578816 0x8c62908230891f 0x25824dfc2c10391 0xb043a4430b8616) (w 0x249628f892492c3 0x1de03b800700f1 0x12d203cc15b0c6d 0xf7443844b58a3e)) (q (w 0x18de29188ba87bb 0x233a45dc5211215 0x149c30f48cf801e 0x242e203851a8c3f) (w 0x25424b0c52712c1 0x10a426149518d1a 0x20b430644298c76 0x89c00487ae9383))) (q (q (w 0x271618d83c89387 0x1e6a4e3c17312ed 0x225430d49c984ea 0xb2428988958992) (w 0x27361df84c09397 0x184c11389cb09fa 0x94404f82350c2a 0x126c24a81d704ae)) (q (w 0xa3c4c582c904ea 0x89a0ebc2750f36 0x94404f8235139a 0x89e16f84fd138e) (w 0xb94128812f1335 0x266e06184eb124e 0x177430d84891381 0x144c4cd816b1346)))))) (q (q (q (q (q (w 0x89c16486130c2a 0x75c3cd849b092a 0x75e4c582df04ea 0x75c12b8895138d) (w 0x1e6c30a849b0c26 0x9d428982df051e 0x95a0ebc98b0592 0x75c15e4227938e)) (q (w 0x9d4097820483af 0xb7c4c58251046a 0x17f43064205857a 0x1554034859706fa) (w 0x184c4c585190186 0x1854250860b0936 0x814011805d0592 0x225609b8596840b))) (q (q (w 0x81412b499b86fa 0x81615e82e51316 0xb8a4e0c2e50579 0xeac45841bf837e) (w 0x184a458c303060a 0x129430d84890936 0x75c30c845d0a26 0x262c10281730c22)) (q (w 0x182c30a89c11336 0x75e25082bd0592 0x1e6a102c3fd0fa9 0x118a0ebc27503ae) (w 0x115c2614463912e 0x1cc0388554912f 0xdf4250860a80e7 0xb2415e81fb0b2e)))) (q (q (q (w 0x186a4e0c9c903ae 0x268c17049cb8fee 0x117427d86189347 0x127c4e449cd88b6) (w 0x8e40e98250939f 0x253c4e78611139a 0x75c4e481f703ea 0x12ac15e82c91316)) (q (w 0x75c4e081db0a26 0x4400a857283af 0xaf60fb81f51296 0x2c00880150b0d) (w 0x75c30a498b8e0e 0xcfc23e41d78592 0x270604e82888593 0x1ecc3cac7950511))) (q (q (w 0x162a4e4c2ab02aa 0x8742c6842902de 0x186c1678664939b 0x274620187fc939f) (w 0x16324e9c37d0fed 0x129a4eac8e30302 0x132c38549d78912 0x25224ecc7070e06)) (q (w 0x542c3876b0996 0x276e4ec800b0022 0x24aa4eec00901e1 0x84c03c492b88ba) (w 0x27860fa889c93bf 0x1c7a4f1c3ad0849 0x1c5a4f2c7230996 0x1bb436e85f512b6))))) (q (q (q (q (w 0x1bc24f3c6150e46 0xb7a4f4c5f907fa 0x27ae15587b3039e 0x24ca4d6c9ad0ced) (w 0xb342f149ed8a2e 0xb3433849ef8bba 0xb7a4f8c3fd0c1a 0x13407849f383ee)) (q (w 0x182a044c0890516 0xce24fac66f059a 0xb342ce49f7876a 0x1da4310899b06fa) (w 0x26b24fcc54512d2 0x13f24fdc4890936 0x1f9c16f49fd909e 0xa3c4b489fb0a26))) (q (q (w 0x188409b89f90f12 0x12844fa85450ed2 0x126c3c447e78f12 0x26b43f387d493eb) (w 0x27bc4f8896913ea 0x1da409786208fcf 0x13fa3b4c7e70a8a 0xa943ea47e787b2)) (q (w 0x277c159828a92d3 0xd6c24249ad851a 0x7f40ff89de86b7 0x27c614787d493df) (w 0x8742c6802704a5 0x27e64ef825293eb 0x15524fdc02702da 0x272c30a49ff82e2)))) (q (q (q (w 0x12243d5847a9397 0x117430a447b8c26 0x280622d89368f57 0x1274305899b0fed) (w 0x1f3c3a34a038c22 0x12240eb86030a26 0x281630a849b0c26 0x186a431c3fd10c5)) (q (w 0x4c2aa4a078ed2 0xcc427f4a09801a 0x84c21243318666 0x31412b4a0b843a) (w 0xc0c5028424941b 0x13f423684c9109e 0x75c301849f09fe 0x10961ec861b140e))) (q (q (w 0x13f430884c912fd 0x185c103849f0936 0x10940b5858d04a2 0x281c0eb86030a2e) (w 0x13dc209442587b2 0xb7c3dd84ff09fa 0x22640c281890b1a 0x13fc27e81d70c06)) (q (w 0xf6450384250f4a 0x182c3a7861289ef 0xc0c2368989092e 0x7f40ed8a0b0b2e) (w 0x1ecc4a7889d0f02 0x13f427f861509ee 0x180c1ec84250f4a 0x109630d8a0703ae))))))))) (q (q (q (q (q (q (q (q (w 0xaac456816f129d 0x75c301860f055a 0x27414644f7940e 0x281c10d8253140b) (w 0x1e92507c1d70c06 0x180c15780ef13fe 0x186a4ffca0703ae 0x284621286190fa6)) (q (w 0x284430b88f50851 0xff40b7861108ba 0xaac30d8615129e 0x186428b87a5055a) (w 0x17740ae828f084a 0x281c128860d13fe 0x75c301828d141e 0xa3c1fe899e91eb))) (q (q (w 0x283c30689ff0bba 0x23d40eb8603051a 0x23d630d8a0704a2 0x126c30889ed0c25) (w 0x185c3e68207093e 0x180c50388f5043a 0x24da4cfc42503ae 0x25cc3e949ff83d6)) (q (w 0x186c30b84250c32 0x267c3d282af0bba 0x75c30188f5043a 0x185247ac28f140e) (w 0x25ce265828f12d6 0x18624b5c4cb12d5 0xa1a3d5c4250f56 0x267e0eb860311ea)))) (q (q (q (w 0x1d1c30b851712fd 0x75c3018a0711ea 0x165a508c99f040e 0x23d416f4a1383d6) (w 0x12641be860a942b 0x76c4f784ab0b2e 0x183c3028a11142a 0x75c3018a070a26)) (q (w 0x1eae3d58615133e 0x25fc508c49b0f49 0x267c10387ab05a2 0x23d43a386170a2e) (w 0x1eae0eb8603140e 0x1eac30881751419 0xff431b497f940e 0x3bc2ee860d0c36))) (q (q (w 0x1864145897f0aaa 0x184c30b8a0f084a 0x180c50388f50e8e 0x184430a849703ae) (w 0x1d1c30b87cd0f56 0x180c50388f5084a 0x2742aa442583ae 0xa141288253004e)) (q (w 0x281c0eb86030096 0x25cc30c409d884a 0x13de30d861709ee 0x27343bec3d90ef9) (w 0x15540d3861309ee 0xaac4a78253004e 0xa240dd81d50f4a 0x109404e81d70c06))))) (q (q (q (q (w 0x94c0618a0704a2 0x27bc45944f7940e 0x7543d282df0372 0x3142aa47ab84fe) (w 0x86c3d58257034e 0x180c30784f7084a 0x280a3e6ca0703ae 0xb840c7861b08f6)) (q (w 0x9fc16f81db0c2a 0x8743e68613084a 0x75c3018a0709ee 0x1f3644784fe88f7) (w 0x11ec3d280c51361 0x9fc50487ab04ae 0x183c04e84f70436 0x109450381d70c06))) (q (q (w 0x10960618252813b 0x277a23dc17304a1 0x13de129825702de 0x15be1f8856f0a11) (w 0x18523d5c51f0a11 0x125c309488f9126 0x23d609a82e49167 0x16da2a9c55310a5)) (q (w 0x1e724b9c5cb0812 0x2c2c4479d8a3a 0x25fe37d80150022 0x204c28d843f126d) (w 0x2c0a2499f86fa 0x2c31749b1802a 0x280e36b80150022 0x282636c81670cdd)))) (q (q (q (w 0x68213dc1d704f5 0x37c2f647998f32 0x28560eb8756941f 0x17ca50bc05f0f59) (w 0x9dc13c819501be 0x286e0ca847c9433 0x28760eb82cb0ccd 0xcba507c0e9141d)) (q (w 0x200c43a432f867e 0x139c3884803801a 0x38c07485dc943f 0x101c204860a9443) (w 0x19dc2fe866e9447 0x289e0eb81c8944b 0x4400a800b0ae5 0x544a44a298dee))) (q (q (w 0x28ae0b387ac9293 0x6542d5805f0c25 0x1d5e02f8756945b 0x1c4a517c05f144d) (w 0x28ba518c67d02ce 0x102c1b64a2f832a 0x28ce0eb827886db 0x91c22384c90d81)) (q (w 0x46416a424789e6 0x19c3d646c184ba 0x28de0f387a8946b 0x27251cc2c30139) (w 0x37c5194a3b859e 0x10e421a84f8947b 0x1fa439686a8886b 0x149c2928720947f)))))) (q (q (q (q (q (w 0x290e24480a29483 0x291609b81fb05c5 0xbd417982ff10a9 0x291e04f83c685ff) (w 0x6a624a84830351 0x1cca524c1fd05c5 0x10f42534733853e 0x132c2678420887b)) (q (w 0x72400d81688843 0x13bc283401b838e 0x13cc28184a689df 0x14b42a3801a9497) (w 0x117c1bc880a8037 0x151e0eb851a88bf 0xa5c29081d705a9 0x124e29e8492949b))) (q (q (w 0x25d2527c3870831 0x294620c84150802 0x246a529c86507be 0x148416a4a558236) (w 0x906120827894af 0x2966285847507e5 0x81252dc12f05c1 0xe0c1ef4205853a)) (q (w 0x26ee0eb89ba94bb 0x134252fc7730825 0x75c3de43a7874e 0x105c1f2897489a3) (w 0x7cc3b343e5882a 0x90612082d48f7b 0x26fa530c1e90c99 0xcfc50d4a6380ce)))) (q (q (q (w 0x295e14b8a569437 0x111c225832108c9 0x9de0eb82768897 0x4360e6810d0499) (w 0x119614e80df09a1 0x100c3b988010831 0x100c4004a658802 0x1fda533c4170832)) (q (w 0xe9c25c4a6986ea 0xf3420943a7896e 0x12e602f87e2896f 0x22b2535c2171111) (w 0x13fa4bbc9770472 0x13c21f6c46707da 0x26824b7c7d312de 0x1f2c4ba4a6d82d6))) (q (q (w 0x29c6400841494df 0xf92539c4410395 0x18c4df43e58266 0x17dc26585fa94eb) (w 0x234e0d188d294ef 0xa2414681bb0575 0x26fe0f389be94f3 0x26aa53dc1e70ec9)) (q (w 0x7cc33c49ab8912 0xa2c021810894fb 0x42615285ea8087 0x13fa53fc4bd1105) (w 0x5541004a8188d6 0xb3433f420182a2 0x2092503c769140e 0x282a412c89d0372))))) (q (q (q (q (w 0x1eec27e4a83876a 0x1f5c48085be950b 0x1f5c3f685c29203 0x170c16085bc8faf) (w 0x56c00889b08fdb 0x5400880f09363 0x9a4150814a950f 0x7a43a482d704de)) (q (w 0x9be12f874884d3 0x25223cac795050d 0x79c53a49498e06 0x2a260a1825094eb) (w 0x1b62545c00b0022 0x1d92546c6dd12fa 0xee404d4a8f854a 0x17d415287229523))) (q (q (w 0x2a5602380f09527 0x17d454bc0e10dd9 0x2a6e3c6851a9533 0x2a764d88a870519) (w 0x28ca54fc90b0d69 0x5bc4d04aa1840e 0x178c27085f89547 0x2a9e0b7858c954b)) (q (w 0x2a724eec00713b9 0x11a43874a9d80f2 0x6360ae8167031a 0x11a62fc82a50e51) (w 0x362554c1890f99 0x3a43334a919522 0x2a2e03c8a8a9557 0x1c6a556c1471511)))) (q (q (q (w 0x90c51a4aaf8fb6 0x2ace26e86de9563 0x1c8a55ac2970dc5 0x85c45a4ab7852e) (w 0x9be292826e9573 0xa1c3c281770289 0x9e42c781ca82ef 0x163e50584fc84f3)) (q (w 0x16002853901d5 0xfc2075c4e71349 0x1b7219ec3f3067a 0x13f229cc6db0912) (w 0x97c37047858476 0xb0416b49a58cde 0x186426f86109577 0x2c00a8580957b))) (q (q (w 0x1ad43b74abf8022 0x1dba560c6e50c62 0x1dbe31e86fd0d86 0x229a561c4d509f5) (w 0x6e44d848a7832a 0x5427285768373 0x15de484800b0022 0x242630b84e50c01)) (q (w 0x2b1627284e30ce9 0x287e5628a1f0cf5 0x19e2563c9350395 0x19dc2ce833f10ae) (w 0xa3c3e282de9593 0xcfc42b4acb84f6 0x2b3e3aa851a959b 0x1a3c34987fb0d29))))))) (q (q (q (q (q (q (w 0x1bc427086708ff7 0x284e509861495a3 0x2b4e34981950e2d 0x2b5633f84e10e51) (w 0x2a2e0ad80151515 0x2b5e34380670c05 0x1c32491c9230d25 0x7ac2d24ad989c6)) (q (w 0x3ac3004adb8dba 0x2b76568851a81d7 0x2b7e33384e10d29 0x16522b5c56b0729) (w 0x24f40f5859f01be 0x2b1e0ae8ac695c3 0x180c2ee8a21058d 0x186c571c60d0c26))) (q (q (w 0x19e4270872095cb 0x16fc27385d095cf 0x2afe37f8abe95d3 0x6040c4858d0f99) (w 0x18c2d34aeb82a2 0x1bb42d3881f0da6 0x2bb629c86e2903f 0x142a577c7931341)) (q (w 0x1e2578c6e30a72 0x4ac5244af3924e 0x292651d851a8257 0x2bd61288457098d) (w 0x4aa57bc4df1215 0x137c34a412b856e 0x3140a44af98d1e 0xb1c2f54afb8186)))) (q (q (q (w 0x137426f871095fb 0x2bfe27187248e23 0x2c062d784dd0b61 0x2c0e39189bd0e3d) (w 0x2c1634b81950e39 0x1c4a551c1511545 0x2722388c71115fe 0x2c0c39049c98426)) (q (w 0xc0c19b88d695ff 0x222410987cd08da 0x1c7c26e872091af 0x2ace55986e09607) (w 0x1c7c583c4e30e1d 0x232c1d688909613 0xc541e44b0b862a 0x2c3e56c8718961b))) (q (q (w 0xb7a588c07904a5 0x2c4e12888890302 0x17d258ac83f0c2d 0x2a2258bc93d058e) (w 0x20fc3934015802a 0x34c1d7809a9633 0xebe06088b5078e 0x1f660a781890fb1)) (q (w 0x209c0ff8a6b0571 0x2682535c2e105ca 0x201a4e1c8891386 0x27944994b1b8912) (w 0x1e24f2c71f0e2e 0x22d455c825702de 0x4447b4ab98182 0x249c3c089c915ea))))) (q (q (q (q (w 0x5bc10e8253092e 0x137c5244af58b1a 0x272422b8428963b 0x115e24b821d0b1a) (w 0xb7a58fc7111491 0x137c37b4b218556 0x2c963ea86ec9647 0x17b42f98a1b0bd5)) (q (w 0x2c9e26f871a9437 0x21ca594c1d71379 0x28ec43b4b2b871e 0x28fe0e28a3e90ef) (w 0x21ba13ec1d704f9 0x1bdc15e486f83ae 0x270604f89c0857b 0x1b022a9c2130aa5))) (q (q (w 0x149c3a446c1857e 0x201e29188068e93 0x118a596c2c10e6d 0xea44584463885a) (w 0x10860a084209163 0x294a249c42f0925 0xb2c3f24125824a 0x294e08d8a7a8fcb)) (q (w 0x9ba51bc11b146d 0x2b84509426f8596 0xb4e16082d294f7 0x82a3efc2bf0fbd) (w 0x102c28d420b827e 0xf4e0eb83d295c3 0x2732456c7b51159 0x1ed44bb49cd82a2)))) (q (q (q (w 0x279626f89e492ef 0x9a2086c2cf0219 0x75c50c42698a4e 0x22e203808a9433) (w 0x229a210c4310841 0x14943ef443183ae 0x1f7e1678ae08a4b 0xcf2134c2c104d1)) (q (w 0x101c4cf433d880e 0x1c844f2870e880f 0x267e0f58a14914f 0x182a4f2c1eb13a5) (w 0x284c49b84a71302 0x13024c0c61b0b2e 0x7ac3d64b2f85e6 0x267e02f899e9663))) (q (q (w 0x65456981eb0b55 0x29ce53989fe9667 0x1a4259ac489100d 0x151c3494b378fee) (w 0x2ca659489229673 0x179259dc0e30bf5 0x165259ec68907fa 0x21442db4b3f822e)) (q (w 0x185408885f490a3 0xab4155898a9683 0xab415589489687 0x2d1e15a898a968b) (w 0x2d2e2fc8b498256 0x2cfa1efc3df0831 0x5259fc8510222 0x56c579800b0022)))))) (q (q (q (q (q (w 0x1ed427582ab15d6 0x544554400b837a 0x56e4e98686802b 0x1e4a554c45713a9) (w 0x2bae10b823b112e 0x198c32e896b0cc9 0x2d36330865f0342 0x276438189ed0ded)) (q (w 0x277c37d820713be 0x27b62a3869493b3 0x14ca5a7c4cb0bb5 0x2d463cc82ab055a) (w 0x142c28383fd14ed 0x18da4aec50712ba 0x2cd44bf4a7787ee 0x2afc0ed82bd0936))) (q (q (w 0x2d4e0de82ab03ee 0x1a1a5aac5470d1d 0x7d45a34b578942 0x2d1e17282e103ee) (w 0x199432d8b1b0cb9 0x76c58f865f0cc6 0x2d065a085d49637 0x2c6c58f88c51699)) (q (w 0x184422e89809637 0x16c24c0c6150c32 0xffc3e94b4d822e 0x123e247894087ff) (w 0xffc247826b12a5 0x76c0f882df051e 0xdf4030830b126e 0x4bc09b85e10b36)))) (q (q (q (w 0x11740d086510c3a 0x24dc2cd461d8996 0xb840ed8b5110be 0x11742ff861d05ca) (w 0x195433286610cbe 0x2c7c33185bd0cb6 0x10a22ffcb1b0932 0x187610e858b1392)) (q (w 0x196e38781eb0b51 0x137c39489e90add 0x1eb440f851b0cb6 0x28ec09b89351302) (w 0x254e1fe856e8fa7 0x1f4c2f086570cca 0x216c077828f01b6 0x50c0ae82e505be))) (q (q (w 0x27d42c68aa9084a 0x87417f861d0932 0x276414345e18bfe 0x16aa2ffc1f703a2) (w 0x187638686db1052 0x17844f082db0bfd 0x1f4e244895c8bff 0x252230ec28f0c3a)) (q (w 0x20a60b5897f12d6 0x9ac279495d84a2 0xffc1be81f1091e 0x16ac265845d0616) (w 0x1c342e986db0be6 0x1f4c38c86390d7e 0x187441481d900ba 0x1c44250895d04fe))))) (q (q (q (q (w 0x17f437941f1851e 0x1284371837d00c2 0x2740f8871d0b66 0x94410388a683e3) (w 0x7c60f88abf02d6 0xdf403085fd0de1 0x1c6c2d884a10dc2 0xb7c15581f10e42)) (q (w 0x27409b812f0bfe 0x2d0a0f8c5e113c2 0xaac0fb852f16a6 0x7140f882e105ca) (w 0x2cd455f41f18bc2 0x7dc0ed82bd12fe 0x7c428d426b83ea 0x1ecc21441f18e22))) (q (q (w 0x7c410e858d03aa 0x7c62f0849b0b16 0x7c445a821d1635 0x277c49586f6857b) (w 0x262c4bf8949157e 0x84c15e89e102d6 0x1c44060825702ba 0xaf60f888b5043a)) (q (w 0x6043d7802b11fd 0x23d4185c0c104ae 0x7c60f882bd0936 0xaf64d081811385) (w 0x9ae0e2826b0a5d 0x53c1ffc12f0571 0x13ce59e850a891f 0xa3c2478951056e)))) (q (q (q (w 0x122413582e505be 0x1e6c0eb86970d22 0xad452d426b83e2 0x12240ed88068a5f) (w 0xa3c15a84f28bc3 0x122413585e105be 0x7c40eb86970d22 0x9ae0f88b550a36)) (q (w 0xb84279c12f0be1 0x13b4283828f053a 0xff437445e189be 0x178425345ff8f92) (w 0x76c24484df0d1e 0x13ca2f0c4df0e1a 0x178417284890bfe 0x137c38a868f0e1a))) (q (q (w 0x2ce2135c1f104d6 0x7c4135870f09be 0x17e44f487c884d7 0x1c8438d84890d2a) (w 0x10f452144f38e52 0xb945a381db0f32 0x1c842448695025e 0x17c30c443d8e52)) (q (w 0x13ca2ffca150bc3 0x1c4c38d89ed087a 0x1e62135c1f104d6 0x126c42e443d8936) (w 0x13ce0f8871104d6 0x24da30ec38d0831 0x1a4c09b859f1246 0xae23e4c7990d0e)))))))) (q (q (q (q (q (q (q (w 0xb8453588271022 0x11743e447d38936 0x9e23e4c6930d1e 0xa7403381370cb6) (w 0x269c2f887b10db2 0x1f4c3e4851b09be 0x126c24c87990f36 0x9e613581f109e6)) (q (w 0x1a5c0eb87430e29 0x21ba13cc1f104f2 0x54453647c9840e 0xadc0fa82de8fa7) (w 0x276c4b78a289023 0xad415e81f71292 0xb84172828f056e 0x2ce40f88279025e))) (q (q (w 0x1542414c1f10e22 0xadc15a82bd03ee 0x20a409782e105ca 0x167a15ec27903e2) (w 0x1a1c22e81ff126e 0x20a60ed868f12a2 0x36c029833b00a1 0x28cc0408369031e)) (q (w 0x24541be811704ee 0x16a403b8207018a 0x6040ff825104ae 0x1b64514861100ce) (w 0x1e6441487430ba2 0xb8415a828f0f36 0x1c3a03bc2e503b6 0x209c1858077163a)))) (q (q (q (w 0x9e43cc812f05ca 0xaf424d82ff0932 0x72a03bc1f104d6 0xdf428d88130886) (w 0x38c3e4856e84f3 0x17e414e89e90de2 0x7c427987290d2a 0x9e42d842bd80ee)) (q (w 0x76c033898b03fe 0xb944138619056a 0xaf4097871305c2 0x126c24c87990dc2) (w 0x1dc390869503ae 0x292203bc1f104d6 0x279438c41f189ba 0x146c26e8b011566))) (q (q (w 0x9e641f894884d7 0x127451d813704d5 0xb7a135c077092e 0x12243a781db0f9e) (w 0x195409b859b0996 0x9ac32e81a10cc2 0x9ae03b8497093a 0x9ac39381f10cc9)) (q (w 0x2c0c524865e83e3 0x7c603b849f03e2 0x272a135c49f08ad 0x284c2cb860b06fa) (w 0x56c2cf42bd8c26 0xc2e348892302b7 0xb1c10389530dd5 0x110e14e80df1432))))) (q (q (q (q (w 0x110c2f984891435 0x125c24e82bd0616 0x7c41358799026e 0x24f416342bd80ee) (w 0xaf434985f50e2e 0x7c424b826b0f32 0x12e42d942bd80ee 0x1c8c582861b026e)) (q (w 0x1e6424b879b057a 0x127c03b81f104d6 0x206c30e41f180ee 0x13dc22c83110782) (w 0x12440a9816f0312 0xaf617082e5037a 0x28ec15e885f04f1 0xb8415582e5037a))) (q (q (w 0x125c213849d03e2 0x7fc15e42c780ee 0xb1c17282e116a2 0x1dc24b8427093a) (w 0x28d455942bd83e2 0x1e6424e8b151492 0xaf43cd8aef02ba 0x1dc17082e503b6)) (q (w 0x19c50a42bd83e2 0xb1e4bf8a0312a2 0x1e1c4ba87fd1029 0x2bac15c430b8712) (w 0x110e17082e5037a 0x110a0adc15b0d21 0x7c403b82bd04d6 0x296a0f8c077093e)))) (q (q (q (w 0x115e0f882bd855e 0x1c62265c12f03e1 0x28ec0ad8a15107e 0x7ac2d7415b926a) (w 0x2c643cc815b1652 0x1e6451d849d15fe 0x1dc24b807708ae 0xb8415a827882b7)) (q (w 0x1dc2658a3b1546 0x56c09584570f32 0x1f2c42a415b83e2 0x9e622c83c10786) (w 0xdd406d8a33166d 0x100c02d8417020a 0xf141e887fd015e 0x81c13c8455097e))) (q (q (w 0x2c14513427985fe 0x289a279c6970783 0x13cc13c869315a6 0xbfc24e8aad126a) (w 0x2ae412b821f018a 0x54c0b782510312 0xa3c15b82b503b6 0x125c17082e50922)) (q (w 0x22bc18342798f32 0xf2440d892089e7 0x9e403b459b8f0e 0xad40ed82c684f3) (w 0x127409582e105ca 0x125c13c885f1346 0x115c3cc84cb02b6 0x1dc24f81f100ee)))))) (q (q (q (q (q (w 0x56e4f285b08257 0x1c6a0f8c6e1026e 0x198c390849702b6 0x217c5a1415b8dc2) (w 0x12740f8815b05c2 0x198c39084970e36 0x72424b8aae82b7 0x4dc2d881eb0bc2)) (q (w 0x56c34a81d70e42 0x4ac03b87290cc6 0xb844dc8b4a84f3 0x186437089e50b62) (w 0x198c390871b093a 0x1ca40ad86951546 0x4ac03b8279092e 0x9e60f585fe82b7))) (q (q (w 0x9e42d881370885 0x1c8424b871b0d2a 0x56c135812b0cc6 0xb8442f8b4900ee) (w 0x1a5413c85b1026e 0x56c24b826b0e36 0x4ac39080770cc6 0x215203bc077093e)) (q (w 0x40b4412b8c56 0x4fc29d820f0a92 0x10ac21780a28003 0x6cc11681790002) (w 0x2854218827b039a 0x104a000c0e9032a 0x205c44440a386e2 0x177408e8596827f)))) (q (q (q (w 0x183208ecb3f10a2 0x22a0adca21141e 0x75c000416981c6 0x7220d9c06702f3) (w 0x2116c9351426 0x86c212400180ce 0xad610389ba84f3 0x277c12881cf050d)) (q (w 0xdc61388960858f 0x10ae31485810b76 0x10c62ed8a610b85 0x10a42c681d5109d) (w 0xbfc10e849512b2 0x162c2a984288887 0x1a0222bc21d10b6 0x2ab2265c1d71472))) (q (q (w 0x126c38b453b85fe 0xa2410d81448a93 0xa0412945538516 0x1786194831a8503) (w 0xe7c18183a91389 0x23ec2a943a99232 0x115e22b853a8aa7 0x1b4a29dc4cb0a35)) (q (w 0x102e511860d0816 0x3141ec83c9062e 0x18763cf892e8bff 0x16da331c48912f9) (w 0x42a332c61506e2 0x243458880af056e 0x2342085c305025e 0x1ff443a83c9072e))))) (q (q (q (q (w 0x283c3e342b7801a 0x1ba420486108e27 0x1bcc204861a8e87 0x1a2438985ec8f8f) (w 0x1f1c57184090dd6 0x24506816d0216 0xc04058831711fe 0x172a085c0c5056e)) (q (w 0x199420486ed06e2 0x283401282f1021e 0x1c058810b0fe6 0xe0c18085ff0f4e) (w 0x31418b88ff056e 0x1ffc1cf89f50942 0x314205891f0012 0x183c20486e6804b))) (q (q (w 0x102a012c0250217 0x9601282b78932 0xbc62aa84090c65 0x13fc12889671155) (w 0x2a040084301825e 0x40409682030386 0x1142408437080a 0x102022c355009e)) (q (w 0x40429884371502 0xdcc03581390806 0x177c20c8301008a 0xf0c3b98869110a) (w 0x131c31d8439077e 0x4c20580c10986 0x162c01280c305e2 0x1bb420486148083)))) (q (q (q (w 0x1a244cf85a6808b 0x70e20486eb0cae 0xf641e883bf10a9 0x4c1cb8a5e8407) (w 0x102430e8688862f 0xd560f487c715c6 0x80c18b80a30789 0x9406182f10816)) (q (w 0xadc2c540a38216 0x2b8a051c0a3062f 0x18fc09781370386 0x13f43d388e106e3) (w 0x104087821d097a 0x144425084190c7e 0x3044b980450a32 0x1dcc24c82030f8e))) (q (q (w 0x42c00980a30c56 0x9406182f10816 0xdc41aa87f28083 0x128420c863f021e) (w 0x20e41e2830f0a62 0x18ac3b984990082 0xbc4009840b0406 0x42c02280250186)) (q (w 0x10618b80a30f8e 0xf6426484f10f4d 0x23a426280a3879a 0x2852101c21f073a) (w 0x70c30986031426 0x1ac417863f008a 0xef41b984a100ba 0x1e1c1cb83070692))))))) (q (q (q (q (q (q (w 0x80c178810b0fea 0x940208743008a 0x12844178370804b 0xd5431f41c38f8e) (w 0x70c3f984a1105e 0xc1c40d8531021e 0x42c0128045072e 0x9602087870fea)) (q (w 0x9426080a3078d 0x1043a180450932 0x1dcc1cb87f0804b 0xc5c01240a38706) (w 0x1043c3810b0146 0x87c1ce84c6804b 0x96012840a8083 0x28e308888f0c2d))) (q (q (w 0x224c05184090ddd 0xf34051c0450e86 0x1bac20486128387 0xc5e20485a68407) (w 0x70a1aac3d710e1 0x70e3e387a7004a 0x122422e8511113d 0x1f1c3a187a70386)) (q (w 0x185a0e1c203008a 0x1f1a1b8c6ef0812 0x1143d381c314ee 0x70e101802506e2) (w 0xed41d6880d1109 0x70c1ec88830672 0x1264012840b06aa 0xbbc1e240258816)))) (q (q (q (w 0x5c17841c385e6 0xc5c50942ef8026 0xe32178c04503d6 0x285430143178662) (w 0x26e04d825486ab 0x72a012c49d0049 0x2bec42243bd83d2 0x1a1a213c4270292)) (q (w 0x10de30585eb1376 0x232a012c0250815 0x10243384519872e 0x28a012c0250c02) (w 0x1e9c205849d096e 0x12243df87428147 0xdd4022849d0813 0x102c28882030146))) (q (q (w 0x28e3e382b70f4e 0x13f215bc49d0815 0xeb440644b79616 0x70c2ffc77309fa) (w 0x2214205810b07b2 0x3417740a38146 0xadc3f5874285df 0x25cc13283cd008a)) (q (w 0x9444287a707b6 0x1efc3d342b78826 0x1f1c3a188590912 0x1143fe83971196) (w 0xadc1ba83830ee6 0x42c20585110406 0x102c24c80a305de 0x1c1c36683068147))))) (q (q (q (q (w 0x70a15bc3d907ae 0x18dc022438387b2 0xdc43d383f70406 0x102c24c80a30f8e) (w 0x4dc17884a686e3 0x117428886630fe6 0xbc602284890f4e 0xf341ed84f512e5)) (q (w 0x145428882f10832 0x1e9c022845d004a 0x12843a1863f0f8e 0x96101840b093a) (w 0xe5c3e388cb0811 0xdd42068773008a 0x28c2888203004a 0x1e9c177810b0816))) (q (q (w 0x96205849906e2 0x112085c9f709f9 0xf641fb851111de 0x80c05187c7004a) (w 0x259a012c40b0932 0x47c3dc40458252 0x16b409185d48147 0xbbe48082d88407)) (q (w 0x33406780a90061 0x167448886788063 0x25a434b40cf8cde 0xbc62f286910d26) (w 0xf121b8c3db0829 0x5c48b44098652 0x19da205c2f505e6 0x14742a3440d89c2)))) (q (q (q (w 0x1446012851a89eb 0x13d228ac7d70cd1 0x147439144f589c2 0x22c379461d8a46) (w 0x1bca31bc71d0dc6 0x2c94375463f9676 0x199656685b28cc7 0x1a4434b895b0bc9)) (q (w 0x180c389c6890d0e 0x18de31f86368e87 0x1a7c35382050d5d 0x17ca31fc6a90bce) (w 0x81430a47a78116 0x81630686130bba 0x25c23dfc90105a9 0x288404547c7871e))) (q (q (w 0x147428f87208f93 0x46c08a85948f9f 0x172c244882c8faf 0x8140888b410ba6) (w 0x1834485860a8fd7 0x1fce012888a8fe3 0x242a3ffc0610b65 0xe3c3f9481589c2)) (q (w 0x1ae601286b8902f 0x242a414c4e10b39 0xa5c578484589ce 0x75c3b0484f8d3a) (w 0x214643687d48ec3 0x17243b0c2710ec1 0xf641ed85210dc2 0x17aa42ec6e30d3a)))))) (q (q (q (q (q (w 0xf5c07385c9023e 0x21b636b869d07b6 0x179c2e181110c09 0x222e08c85b490e3) (w 0x19ba3f5c7eb040a 0x9437186e109ea 0x223e01288bc89eb 0x943e781d715b9)) (q (w 0x1a7c14b86629127 0x1036206871a913f 0x1fda457c02500ee 0x46434d485190a2) (w 0x2346595887e917b 0x242a2a3c0250a8d 0xe3c39e48e1954a 0x2864103856e91df))) (q (q (w 0x28843e4861311f7 0x24560128521052e 0x151a48bc08b0d4d 0x1f2438d851d115e) (w 0x246627385108f93 0x131248fc19514c5 0x107409549219542 0x24be27386709257)) (q (w 0x940eb87cf0a35 0x13ce11b84f292a3 0x100420186b9071e 0xfdc30582050c26) (w 0x1f3c1fb884e92a7 0x100c40b84f2909f 0x127c3cc495d8802 0x9d41fb8915922a)))) (q (q (q (w 0x245c1fb895d004a 0xfdc4a980e9109e 0x1ab426f86a4909f 0x25443f98abc922f) (w 0x162c3158855071e 0xfdc44f83f7109e 0x2b9c3ea840c909f 0x100c3a084f2913f)) (q (w 0xcfc4168aa50802 0x1d5457384890eee 0xfdc03b8951115e 0x254e012884f0f9e) (w 0x224e3e780771125 0x213e4278953004a 0x17c24a9c38b0831 0x259c24b887f1656))) (q (q (w 0x213c4a884df07ee 0x125c387495d804a 0x1bd40eb879c92df 0xc7435286350d76) (w 0xfdc24b86f701ce 0x254426f895d12de 0x125c352495d909e 0x254426f895d052e)) (q (w 0x3a4490495d909e 0xfdc14b84c9102e 0x186414b83f70a12 0x14263e7895d0d5a) (w 0x10a60ac84330851 0x254240bc1eb0fc9 0x1f3c03b84970eaa 0x14260128509109e))))) (q (q (q (q (w 0x98e13181630495 0x125c37484df12a1 0x142642785090de2 0x17d2427cafd0db5) (w 0x39a0b4c71702d2 0x1f54353472f8e5e 0x139c33749218d52 0x139c33b49518db2)) (q (w 0x15fc452495d8e1a 0x941fb89671442 0xe4e1fb839292df 0x15fc4d749738a12) (w 0x18142f380e901ce 0x10d44b98297053a 0x15fe012850907ee 0x25ce28f85210d51))) (q (q (w 0x23ec3cc457f8afe 0x288413a83f7093e 0x1e9a102c025040a 0x2884102884f053a) (w 0x127c3cc83f7092e 0x1062102c02504ea 0x1e9e09780e70662 0x14242bf8435040a)) (q (w 0x13e422684c0840b 0x13064b68614889b 0x15fc21a87a712dd 0x299a102c2050a12) (w 0x139c33c484f825e 0x202417248fb8e1e 0x25b6273859c9013 0x5a24b7c4350f4d)))) (q (q (q (w 0x15fc1fb896f092e 0x81428f86dd0a12 0x17d459588a482d3 0x25be01283f712ce) (w 0xf141c787f30c29 0x4bc07384190652 0x81428f816912de 0x14241fb857f086a)) (q (w 0xed422683c482d3 0x147c1c942058756 0x5a434f82970dda 0x1f442f643938a12) (w 0x220c26487a707ee 0x5a4376851f0dce 0x18da0b4c5090726 0xe4e0b483f7092e))) (q (q (w 0x242a1dac7f30c35 0xe3c1da450995aa 0x100420184f3076b 0x5a437983f70726) (w 0x259c46885fa8727 0xe4c2bfc6f307ee 0x254a3d3c02502d2 0x7cc20347d1825a)) (q (w 0x75c09684078b66 0x25d420348d18a4e 0x100430d88d10832 0x1b8c38581d70f4e) (w 0x1c8c35785270de6 0x101e0b483930e2a 0x1ca22bfc0250afd 0xed41e247a78c3a)))))))))) (q (q (q (q (q (w 0x4bc07384190652 0x1bcc38583f70afe 0x5a61c9840702d2 0x18fa1c9c86d10b9) (w 0x125c1c983f7122a 0xe4e012827502d2 0x1a7c2f682710145 0x75c1c986f10b96)) (q (w 0x28e0b483db07b2 0xe3c1c9c6b90df5 0x1b9c36b8237092e 0x5a41fb80a313a2) (w 0x9c408f8a4c8147 0x1aa439085d50bea 0x1a9426f8546876b 0x174a203c78f0d5a))) (q (q (w 0x15fe3f5871b0ec2 0x10f23b0c1151115 0x15fc3b0864d03d2 0xa5c3ea8547157a) (w 0xf6c13a83b5080e 0xfdc01283d90f1e 0x1bfa1dac0a302d2 0x173c26f82710ebe)) (q (w 0x274438386a30dee 0xf343c780a3076a 0x28e0b483db07b2 0x1b8427a851d00ed) (w 0x1f2444943b5804a 0xf641fb8497076a 0xed601280a302d2 0xe7428e80770445)))) (q (q (q (w 0x56411b87070852 0x1d542a34223804a 0xed43e7802500ee 0xf64051822313a2) (w 0x1c3a051c16904ea 0x18c3f2422389be 0xed649786e8846f 0x17ec0eb879f106d)) (q (w 0x1d7c132867e880f 0x187439184df00ee 0x1abc31b84970e2a 0x274439485db080e) (w 0xf341fb83d907b6 0x94051870b02d2 0x1ca457b87148147 0x996273867e82d3))) (q (q (w 0x1c32203c02507e1 0x4cc20c443d964e 0x290435444f58716 0x88c390457f8f22) (w 0x187659187068447 0x1b7231bc0c511a9 0x1c5a385c6e10a46 0x18523afc71b0a46)) (q (w 0x623c7c6190a46 0x4dc4a947918226 0x1d2e3a586a88f93 0x28c17fc38305fd) (w 0x214c10e88688147 0x179c42586048fd7 0x1a0241bc69d0d4e 0x1efc54d42f185e2))))) (q (q (q (w 0x11a23dfc0250afe 0x11a6549890504de 0x217651f89d30b41 0x1cfc3df8469106d) (w 0x191c2ea47bf87ee 0x191e48387210bea 0x21b638e884b0c35 0x2482445c6e30bf6)) (q (w 0x191e445857f0c8e 0x277402582790289 0x191c14787470512 0x10143df821d0f4a) (w 0x28c178849f0162 0x2a6a323c96707ee 0x17723dfc0250afe 0x21c43b085b7023e))) (q (w 0x146a323c647023f 0x242c2f542bf857e 0x1fc41f880e10ec3 0x21c601287550a8a) (w 0xe3c43884430fd5 0x191c2c588551127 0xfdc05182f10afe 0xc8f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909093241120251830303),(2,1338782645162543749576811622776838),(5,9187347847351838892209),(8,1026919682631073931),(10,136905439453353),(12,657604719695413264),(13,138851822311333313209921278889463568990242),(15,70427603630808318149271692),(16,62871485144761566481203340),(18,95),(24,9135366580454382876364234625415968725275754283025),(32,133605830877331),(33,66497856896835771717288075),(34,121509525069977),(54,932325396946477086),(55,932325396946477102),(57,932341339932188702),(59,1116998822741934174),(60,1026919683100868776),(66,1121529913046163637),(67,8154384215269987958920),(68,914334090999971996),(69,481935743771074586),(77,7822243737254594003093),(78,516126),(81,133605495521339),(82,134704335896755),(88,133604085973038),(103,7600878292672333750326),(114,122407096840658888262115334),(115,1026942224498704541),(117,129204831051806),(125,12507189738243388162054),(132,7600761188634916823101),(133,9187568546275850387656),(134,292170473846255545673081675803),(142,85772108693537),(143,105563586494497),(146,1026927378205712529),(147,106115489833113),(149,1117026313419071698),(159,1035928531555983534),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,8486326532155951661190),(173,10469466139),(180,74961886894909843357425726),(187,7158183480145871257746),(188,2312459644815663473045342135771150),(193,900811744359817350),(195,752135225852944398),(198,616547338535794468622944296999),(203,2170465435547780508135207559380998),(204,2150183021712667094620374800023562),(205,10994736881380184383498),(208,95663820357678),(212,124806113878154),(213,1053944579064422538),(217,2312459644815663563120083932143647),(220,1026919682966642856),(223,869291496716894349),(225,1769667),(235,516155),(240,117269494144196338226946082),(242,544997684566941737),(248,5030547671338411052825700616462383),(256,99517682008208),(257,684626315714240545),(258,9187573050425233572053),(260,562982392705753130),(261,2028404386284037923462673126735878),(263,282280554095039643588122443794),(264,2312442300355490579888528234397714),(273,136354877857904),(274,8929070911221921120426),(275,1121530459916198038),(278,7600707110802691538974),(280,4612100385331395076128),(283,3800385093794521276433),(288,2596443078644095970021955156049946),(291,40377896820013243709394736621514317862),(292,4353683833214512390166),(305,36574359938848778159988758),(306,100063880601703),(308,8194393095520625958989047787683869),(309,9150679562275935183031),(311,4464621008333423632416),(313,2434136757675242939008448914014232),(315,32989308665898),(316,12550856851),(317,32989308600346),(318,32438948806682),(320,851283146192412822),(332,8412710708042062643357),(346,806213056735731741),(347,119311240364152),(350,12953542813),(351,576525629798228023),(354,105565600006207),(355,564557484327561832542917460136),(356,486447589735653418),(361,4722659249834531618863),(375,614073271218727776875710906400),(376,8633941019889576411194),(380,14794739153262386675778),(383,1990851),(384,616563660953180982291597770913),(389,1026935624744222865),(395,1121511220006453392),(396,127008090022023),(397,1035941177416278150),(407,3948017612972643278879),(408,16711819465),(412,9187568546275514810568),(414,2332724720236450689190755142156294),(418,12175256455500821782538),(419,12175328513094859710474),(421,128656552321162),(426,6862670706971515273230),(429,1090000867967975594),(438,355825057190371342),(440,14765260953),(449,2040003),(457,8634107601394380456015),(458,1522279351851835410),(463,133055135768722),(467,921064870356481043704182112306),(468,8929260072849483382918),(471,972878135564664985),(472,1026942225639678146),(474,126456051982426),(478,4169256928722152636430),(480,70729023194730019282083854),(489,38690238431652201280004125),(490,14295441555),(494,136905439699145),(495,8412652158497255063705),(498,1026941674339901585),(502,136904701452441),(511,7121294495048122335393),(515,50583642456090),(516,118761350373577),(517,133603750527158),(518,1117021362663121002),(528,37783396502000237560561704),(529,194621209395299),(530,12282380435),(531,8634098652475416461446),(532,136355751174322),(533,475414919653802221417068355616),(536,58034047660639804729851928),(538,16711983320),(539,7600896313669322391602),(542,1117021365884346474),(545,1117026310801514671),(549,891353100413998297987756130342),(550,75264635376620353927921863),(555,614091710215434752724690944134),(559,4612231016111887999049),(560,14027399318),(561,297137347494716228791800496162),(562,4612203964823819771933),(564,5030584813167141975910279304044576),(566,128108541313192),(573,127005875388591),(575,13060808273374600577066),(576,1026942225236975816),(583,7121294495048122310817),(584,869290396869722256),(585,277331515939561726010775109666),(586,1859759),(600,14161469587),(602,563012082808250445),(603,1121529363626131663),(604,4169243409676597714961),(608,128651249950750),(613,12886425663),(616,517946946456313882),(619,136903694917813),(620,136355885326525),(621,11677474879),(628,14352107386729908715574),(631,38690238458687544080433209),(632,544999334170386520),(633,73450766910244858015350978),(634,118760745934993),(635,8523422685585472848022),(640,136902151168153),(644,74960116007478767240470590),(648,8590901310),(650,9150449851754151936057),(652,1094501717541298383),(658,544971292731113504),(660,14905550244087023403072),(661,270248416054075421),(662,14315123789751604543522),(663,12953493661),(664,8412688189493700214941),(665,810743601982406702),(666,15089887040847405711394),(667,3318029),(668,1053955570891857998),(669,864793391627419742),(670,14647165183078376472610),(671,14794739135668052885538),(672,277328795044833386145847509058),(673,14757935756351518851126),(674,12886392895),(675,8590901307),(676,11744968810),(677,3186987),(679,4464643552723060965414),(680,98967590600828),(681,58639839069354977142194310),(682,80273610948638),(683,136127569817955574348880391086603411529738),(684,15053083661530871676982),(685,3187043),(686,14942313105852063088706),(687,15052993570294320398402),(688,3187019),(690,3318091),(692,38688024583653881232490513),(693,1751962932847730706),(694,3252563),(695,4929066279031579845472555744329754),(697,1035908187906162790),(698,3252579),(699,73148424621736776397291639),(703,16644571265),(704,80273610948720),(706,702641815480746012),(707,1116972981198831736),(708,1053922586415644778),(709,15705358563),(710,133603213631654),(711,9187451442787652133043),(712,118761216123083),(716,9187505488733436240066),(717,8523422701530337509526),(733,684627416971264024),(751,136905506881717),(752,1035942827086372998),(766,3948026620171965292558),(767,9187505488183680426178),(782,136354878759031),(783,4169256924873861890073),(784,102816552321087),(786,837749804301860922),(788,864771402066083904),(789,133605831188693),(791,927821796849270862),(793,80273610948698),(795,118760746180743),(797,133605831123122),(799,1053947876390469691),(801,4612194984015730270287),(803,337600488032574003407831452934538186129499),(804,136347428249630),(806,562985691509030944),(813,1035907085977919535),(817,1053911038456184892),(818,43525904807622518130728991),(859,707150362641645626),(860,481935743771099215),(864,4722659249834464370713),(901,136353267327054),(904,136355684073591),(905,8634004070284359319583),(917,1022385842474016842),(918,864786795631353905),(919,75264155693714945510752413),(920,16711917781),(921,123617277192009961460531234),(922,2287612463763440263185),(923,38688024583651682209234961),(924,4353895526037841174575),(925,102816283074587),(926,562999986703556637),(927,105565331505215),(928,950311204596441162),(929,1053955574985883706),(930,103366643630123),(931,1094478076094898346),(932,4169256928722756689952),(933,864776897878794299),(934,105565599940671),(935,37783101309046415134425105),(936,1026932878515314823),(937,102266795728959),(938,136354878374007),(939,32341053336695239856087057),(940,8966153560996902494342),(941,8965991420966902775942),(942,544997684231585830),(943,136355146375274),(944,62265435670830029474349084),(945,16712007833),(946,4722659249833994616863),(947,4722659249834732945440),(948,12214837311),(949,80273610948732),(950,869296994744795292),(951,33853022344527157685223464),(952,105558351282222),(953,1026937277300465858),(954,35667554709024130031992854),(955,1117005969500332110),(956,819735405792378934),(957,16712106137),(958,136905506521255),(959,136351656632350),(960,106115422896301),(961,846779546229497995),(962,136903694721205),(963,1597590),(964,12215238719),(965,1117025761380720704),(966,1116998272918937664),(967,16644055070),(968,44131105699797611298676765),(969,103916131229862),(970,8633923006042299809964),(971,10201604120),(972,102266259095598),(973,12483674175),(974,170161290326065379612711287315088955375650),(975,85766269542459),(976,8486340029205837258813),(977,16242057417),(978,12886327359),(979,16644055164),(980,4722659247634971361311),(981,563013732679778364),(982,216198623187427342),(983,1035923583082487942),(984,1035930179346415643),(985,869297544702107818),(986,2040037),(987,102816619372691),(988,4611978786491785805853),(989,134706416558269),(990,38689795484595757036863505),(991,1116998272918487102),(992,4722929496602325114972),(993,103366642786347),(994,797171222059499534),(995,972877585271898195),(996,118760746262673),(997,118761551675549),(998,136905439903924),(999,16644055165),(1000,118760745967761),(1001,1089973376687399081),(1002,563012083009683516),(1003,702640711069343775),(1004,8597052035343395922076),(1005,9150422825756194070571),(1006,995365894782615660),(1007,576525628791447583),(1008,864757652734271518),(1009,4169243409676597600270),(1010,463901001410535438),(1011,2040040),(1012,79169199677487),(1013,614091710215610409055291891886),(1014,864786796167815192),(1015,1094478076094898330),(1016,927811899901853726),(1017,414381199000559647),(1018,13893181590),(1019,563012083009585200),(1020,7084252354570109820987),(1021,614087779582941778578738987064),(1022,125358889861314),(1023,648586521364127759),(1024,1121521666105114818),(1025,8412710711890152063111),(1026,16711876713),(1027,544997684567400496),(1028,1121515067424448672),(1029,563012083009781840),(1030,118761350373583),(1031,118761350357152),(1032,106114617548957),(1033,360331405596811281),(1034,4722911468457638215735),(1035,4169428061659701846030),(1036,1094477526070509718),(1037,14497194144),(1038,4722911480553876881456),(1039,7600707126196861001766),(1040,1094477526070542490),(1041,119311173083314),(1042,106115422855322),(1043,12953428128),(1044,819734305139777552),(1045,75264192533108764002975804),(1046,4722929492202801815581),(1047,133603213631638),(1048,37782879889577333607358493),(1049,136905573867689),(1050,56523849531263103133171773),(1051,70729761370791071592439872),(1052,1094498968359362743),(1053,4612095881731566354463),(1054,120960037953681),(1055,576527280475193406),(1056,16711827606),(1057,37783396267791064020287513),(1058,4722830403664345546807),(1059,531486884745453630),(1060,563012083009732682),(1061,3948017612972643049501),(1062,481939042305957930),(1063,9187505483784627167389),(1064,58336574317521527745773648),(1065,1099011914909311159),(1066,1117026313418997970),(1067,508950193568473105),(1068,16712098005),(1069,8966176068551893532811),(1070,475412501027287136226008105007),(1071,106114214789265),(1072,1035925232752582790),(1073,37783101309053012204290077),(1074,13758603409),(1075,38690238206454624839532573),(1076,74962440756647601322213550),(1077,12953551001),(1078,8633634723433506529309),(1079,562999985160208413),(1080,41210733333630563284451176942377066578),(1081,3468402267056396263453),(1082,14497235079),(1083,133602676686911),(1084,136905506881749),(1085,106115422748829),(1086,9187568541327712329888),(1087,8486475166888452751554),(1088,9187451396604002402396),(1089,2040052),(1090,16711909584),(1091,118761551716560),(1092,1035928531555958952),(1093,8634004053789537697883),(1094,136903694917843),(1095,414381198463688733),(1096,133055404212422),(1097,22655985232267949261406430694083347456702089494619),(1098,106113676853264),(1099,1099011915244781735),(1100,136904701575337),(1101,136904768463029),(1102,106115422879917),(1103,74962034712057364546814012),(1104,698109625463693394),(1105,8486461656089570640066),(1106,9187514492084198899906),(1107,9150675060328057667634),(1108,4722929496600848326685),(1109,128108541313191),(1110,1121529363558727847),(1111,9150639008984205287530),(1112,117112150016144),(1113,15503015966),(1114,12282380441),(1115,133603213631641),(1116,563014830916116542),(1117,4611978784841914384401),(1118,878307482668359705),(1119,136355885252797),(1120,133056410878153),(1121,95668317397055),(1122,12953452605),(1123,14295892128),(1124,869297544366366874),(1125,127008090243279),(1126,1089975025887764626),(1127,8929066404873044705419),(1129,846779546028187787),(1131,75264561531073072463200424),(1132,1121523315305275545),(1133,136903694885065),(1134,134706416484541),(1135,117109666349102),(1136,614073271366301743760179445788),(1137,8966153550553756844200),(1138,16712007881),(1139,123616834470152191827386402),(1140,133605159788691),(1141,1094477525197996179),(1142,100617260753031),(1143,950328246959071261),(1144,133055471313042),(1145,73449401725068866288173190),(1146,12953452697),(1147,116009685147786),(1148,118761148563591),(1149,126456051982448),(1150,770149624362426382),(1151,13288808598),(1152,1116992773347090489),(1153,1058448728716075162),(1154,8154384218563153469494),(1155,38689795484596856615723040),(1156,133053121749022),(1157,576525629597016126),(1158,106115020095645),(1159,1094478076094660755),(1160,508963937799643153),(1161,972886384183664778),(1163,1117019164310954048),(1164,70375656898615),(1165,4612194960923368357905),(1166,127005875363990),(1167,32341680553021391126257695),(1169,837748699420827695),(1170,9187451394953929654320),(1171,1876088),(1172,11031603344631304355874),(1173,1117026313083437155),(1174,2914864813214439620625),(1176,68916926151805774565998749),(1177,4353954082181329248306),(1178,113259361722383),(1179,4722875446807444717585),(1180,38689795484593557208301599),(1181,927843788289327131),(1182,102265051283483),(1183,8658059329),(1184,563012083076890704),(1185,972894081704886427),(1186,7600923311624432263215),(1187,927847080649941007),(1188,1089970077414260850),(1189,8412584591307564245127),(1190,564559297937638673671957897362),(1191,98967590600734),(1192,1035941176207663182),(1194,864790096045736000),(1195,864749957629435968),(1196,1099011912761753775),(1197,4612167953620597465117),(1198,1053968768856678506),(1199,118761484189852),(1200,508942495779250208),(1201,106115422920864),(1202,105565330817087),(1203,14832705692),(1204,4612194984015327404061),(1205,37783396492999086156800060),(1206,819734305005428752),(1208,972892980448002194),(1209,12885958781),(1210,1026937277300359313),(1211,1121529363558719655),(1212,14496825425),(1213,14496178209),(1215,1053941280395296874),(1217,73148498561853053369696456),(1218,995365894782615612),(1219,563013732679901244),(1220,128106997809320),(1222,106114617516192),(1223,128108541386920),(1224,117112015798416),(1225,990910679573184656),(1226,1053910488633172043),(1227,134702456807590),(1228,8597218685024296616130),(1229,7121168354119737008158),(1230,1094503367748239538),(1233,869287097797943326),(1234,9150512902143969075257),(1236,4722875449006535221265),(1237,4612194984014522097681),(1238,68915671624569631903293594),(1239,16711827657),(1240,1026919682631098536),(1241,7121262966551994310710),(1242,8412706208840481783968),(1243,1026935077941559456),(1244,4612167936026263937053),(1245,562982392370028573),(1246,563016481593081918),(1247,292759817121046542),(1248,103366643605651),(1251,1121530459916198055),(1252,8633945524040772264110),(1254,9150679563924799938729),(1255,11677958207),(1256,1026942225639555229),(1257,4612194984014454849553),(1258,8966153550553756868782),(1259,4722929494952654995504),(1262,10470252679),(1263,8412557571359201657000),(1264,106115422871725),(1265,134706416476340),(1266,4612194984014454841361),(1267,128656686153840),(1268,1116978477884440669),(1269,7121285486199667286183),(1271,68915893003520062491336849),(1272,851249056633938012),(1273,106115489980585),(1274,133603213631623),(1276,8412557571358731862166),(1277,8412557571358731853959),(1278,1121515067021893802),(1279,4722875446807444709393),(1280,8596759261228663439377),(1281,927840490828922958),(1282,842270998262898835),(1283,1491007),(1284,8486430115490425069607),(1285,1103498469489172659),(1286,12282282119),(1287,85765866643483),(1288,15772155967),(1290,481917598943272974),(1291,216198623187427345),(1294,102266795712559),(1295,133056343490679),(1296,85768014356507),(1298,579418204780306353283685335054),(1301,3800277003555106447374),(1302,8633724777281158995983),(1303,3947868970543292342289),(1304,9150620988537844391975),(1305,32989308665882),(1306,355810761995763743),(1307,4722659247634904244241),(1308,532543),(1309,516143),(1310,270248416590946333),(1311,105562780344367),(1314,106115489980561),(1315,118761350127763),(1317,2596457950851595143241837526319152),(1318,562985691509096480),(1319,118761148645521),(1320,8412688181794434162833),(1321,4722659249833927499793),(1322,4612194960923368349713),(1323,4611978786491987329056),(1324,2596457946619469236292358288793626),(1326,8412692693643553161369),(1327,8412706208291061620930),(1328,4612194960923368480800),(1330,75264044981717607803781277),(1331,9187505483784626897053),(1332,941321049181347888),(1335,68916741652839290323050641),(1336,9187505490382368030880),(1337,21270061819107070148457194730278756366),(1338,355820107844632593),(1340,7084391996402779259034),(1341,6862891436129948917787),(1342,819690869933613073),(1343,136905506840755),(1345,1103503417291497651),(1346,1121529362955043005),(1347,8412526040113757782171),(1348,7158160957197448724614),(1349,1026921332435419304),(1350,69520835231394479655624751),(1351,38690238206446927184388125),(1352,74054676251068184176828552),(1353,85769423691837),(1354,85772310036623),(1355,61574731767835),(1356,85769423413275),(1358,8412557569709464420508),(1359,576525628791611454),(1362,1116992773615968284),(1363,1094501715594895529),(1365,6863008500583537827867),(1366,873798942822842502),(1367,9150639005139001606187),(1368,35968457975834282608156703),(1370,927784408554381371),(1371,61577013731387),(1373,4722659249833994739744),(1374,136354877857822),(1375,98967590600816),(1376,27203930336646697224339496),(1377,136905507012789),(1378,126456051982451),(1379,7600810738675104481327),(1380,70728875710867016419557407),(1381,58332958458409217020870670),(1382,4169446095851568226321),(1383,9150620988538381647934),(1384,136351656632410),(1385,1053944574902657067),(1386,136351656673399),(1387,927843781712404495),(1388,1053968764628787306),(1389,927820693310414895),(1390,9150404786067172180030),(1391,1116994974384054330),(1392,576525628791570463),(1393,8633913981797057028126),(1394,1053944577855447070),(1395,136351656632432),(1396,1035927980054863896),(1398,128656685768782),(1399,1089975026156232870),(1400,8634004038394227310652),(1401,810746350761476216),(1402,73450766806648320878297208),(1404,1117019163908300858),(1408,1117025758159495184),(1409,136355683164272),(1410,1053944575707963435),(1411,126451824091248),(1412,133056342974576),(1414,127008090218646),(1415,1089999768120123498),(1417,8486371572000851640494),(1419,56220806559242787257540655),(1424,106115422920880),(1430,4722659247634904252433),(1431,134156727894211),(1432,4169175850733646520334),(1433,70729023284802011896602667),(1440,85772108431393),(1441,9150454359204419666040),(1442,8929093430319905046642),(1446,9150233644879191466009),(1447,684613671666475032),(1451,102266326073402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b2084c1090dc5 0x11a416b486d854a 0x22dc2bf83f7106e 0x127c05888c3147e) (w 0x224c43f44698266 0x15fc4b384690b16 0xbc432383db080a 0x2b52234c3f70146)) (q (w 0x2122449c511113e 0xcfc3e081ef0842 0x17e42f982a30a4a 0x2a4c084886d0bf6) (w 0x188441b8893120a 0x10ec45b857f07ee 0xe3c1d788708843 0x259c234842110fe))) (q (q (w 0x191c1ed84050afe 0xebe1fb80a305e2 0x184c210c9690c29 0x17aa234c1150c36) (w 0x188441b846911c2 0xebc45b810f0afe 0x28c1fb82f10c8e 0xf1422a887e875f)) (q (w 0xebc1d5862b07a2 0x1cf430143af92ce 0x1496012853a88d3 0x149229dc3ab1145) (w 0x125c2bf80a315f2 0x15fc5674525875e 0x191e012849b0f4a 0x1fac24188a11041)))) (q (q (q (w 0xe3c24d83f70c8e 0x1494207887f004a 0x259c1d784970a76 0x1d54310851a8907) (w 0x257a323c0250afe 0x259c24b853b0906 0x208c2624837875e 0x20dc323821d10d2)) (q (w 0x125c29d85250936 0xebe2418967075e 0x1832241c2c1120d 0xfdc3314525822a) (w 0x1a7c37985ed054a 0x14942414647875e 0x191c376849b0162 0x1bcc2f6869f054a))) (q (q (w 0xebe4b3857f075e 0x1d82292c0a30e85 0x4aa323c7f10e7a 0x20a2095c3c508aa) (w 0x1ddc3bf81f1159a 0xe3c32388af15ce 0x1e2444587cf0256 0x2c41fb840f026e)) (q (w 0x14420f8c967093e 0x7c613581f10c42 0x4ae1d583d10255 0xcfc3a0872b10a9) (w 0x2b544578ae70eee 0x9ac09583f703e2 0x1f3c3d341f1804a 0x191a0f8c1f104d7))))) (q (q (q (q (w 0xb340b4440f8ed2 0x103c371861b0cfe 0x14ec3aa8855071e 0x9ac0f880770b16) (w 0x941d7852512ce 0xaa422f8ac082d3 0x133c26681e50cc6 0x101424487c1069a)) (q (w 0x127c09586ed0162 0x1bac2f6896707ee 0x4ae37986f10a3a 0x198c2d3828f1489) (w 0x128c22e880b06fa 0x1bac09586e90dda 0x5a436986f30de2 0x2b3a095c3af07ee))) (q (q (w 0x9ac03b849b0f12 0x4ac24b83af004a 0x5a64508a788257 0x79637985210d3d) (w 0x1a2434b84690bc9 0x17ac39e860a83e3 0x17cc39e8612869b 0x941f7834d067e)) (q (w 0x14e4084850a869b 0x16521d7c9730d3a 0x103e2f985f513a6 0x1aa422acacd0b41) (w 0x103c43386a70c0a 0x222c4b98a3f075e 0x19bc08486c0875f 0x42634e85c90c16)))) (q (q (q (w 0x1ee42ea825d0cf1 0x24e222fc2a50906 0x178c2fa85b504ba 0x181222fc45f0bba) (w 0x179c353846992b6 0x222c4b9810908be 0x21c0de87468213 0x3c454380470096)) (q (w 0x23a418c8a79006e 0x42444c85df043a 0x1e9417883af0266 0x28c1fb849f0162) (w 0x1014087843512ce 0xde09583d9040a 0x1a7c37589690dd9 0xdc023c6f30bda))) (q (q (w 0x5a4178403787ee 0x1354452838f004a 0x22941ec84fd097a 0x28c1fb8037008e) (w 0x167a01bc12b12ce 0x1a443498603159a 0xdfc23140478d0e 0x14143fb84a70466)) (q (w 0x1eb40c8815f14b2 0x2b6c2d280e10392 0x14e436e860b0cde 0x28ec31685eb0db6) (w 0x1852043c025126a 0x42601287171062 0x8b44b8818f11d5 0x22c425838f01b6)))))) (q (q (q (q (q (w 0xd320b4ca3b069a 0x204c18483c5071e 0x5a42d5861306fa 0x7ac20741698212) (w 0x5a60b485f50b2a 0x5a436e851f010d 0x13ac445804715ea 0x27942d340478876)) (q (w 0x1b4c37986eb0dda 0xf6424f80b1008e 0x1412023c135026e 0x199430d40878a3e) (w 0xd34371871d0e46 0x21e244808682d3 0x5a437986eb0dda 0x13f445284c9071e))) (q (q (w 0x257c01b8137008e 0x259c05183f710b2 0x185201bc12b07b2 0x11e39e82a50906) (w 0x5a60d380f114f1 0x1a0434b8973008d 0x28c0b486890bca 0x11e4b380b1021e)) (q (w 0x28ec33c818d0399 0x6360b3881e82d3 0x5a43d587e30b65 0xa3c16d84ff0316) (w 0x67c07889b10512 0x28ec49a81f1034e 0x2c402381370602 0x12ec242849b031e)))) (q (q (q (w 0x13f426484d5097a 0x1204202895f06be 0x229429d838f073a 0xf6421a8037092e) (w 0x28c1fb89670256 0x8640ce8078806f 0x1e65238970808f 0xa22078c8d311e5)) (q (w 0x2062023c28b008e 0x512095c175018a 0x1d1c3f7804b01da 0x5d601283ee82d3) (w 0x251c35287e50cd1 0x100c4e884f28323 0x24ac32141f18802 0x1a5c34986b9071e))) (q (q (w 0x8161fb86870d22 0x2bc210cc8a10511 0x1e72116c025106a 0x1a9c38b83f10e76) (w 0x1afc31c86f90e36 0xc7411685090d72 0xfdc21984bf01ce 0x8b6012838f0afe)) (q (w 0x7a4137897b0fed 0x1b8436d86dd0cde 0x8b2178c6e30d3a 0x2734008422d8e7e) (w 0x109c0b482b10566 0x7c4188822d0256 0x4624f843301ce 0x7c636b89d105e1))))) (q (q (q (q (w 0x28fc116c93511f9 0x40407e812d0516 0x8b6116828a85e3 0x3643df890105a5) (w 0x3bc116828f0206 0xcd451f84591226 0xbc420c89750666 0x127c39f81a10afe)) (q (w 0x39c18880110802 0x7c41c9802513a2 0x127c1fb873f0342 0x10040088855071e) (w 0x13640b441f1804a 0x440f8812b10a6 0x7c607681488023 0xdc05180110409))) (q (q (w 0xf6421a872e8023 0x3b40a28286840b 0x3c646980f10eb6 0x420f8c0ef03e1) (w 0x9ba008c037040a 0x19c430685cb0232 0xc4437386370ea2 0x940b48adc845b)) (q (w 0x195c26d822d13e2 0x100c4e880e7093e 0x1a7c37986e707ee 0x1bc40f286ed0dd6) (w 0xa3c33141e58d12 0x4410281e4845b 0x2052008c0370146 0x1a543cc8667143a)))) (q (q (q (w 0x21ec012826b0d0e 0x9ac0978077093e 0x4401b80a3004a 0x10640ed8a6883cb) (w 0x1b9c09789d105c6 0x1bac37682f1855e 0x28c0f286f30d12 0xdc1028011006e)) (q (w 0x1a1c35c86908023 0xafc33741e587ee 0xafe012826b0d3a 0x1d5415f85451215) (w 0x79413580f113ea 0x162c3158855071e 0xafe05180370022 0x1d54310890b15e1))) (q (q (w 0xa3c08084d910a6 0xc062c5826b07ee 0x1a7437085391519 0x6843aa890b0dc6) (w 0x9ac15f87a50fd6 0x21541c781e50602 0x28c008858b0c56 0x144215fc025006e)) (q (w 0x3c44fa8755140e 0x19ba180c2af04d6 0x81c4858a09021a 0x36c1458289031e) (w 0x281c3f881a107e2 0xabc18087eb0eaa 0x28c1fb81e5057e 0x21541c7826b006e))))))) (q (q (q (q (q (q (w 0x94008858b0c56 0x157c1318732821b 0x13341bb80b30cc6 0x141440586710792) (w 0x3c451c89f50626 0x18c437286b504d6 0x117437586f30912 0xc7437884df0dda)) (q (w 0x8b61fb822c83cb 0x19c0f487e50ce1 0x79430686570fd6 0x39c178869f045a) (w 0x162c31583f713a2 0x1bb437586f30dce 0x43436986890dd2 0x43600880370146))) (q (q (w 0xfdc0738741135d 0x1a1c348833f004a 0x25cc44041e58d1a 0x862116c6e30a72) (w 0x21d41c784fd097a 0x20aa10cc02501e2 0xa3c0808a670666 0x10d407383f70432)) (q (w 0x211433f421987b2 0x128c2a282190e2a 0x28c0f283d9045a 0xfdc01b8011021a) (w 0x25cc49f86ae8433 0x98e0d18144845b 0x5a425180ff1042 0x1062c586370082)))) (q (q (q (w 0x39c020822d0431 0x4340f283d9086a 0x10601b80110146 0xb8c251894b01e1) (w 0x10d402082af025e 0xdc0f2808507b2 0x442c5810d0146 0x11c19989428083)) (q (w 0x198c41984f9051e 0xf6407387c10992 0x1bac31583f70806 0x1b9c37986ed0a3e) (w 0x10434480110b16 0x128c01b810d0146 0x12d42af40118022 0x140c22e880711ce))) (q (q (w 0x1fec3478233099a 0x138412f84970f3a 0x1a2c31186670ea6 0x1a5c34a851d0d06) (w 0x126c00840418d26 0x1a041fb8040808f 0x10634680e7063a 0x24a2042c4970021)) (q (w 0xa8c14f819b02c2 0x2b5c3ce81c90396 0x1a4c0f480850d1e 0x18dc47486250072) (w 0x2744073831d0082 0x44237803707ee 0x1a0c34586230d1a 0x1a1c3cc86970d2a))))) (q (q (q (q (w 0x11c3a680a30d02 0x8dc3474041804a 0x125c333859f1246 0x274407380770f92) (w 0x1a1c3468011006e 0x28c34b86950a3a 0x11c02080250f32 0x7a422e8a4a8083)) (q (w 0x1b7436c89a50f3a 0x1b54358862d0dc6 0x1752042c75504d6 0x1f9405b8a3f024a) (w 0x97c0b380670496 0x3c638786790c2a 0x19d4092845d019d 0x4360f4826f05de))) (q (q (w 0x20742d4811b0c21 0x43c20c837512ea 0x21407881e9021a 0xef2042c75504d6) (w 0x18643908a3100ce 0x91a042c0850dc2 0xfdc04240f184be 0x39c18e89d10802)) (q (w 0x3940498004810b 0xfbc1f8824d0682 0xf242bc838f0166 0xc241868423078a) (w 0x11740b3854f088e 0x1aa435286ad0cd2 0x214313869d0d32 0x11bc07984ad07ee)))) (q (q (q (w 0x68401289d10eaa 0x11c24b80a30e7e 0xaf401280370022 0x1a8a002c0370082) (w 0x11740b380f1057a 0x1bdc33986590e0e 0x125c3aa80050dfe 0xdc02380410022)) (q (w 0x7c422b400584d6 0x274407388e90c6e 0x87424b84290fd6 0x4401b8401000a) (w 0x22e2002c0470082 0x199c2738681058a 0xcc45334041804a 0x1a3c020812f010b))) (q (q (w 0x39c10280a30d2e 0x10601b83d9086a 0x243c1448a7f12e1 0xf6408080fd0252) (w 0xf6421a80e7010a 0x10601b80050082 0x4b42cf8a730a35 0xcc4533802503d2)) (q (w 0x1a0426585210d26 0x39c34786970d0e 0x4424d879915ae 0xf6401b8205086a) (w 0x21601280a3000a 0x4bc27f833314cd 0x208442d81448127 0x24c042816901fe)))))) (q (q (q (q (q (w 0x39c02088e90c6e 0x4401b83d9086a 0x59c33c4005800a 0x1f4440f40418e1e) (w 0x125c32b86e902ce 0xdc4e880e7008e 0x19c44b286e70022 0x6343744085800a)) (q (w 0x11c24b87c90cae 0x4401b89d101ce 0x21450380050dce 0x18ca023c0050ce2) (w 0x23a431b86b710b6 0x1a2437389d101ce 0xdc0088005008e 0x7cc3d440058146))) (q (q (w 0x17bc08a860e8023 0x17740908596806f 0x12c3a340478fae 0xbfc002404b8fde) (w 0x21fc29d8982800b 0x13943924085800a 0x137433e409389c2 0x2302051c0930cf6)) (q (w 0x512072c0e713a2 0x3c612c88ed0186 0xfd207fc02507e5 0x941b4410d804a) (w 0x586012836a8243 0x26f20c6c02506cd 0x941e941e5804a 0x866012883e840b)))) (q (q (q (w 0x21ca0d0c0250341 0x945124233804a 0x91e0128798846f 0x15ba12cc02514b1) (w 0x94423425f804a 0xaf601285fc8513 0x2cba012c02500ed 0x85c579407785ea)) (q (w 0xcfc1fe888e857f 0x17c414e868e858b 0xbc6542841285c7 0x5d2119c3fd0465) (w 0x144c0e441758676 0x2afc28f855085ff 0xc3628f87268603 0x17d436e81090dd9))) (q (q (w 0x127c23641098a3e 0x1c72189c4fb07ce 0x125c38c434d959a 0xd7e0e484a908ea) (w 0xd9e11e849d143d 0xf141d6881b060d 0x13f427f8467089e 0x8f450f83e10d92)) (q (w 0x24a1b4c7030126 0x2ac44b0436b8ec6 0x27fc2d7437783d2 0x116c1bb86ab0262) (w 0xda4087890906d6 0x143c24f871f0cc2 0xd9c36f823d143e 0xda628784aa8263))))) (q (q (q (q (w 0x90628b850f0481 0x166a1b5c3770e3d 0x127c50f437f8756 0x1c0c0724393847a) (w 0xdac33043af8d92 0x4641b386df0726 0x8f448481310bae 0xec03280fa86d7)) (q (w 0x101c07f8161072a 0xf14070808d0612 0x200c1d586ef018e 0xc2c20a85f707ee) (w 0xc1c09b87cb0742 0x190436386c90e06 0x1aac09883670dbe 0xdd411e890906d6))) (q (q (w 0x24c2d783310712 0x7e00f84fe8077 0x135c27e88dd05b9 0x1c0c00f81bf0aee) (w 0x287c04988990262 0x116c1b4401f847a 0x24c00f81db09fe 0x1aac2d7871f12f2)) (q (w 0xdac355803b026e 0x7e04983d90b5e 0xe4c33081eb06bd 0x7c030837d0242) (w 0x287c28b850f0e3e 0x8f448483670dbe 0xee24f81a0803f 0x17fa032c3d9096d)))) (q (q (q (w 0x24e1ec86c90e06 0xf6444283dd0215 0x1dca032c0650126 0x7ac01d40938e62) (w 0x2bbc0c3866081f7 0x145c16f849f168a 0xea098c01f0cf6 0x116c48841878906)) (q (w 0x8bc13941bf89fe 0xb5c16c81b702f6 0x116c0f484a70396 0x10541d785f6836f) (w 0x17da139c10f022a 0x105439383af151e 0x9cc38f81e90a1e 0x14d216ec61707b2))) (q (q (w 0x1ea411782a104da 0x1d8a150c50f0eca 0x17dc15085d7036e 0x143c3208701075e) (w 0x19436f80670a2e 0x13ac2ac871f03d2 0xf64139843b003e 0x26c06a41b78c2e)) (q (w 0xf2401a899108a6 0xfb406081330ec6 0x1c042fb82a10bae 0x1c7c0f480650c82) (w 0xc6421d84eb0ab2 0x9cc00f867b1132 0x221416e861707b2 0x6fc2d74035836e)))))))) (q (q (q (q (q (q (q (w 0xf6416e8035025a 0xec03286df0e3e 0x265c27e40358a2e 0x3ec10081308137) (w 0x54438f851700f6 0x76c0ae8a3481ab 0x4dc17082e50f26 0x198403380d50b5e)) (q (w 0x7c33d86ab093e 0x185c03286df006a 0xb940de894881ab 0x4c609b885f05c2) (w 0x3ec49b845b0f99 0x1aac06a81310b5e 0x1c7c28b850f006a 0xe7a01ac0650dbe))) (q (q (w 0x266425880d5875a 0x19ec36484fd09fe 0xd41ec8065003e 0x17dc1528726806b) (w 0x143c01a80250d56 0x1cda032c01f0cf6 0x175c138803b0236 0x1aac38887250a2e)) (q (w 0x19ec2878035004a 0x2472098c617003e 0x7c33d81b78182 0x19820dfc0350e22) (w 0x4a403281bf0ad2 0x2c0408d85170262 0x143c01a80250d56 0x19630b801f0cf6)))) (q (q (q (w 0xf6c20a837f078d 0x4c458041bf8182 0x1c0c03281bf006a 0x7c33d80350e22) (w 0x1c0c09981be80cb 0x7c33d80350e22 0x258401d406580ca 0x185c08c87110a2e)) (q (w 0x143c01286ab04e2 0xd4392801f0cf6 0xd638f80650bae 0x23e2032c2150849) (w 0x19c0b04131818a 0x8560bd81c6837f 0x118a139c309037d 0x85400d417f82fe))) (q (q (w 0x85622084a68037 0x1442150c0350a21 0x13fc01242dd8a3e 0xa26160828886bf) (w 0x12e2160c06706d9 0x2241ad43679476 0x6361ba818c8113 0x4821adc21b1409)) (q (w 0xdae1be836992ae 0x18140fc85a100c2 0x1e9435484a10d3a 0x1a41b585a083f3) (w 0x1a9c0fc81d900ba 0x128434e86a91422 0x95c06286290346 0x75c340816b04f2))))) (q (q (q (q (w 0x1aa20fcc5450f4a 0x1abc2f3828f10c6 0x1a6c35189ad0aa6 0x1a040d180070a8a) (w 0x1aba1b5c7a503ae 0xdac07785e708d2 0x7e434f81d70d02 0x7e424d86a683f3)) (q (w 0xff412f41f98f4a 0x5c413c862886d7 0x15143d281d70d02 0x314314436d83f2) (w 0x15140eb868104f2 0xdb412b41f983f2 0x28ec3b8854503f2 0x5c410d814283f3))) (q (q (w 0x1a7a0a1c25704a6 0xcfc086436d92b6 0xe4e03085ac86ff 0x4821d0c9010a29) (w 0x18c09043af80c2 0x4c00b8018877b 0x104c1ba812087a7 0xfb6074810c87bb)) (q (w 0xcfc04583f707b9 0xfbe51c81f887bb 0xb921f8c22d0a21 0x147c37143f3826e) (w 0x10061f3846c87eb 0x8b21fac3f50db9 0xfbc288440585ca 0xfc2213c22d081f)))) (q (q (q (w 0xb1c16f44299476 0xaac163c9e113e6 0xfa427a443582b2 0x33e067866888a7) (w 0x115e0eb86210ccd 0x72c0e68b331245 0xd161a7834488b3 0xe54048808f0199)) (q (w 0x24614b827a811f 0x197c066c1fb05c9 0x7ee03080670b5a 0x18432f84a10db9) (w 0x4dc30a85ad00be 0xd841f58020872b 0x1b14195830704d6 0x200413540218dfe))) (q (q (w 0x16b4010837306ae 0x1b14250865f00be 0x106420b805d0dfe 0x861168395118e) (w 0xe5401081fb0db9 0x861ba8615045a 0x1bfc3628a6704d5 0xcae1ec826a83f7)) (q (w 0x3fa1abc3750832 0x3fe1fb86ed1532 0x1bb21b0c8270459 0xd0c37643418682) (w 0xcfc37643438e2e 0x117654c8614872b 0xe9605583a501ed 0xc4017817d00fd)))))) (q (q (q (q (q (w 0xa9c15480ab0ede 0x18f436180f901ee 0xff4376402f8dfa 0xdd407f88848063) (w 0xd5c30a826b025e 0x1cf4376407f845a 0xa9c154852c81ef 0xd5c097845c81ff)) (q (w 0x4bc4b342a7845a 0xdd4209822d06ae 0x212154c26b07ce 0xd8c22ec88507b2) (w 0xaa413583750d8a 0xe8c03e80ca88bf 0x3fa03ec0ab074a 0x5ec053850d0ad6))) (q (q (w 0x11142ab80cb08e2 0xc9419183270892 0xc24059807d0a82 0xe3c25683c5078e) (w 0x132420387230216 0x22141ec888307ee 0x1c3c22f8345068e 0xdd437e863d0d86)) (q (w 0x17d409b85ad0a1e 0x9ac09a85d5025e 0x43c153807f069e 0x1f6154822d06ae) (w 0xdec154c49d0db9 0xaa6154807c864f 0x1540bd80a90edd 0xf3c01785570196)))) (q (q (q (w 0xb400e82f90ae2 0x1c7c19e8391016a 0x1bb40028723080e 0xd8c1b2888507ee) (w 0x1b0c03e83270552 0x16b41ba86fd0c7a 0x175409785f5026e 0xd3c13584eb026a)) (q (w 0x8408782a700fe 0x7611683570c2a 0xe041b184970211 0x4bc09b85ad064e) (w 0x159c1ab807f069e 0x13ac2b285290ac2 0x8611682d104d6 0xb6442896708b9))) (q (q (w 0xbe1ba86c506c6 0x23c286817b01fd 0x1bb4211840708e2 0xfdc08584c9095a) (w 0x111444283d91106 0xc94191831f0892 0xbc1c0831d05ee 0x14a42b380210e1e)) (q (w 0x15942b085750ada 0xdd437e863d0ac6 0x4bc2fa82d10a1e 0x9ac27581350baa) (w 0x43c153807f069e 0xd0a010c22d06ae 0x8400e86dd0932 0x7403f834100fe))))) (q (q (q (q (w 0x1bfc4fc401d8042 0x2c24288402182d6 0x8b4140882107de 0x5cc01082ad0376) (w 0x5c436285528043 0x25dc135402f8042 0x1d1c0b98b090a22 0x3bc2c040558042)) (q (w 0x67402a407d81da 0x156010819d050e 0x1544ef87830285 0x840b586ff0d8a) (w 0xb1c1f7402f805e 0x95c37f8021005e 0xaac3c08abe8043 0x5cc0b58223084e))) (q (q (w 0x9ac012402f84a2 0x154581842680ab 0x229a017c02f043a 0x1d1c103849f0936) (w 0x20e2017c02f050e 0x16340b988f70b16 0x1bb203fc1a3034a 0xb7c13583ef1216)) (q (w 0x74412886dd04fe 0x1fc58184a103aa 0x1602017c021005e 0x84047c0c3018a) (w 0x126c49987168153 0x81c38f870f1612 0x220c2c684c904a2 0x1c8a017c02f093e)))) (q (q (q (w 0x32e2fa80b592b6 0xa3438b80ef0dda 0x68c250849b0dba 0x8412786150152) (w 0xe1c20b4021805e 0x2a61ed8a4e805f 0x3fe37680e90d25 0xb92084c4e50a8d)) (q (w 0xd2005c2e10016 0xe3c086410b89c6 0x50e02f8816821b 0x1442140c2cd0139) (w 0xcdc2c742a78216 0x8743e6846d0606 0x264c50542a98426 0x1c41ec84fd1506))) (q (q (w 0xe0c0a3406980d2 0x215c37140718436 0x29c20a3c7230b66 0xb1e0738865025a) (w 0x2662038c0c500e1 0x13f427f80d5093e 0x1c4009821d07b2 0x237c50542f78436)) (q (w 0xbdc44181a10a26 0x7640c482a885ef 0x8743e68069093e 0x1c40d1824f0426) (w 0x200418b841a80d3 0x39c083805b00b2 0x2a4202cc01301de 0x16408f877b07d6))))))) (q (q (q (q (q (q (w 0x43c3da846b0316 0x164060811e80b7 0x1f3402d82a908ce 0x1ed40388213043a) (w 0x22202cc10f05c2 0x2a4c16b405b834e 0xdd444240898d52 0x28ec04484ab020f)) (q (w 0x1c8c0f486ae8317 0xf141ba827285f3 0x251436e4273910a 0x1f3422d818b04e6) (w 0x62e1ec84fd13c6 0x27bc139c3171109 0xc1454187b505be 0xc5e1ec84fd1416))) (q (q (w 0x2494243805b0981 0x1854302861b03d2 0x2a0c02c82f70316 0x84c03883d909fa) (w 0x16618b822d043a 0x1641dc80ef0085 0xf6427e8a0b1506 0x1eec441404380e2)) (q (w 0x23c406a84fc80b3 0x164087841480b7 0x1c610e83d90086 0x62c30a84830c09) (w 0x1c41ec87cb045a 0xf6427e8a0b051e 0x87417b80590426 0x4dc13940718086)))) (q (q (q (w 0x282c18280710016 0x10c02c83d909fa 0x278c4064043843a 0x10c44183d905e2) (w 0xaa202cc213043a 0x16416f8189093a 0x84c021821d0f9a 0x1c540f489d680b3)) (q (w 0x42c5848b0f0d4a 0x116c1168511045a 0xfbc0d082130f9a 0x10c24c821d00b2) (w 0x10e021849d00d2 0x13dc4bb405984ae 0x1a6021821d04ae 0x1c621a816b1515))) (q (q (w 0x2a2a06ac4df0a21 0x24d43d641898f6a 0x1b5c35983068317 0x5fa109c38b070e) (w 0x4dc0664273864a 0xbde1408510819b 0x5ac4f089eb1405 0x2741f782cf0caa)) (q (w 0xc5e3d983ee860b 0x61401283d906bd 0xfbc16785130a66 0xab4250831f813a) (w 0xc141f78317050e 0xab418f4305849e 0x2d0a18bc3ef0556 0x15445a2897f12d6))))) (q (q (q (q (w 0x5ac481807f115a 0xaac18b802102e6 0xfbc1478283055a 0x5da141c305049e) (w 0xb7c0e786531382 0xb3c12783050506 0x920bbc09d07de 0x10e1f785130086)) (q (w 0x10e021817704a1 0x10c3cd81d716ad 0x5ac4ef4043940e 0x1b5c12b825313c2) (w 0xfbc50380430942 0x281c289802482ef 0x127446b41cf87de 0x94c43b8069029e))) (q (q (w 0x5dc32a8659039e 0x2745038043059e 0x10c5ab879a8087 0x261c36d404383ae) (w 0x126c25086dd0dc6 0x2bcc0fa82df051e 0x89c0b584c90472 0x94275825704a6)) (q (w 0x81c4dd860a82ef 0x271c2648986839f 0x126c36d81cf04a2 0xb7c37185eb051e) (w 0x1a1c01281f51022 0x10c28841cf8dba 0x280c26a810b044f 0x5cc0b589c70db2)))) (q (q (q (w 0xc4a141c1cf004a 0x7dc4a6809b0472 0x94404f86b30f6a 0x1e4c1ff409b804a) (w 0xa0c04d82e505be 0x26e2508177039e 0x2184444848f05c9 0x9c24e814d1626)) (q (w 0x6f415f4027849e 0x217c17082e515de 0x9409b825109d6 0x16543ab85f2813f) (w 0x1eb20a6cae31376 0x122402f8511042a 0x1a3c348859f0c06 0x186a0bbc14d0d26))) (q (q (w 0x73e58285b30e6a 0x4bc103849d02ed 0x2ccc13e4177839e 0x81c0bb892314f6) (w 0x27c1288499025e 0x20220bbc1a1004e 0x5dc248821587b2 0x9e0128027013e)) (q (w 0x27e4918b3304ed 0x5de0e38a2d08b1 0x5dc2cf8a170c05 0x27e09b809f02ef) (w 0x6040e3c1bd15e5 0x13ac147809f05ca 0x5da04fc20702ba 0xb7c17081db026e)))))) (q (q (q (q (q (w 0x5dc11a809e82ef 0x94c12b815d0342 0x1242013c027004a 0x9a04fc2e50302) (w 0x8d40e340278932 0x13ac17082e510be 0x71e21b86e282ef 0x10c04d8027025e)) (q (w 0x28cc06d8104846b 0xae4073884f06ba 0xf8c1f38801015e 0x2bbc0de8809043e) (w 0xb84248809f051e 0x1a1c35987b5046a 0x10c04d80270a02 0x28ca057c207004a))) (q (q (w 0xb7c097828f1276 0x2ba082c68705ca 0x9c10381050402 0x182a057c0430136) (w 0x9440ae81058316 0x6840138adb015e 0x220a057c0430136 0x6f4501818b8476)) (q (w 0x4dc17082e510be 0x9404d8027015e 0x127409f40258086 0xfd4066813705ca) (w 0x4dc0bb4027804a 0x9e012826b004e 0xb7a04dcadb0209 0x5ac0c0809f07fe)))) (q (q (q (w 0x1a4a04fc14f02a2 0x2be0e7851f029a 0x6840578499038d 0xae416f89f303b6) (w 0x5440a78043025e 0x9404f8251040e 0x1dcc0fd40af804e 0x1dcc42741058d8a)) (q (w 0xfd4082851f0da2 0x2bc404876d07c6 0x2be0a98151004a 0x12840d08aaf06cd) (w 0x148c2d886190932 0x4fe3e282e4820b 0x4fc097893d1595 0x6840ca878f00be))) (q (q (w 0x16b424c84a10ebe 0x2bc38581050d26 0x2be01380250086 0x2c5a082c2b504a1) (w 0x1c5c3498723025e 0x128424c81a10922 0x2bc01380430dba 0x94419b88aa815f)) (q (w 0x4fe10b85df1586 0x17c0e484991609 0x12840d081eb0c36 0x2bc28f83f50b66) (w 0x960218025004e 0xaa2013c79305c1 0xb7c58989d5002a 0x1a40388250802b))))) (q (q (q (q (w 0x154034c7b513c2 0x1641284071804a 0x12744e488ac80b3 0x1c40d0809b0932) (w 0x57400581370086 0x1c6012805500b2 0x1c410e87810ef9 0x96012805500b2)) (q (w 0xc541ce80c30795 0xac014881880e3 0xd6c0dd89c08053 0x26e24181a08057) (w 0x5140a482f31071 0x5363a389c1015f 0x28401581a91071 0xae417800f06b6))) (q (q (w 0x17ac371836b0da5 0x29e406d828f045a 0x940aa821d0566 0x128424e888882ef) (w 0x5de10e814f02ee 0x1dc4ac88970f5d 0x1de0a8823b0f26 0x5dc01280ef0575)) (q (w 0x26a0c0c21d00ee 0x18bc2dd84a10232 0x60431485810aaa 0x9411680430182) (w 0x26e147882f0056 0x10e41e1877306e5 0x128c41c84c30c76 0x4c42d81a30b16)))) (q (q (q (w 0x20840578049009e 0x874417802b0136 0x12745538a028093 0x5dc10e80770092) (w 0x27d40a6404993ea 0x12641780490096 0x68203bc46b1111 0x5b402c409b83a6)) (q (w 0x536025814c82db 0x179c30281130b41 0x139400f4177808e 0x6061e882b6803f) (w 0x120a0d4c3890425 0x143c45741c78a4e 0x2a609980a883a7 0x26620fdc1c310fd))) (q (q (w 0x1d3c02142018386 0x72616781c88427 0x92a10bc2cf0399 0x149c0084235859a) (w 0x8e616787348023 0x1da0ccc13d0331 0x70c042407788ce 0x93e04e87f0810b)) (q (w 0x22212bc527030d 0x7e42884089845a 0xb4411682d68507 0x4215ac2c30553) (w 0x8b414140118236 0x7e60fc87be8507 0xade2d981f30e45 0x180215fc1e70471))))))))) (q (q (q (q (q (q (q (q (w 0x4bc20a42c38fc2 0xfec1fc855c859b 0xc1615e8716859f 0x152189cb310341) (w 0x1a418941898312 0x15402c815d0a26 0x16ca189c51f0c36 0xc4e28f8313026e)) (q (w 0x12ec37984850699 0xae40dd81c111ba 0x26a0e0c0f30476 0x70416f81db0396) (w 0x22c4052825102ba 0x204c19d8309078a 0xf641be84fd028e 0xc4c09b861b0b66))) (q (q (w 0x144c02a802506c6 0x62c3b6409b8a3e 0x26c02a82e10016 0x1ffc30d409b81e6) (w 0x7060128147826e 0x271c0d080670c35 0xb843b680270476 0x144c02a80250382)) (q (w 0x51c00541c18a3e 0x9428f809b0382 0x1f9a04dc0f300aa 0x2a5c30a41c1830a) (w 0x70455f43138136 0x76c44e82df0556 0x840ae81a10396 0xc56289805500b2)))) (q (q (q (w 0x152218bc3d900a9 0x5cc387844708ee 0x7401281210a1e 0x1144444431f82ba) (w 0xc5c27f845b063e 0x26ec13d809f040e 0xc54349829d020a 0x18542d680610626)) (q (w 0x1540128723026e 0x144c0e5409f8136 0xc4c03386148627 0x8ec0ae89c70342) (w 0xb940ed876d004e 0x26c04f800b05c2 0x144c02a802501e6 0x17ec28f85f48017))) (q (q (w 0x9c0978214804f 0x62204dc0550016 0x4bc297809b06c2 0x622005c00b004e) (w 0xb8417281bd0316 0x26e02a821500aa 0xce4236813f0fb1 0x941b189910666)) (q (w 0x261204fc05509fe 0x3ce38a888505c6 0x2b8408580051109 0x3cc02a802506c6) (w 0xc5c27e84c9013e 0x2c04d8137025e 0x126c26040f380aa 0x186c4ff81a11282))))) (q (q (q (q (w 0x116c07988951336 0x2c04d831709fe 0xb2079c02500aa 0x4dc02a83d9013e) (w 0x941b1809b025e 0x122424d8690805b 0xf6427f845b1282 0x1e6c34b859f06fa)) (q (w 0x4dc02a80f303ae 0xb204fc0250136 0x2b4a016c09f0d8a 0x5cc123827b092e) (w 0x185449e829d020a 0x4bc2fa86930e46 0x280204fc02d0136 0x941ec84ff01f6))) (q (q (w 0x27c016800b00aa 0x27e24f879a8017 0x91c49a849708b1 0x2254082815d02e6) (w 0x2c2ca859f0b66 0x941b1802d013e 0x2e04d812f026e 0x942d5895b0b4d)) (q (w 0x165444a84970b66 0xb604d812f026e 0x1640b98ac70341 0x26c09b80550016) (w 0x622012c02506c6 0x27e44e82df0556 0x273c32f82130cb9 0x27c0ed80251476)))) (q (q (q (w 0x5bc0b9802d092e 0x9602a800b00b2 0x2c02a80690029 0x70404f4015804a) (w 0x2c02c801505b6 0x2212005c0550136 0x113200ac3d9010a 0x2c503402589a6)) (q (w 0x434b402d87de 0x1b8c30d871d0de6 0x170413886948003 0x1a6270851080ab) (w 0x16a204dc0e906fd 0x884263409f92da 0x26c38e40f3873a 0x1b8c30d86f30d2e))) (q (q (w 0x59c05b823481f7 0x184448c8600820b 0x2654379413f940e 0x5ce132871482df) (w 0x18620c4c1e9123d 0x139c347418b8586 0xa5c36041bd8cce 0x18540f985968383)) (q (w 0x245c1f841d78c0a 0x19c36e421387de 0x27942cb42158c2a 0x17941528696846b) (w 0xc0cc42478f3e 0x9c430c4199841e 0x27428842658b6e 0x299c1c582c68587)))))) (q (q (q (q (q (w 0x1ff41c38a6e858f 0x26fa171c865136e 0x1b40d08597032a 0x1b602e809d00e6) (w 0x87c1ce80711339 0x183c0738ae480e3 0x5d430640738c12 0xfdc1e28373071e)) (q (w 0x1d7427e861882eb 0x18040b380870992 0xc3c039861b0092 0x184430981750612) (w 0x127424c81a10c2a 0xfdc1b1809d0942 0x1ce304860f0ee6 0x1c4302806d0c05))) (q (q (w 0x184c1b1800b0092 0x139c24e861080db 0x1b624c806d0c02 0x1c61ec873100e5) (w 0x1b4038849d1579 0xfdc210406d800a 0x182407385dd0c36 0x2c45986050c1e)) (q (w 0x147c24e824e80e3 0x1ce30d861500da 0x1c403989090585 0x1c630d86150a3e) (w 0x47c039c3eb149d 0x1852023c10f008e 0x27630d809d05ba 0x1c603886110216)))) (q (q (q (w 0x1c6038806d0139 0x161204ec4a10341 0x4c00b86090f22 0x28842f24175801a) (w 0x93e507868901c2 0xb0e2d581130be5 0x1342189c1950db5 0x46c3de4315918a)) (q (w 0x19a408d859c862f 0xc8e5558670863f 0xc9630a81150be9 0x109a193c37d1351) (w 0x217435443338016 0xce60048758866f 0xcf61a7835108f1 0x1aa42d6811b0c29))) (q (q (w 0xc7e18f86008683 0x151a1a1c363044d 0x10a21a2c681045a 0xf6409843478016) (w 0xd3e1aa8612869b 0x1c435181150bdd 0x114c20c84150616 0x47c1ed8177021e)) (q (w 0xde01b86a28617 0x2c08f80c10615 0x5dc054811e8617 0x4542c240a98016) (w 0x7942fc43518c52 0x105c52e841486ab 0xd6e002841486af 0x1062120c2970481))))) (q (q (q (q (w 0x10240fd435d87b2 0x8ce11985f086bf 0x1a9430881c115d1 0xe3c11982cd0252) (w 0x143c442841506be 0xd40028715076a 0x139c11e875509ca 0x70611e875507b2)) (q (w 0x8ce11e88830ea9 0x1bdc28787dd14bd 0x139c38a81c10d7a 0x1d5411984d30992) (w 0xd62728035047a 0xd4244849912b9 0x139c38a81c111f6 0x8f43aa83d9047a))) (q (q (w 0x293415b82d8806b 0x164a0e0c5170a1e 0x941e242339236 0x18e2012c801060e) (w 0x4f609e8141109a 0x1bc20a0c12d05c5 0x5c450642b78136 0x25415b86e082e3)) (q (w 0x8ac0be820f0942 0xb5c16a81930fb6 0x8f4382827b1466 0xfbc30c86ad045a) (w 0xa0433d40958016 0xc3415083ef0016 0x4d41ab42a18e3e 0xb5e14b8256856f)))) (q (q (q (w 0xb8e168822d0d81 0x1442186c13507bd 0xd96168822d09da 0x116c1b284f913d1) (w 0x141c264802d1016 0x1224168822d12d2 0x127c3274365854a 0x5e434f436b8016)) (q (w 0x2d3c27841798d4e 0x148c26f822686f7 0x17441ec85d90baa 0x352113c5c9093a) (w 0x3561ec85d90a46 0x35606a849b0fd9 0x59c16581eb1259 0x20f42df80b10b26))) (q (q (w 0x1406a800b0936 0x173c2e387fd07ae 0x2c62e8822706c6 0x2c42ec837b0541) (w 0x17541ec85d1079a 0x2c2df40b1892e 0x127c2de87ed0596 0x16fc291806881ab)) (q (w 0xdee2ec85d50016 0x9a21bfc37d0779 0x4840458379059e 0x16dc08f806701c2) (w 0xdfc2c988650b6a 0x17342e285b9067e 0x174c2ec85cb0b86 0x127c1bd85d50b7a))))))) (q (q (q (q (q (q (w 0x1ff411380b101aa 0x22e1ec85cf0b8e 0xfba058c1410b25 0xa042df80d58016) (w 0x137c134c511044f 0xf642ec85d50a46 0x11ea045c08b0ba2 0xd6c15042cf840e)) (q (w 0xde6116826886b7 0x43c08f80e50829 0xdee04585c70b9e 0x89c2ea82d70bb5) (w 0x138c2e8837b0b86 0xb5e2e082a106f2 0x173c08f811b0161 0x2c62db85c30b8e))) (q (q (w 0x16f40f4864d0bb5 0x2c42e085c3093e 0x10c42e0437b8baa 0xde21bfc5d50162) (w 0xdec2e885d909be 0x89c1bf809c86f7 0x176c4ba8232813b 0x171c2e78859110a)) (q (w 0xb5c2e085c30baa 0x274002837b0162 0x1274574409d85ae 0x141b180490a22) (w 0x2c604e822d044e 0x17543ea84970ba5 0xa9c2e8423387ee 0x176c11682270466)))) (q (q (q (w 0x42c16e42338162 0x16d405880e50ba2 0x173c2ed8233054a 0x170c11385d50b8e) (w 0xe5c24b835e8163 0x171c2e7838712ea 0x8ce058808b0826 0x17444ff843f02c1)) (q (w 0x18424d84970b7a 0x1dcc28c8ae8854f 0x171c2e785c90092 0xa9c2c942d78116) (w 0x17542db822d0466 0x104c1bc82d706ea 0x27604e808b0162 0x173c0a083650b69))) (q (q (w 0x176c2e185d50b8e 0x22c058841306ea 0x164a119c09d0ba6 0x174c24482331352) (w 0x170c11685d5013a 0x2c420983750bb6 0xa940c3409d8116 0x26ac2c981410b6a)) (q (w 0x42c2e884970ba6 0xdd40878379013a 0x171c2e78413082a 0x175411385c3045a) (w 0x27604580b10bb6 0x1764270852304d1 0x175404e800b0b7e 0x42e56685ca8163))))) (q (q (q (q (w 0x2c2df801f0a21 0x17542ed851f044e 0x50c2e8401f813a 0x14250849d0b7a) (w 0x4dc2c985b7003e 0x175404e800b0b7e 0x24c002887c8287 0x171c2e781430832)) (q (w 0x50e058809d0116 0x2b820c3c8590ee5 0x174a119c5c915d2 0x172411984970216) (w 0x164c2db801f030e 0x50c20a8413026e 0x173c05885db0a3e 0x89c2ea808b0b8e))) (q (q (w 0xe3200fc09d0016 0x16a045c3590f46 0x184337405b872e 0x1f0c12440b18b3a) (w 0x147c38e410b8392 0x258c11641438e2e 0x89e23a8120830f 0xc02119c87d0459)) (q (w 0x61c1128809055a 0x61e135822d0016 0x8962d9851f0b59 0x2c33f851f0cf1) (w 0x63c0c34249845a 0x20241b08300830f 0xcac13581870bbe 0x147c3494187845a)))) (q (q (q (w 0x50c0ca8187160a 0x1e41c780f6830f 0x2c28f8615050e 0x25a07bc18f045a) (w 0x23405380dd0f8e 0x2dc12d823f032e 0x1eb4085816502be 0x176c0f580b700be)) (q (w 0x1c2436787230c36 0x8b4005850f01ee 0x1c2204bc2250492 0x1852053c6fd0a3e) (w 0x25a06ec61b0a3e 0x2dc00f409787b2 0x11cc018850c81ef 0x147c020870f088e))) (q (q (w 0xc6116800b0a1e 0x1c8c38a81eb1455 0x116c26480310083 0xf6427f84fd1132) (w 0x4bc01382490286 0x4dc11280dd00be 0x102018c187045a 0xc4180404180be)) (q (w 0x25c14782ad0556 0x4bc09a8143004e 0x9ac0c3822d026e 0x2b4c28f8b048063) (w 0x76c17f40318062 0x42e16f822c812f 0x61e38a851f0e1d 0x25a0cbc4c70541)))))) (q (q (q (q (q (w 0x42e08580978062 0x50c018839508f9 0xabc4f341db87ea 0x59c0c3849d045a) (w 0xf423f423f8492 0x14b4105820d0ab6 0x1a4c104827b04ee 0x1c8c0ed848d047e)) (q (w 0x42c14780310d86 0x57c09d8143014e 0x59c0c3849d02ca 0xc428987e30492) (w 0x147c376403d844a 0x4dc04b82e48217 0x144c0e6822d007a 0x17c11240318062))) (q (q (w 0xc40ff803d81ba 0x4dc01e4097845a 0x8b404b82e502bf 0x57c11640978062) (w 0xf9c4c4415f8062 0x8ec44d83f509fa 0x37418082e100ce 0x25c1358031045a)) (q (w 0x7f4172409782be 0x25c116803d026e 0x55c18040318062 0x1a5a04bc15902a6) (w 0x7ea0afc6930a3e 0xbcc17d816587b2 0x42e08586f283b7 0x106424c88db0109)))) (q (q (q (w 0xc41ec8497082a 0x7ee1fb87f2810b 0xfd20fec4970061 0x66c01f81210932) (w 0x15f42258423041a 0x14f429a854d0af6 0x77c126824b0456 0x85c31e801d03c6)) (q (w 0x1040b3851f0f5a 0xf406e8187016e 0x144c28780a7044a 0x1e5c0fe803108de) (w 0x13ac042822d026e 0x8b200ec26b0492 0x8ec18040319642 0x21ac1f5877b1012))) (q (q (w 0x7409a826b06c2 0x37c18a401d845a 0xfe26182a0807b 0x9aa020c63b0541) (w 0x8b4170823b09fa 0xe3c04d810a810b 0x28cc1508207098e 0x4bc01380df062a)) (q (w 0x50c24a82df051e 0x68425083f50936 0x101412480dd003a 0xa3205bc513045a) (w 0x12f41ce81d9152a 0x13fc100818513c6 0xc41ec830109fa 0x128405b815f113a))))) (q (q (q (q (w 0x684202812f04d6 0x127c1168513003a 0x2de289801d0342 0x924289850f0ee9) (w 0x7d42978300830b 0x68411680b703ee 0xea0ecc513003a 0x177a01dc513003a)) (q (w 0xc041358ac30802 0x8b405b81f703ea 0xec289801d0342 0xcac27f826a83bf) (w 0x107c24d871c83c7 0xa6c29a8583074e 0x119409d816309a2 0x143c10680df030a))) (q (q (w 0x8a4053826b09d6 0x61c0ec80270602 0xec0fb81df0542 0x740d080b703ea) (w 0x37407b822d0a26 0x27f40af40a78492 0xc04135886b014e 0x2dc0fb832b03ea)) (q (w 0x144c00e81a1045a 0xb6c119841a814f 0xcac0f1898f014e 0x2dc0fb803b03be) (w 0x8b4289801d0342 0x1e140dc403b84d6 0x740d082e503ee 0x25c135822d0a26)))) (q (q (q (w 0xf415040a78076 0x8b401885df02be 0x42a018c24904d6 0xdd41fa8061057a) (w 0x6940a188850942 0x9c06e80310572 0x9ac05382db025e 0xec0dd80cd044a)) (q (w 0x8b4289801d0342 0x128400282f0804f 0x144c00e81a10822 0x6e2013c02704d6) (w 0x9c17281f7010a 0x8b4289801d0342 0xb7a013c0970076 0x684013803b03a2))) (q (q (w 0xcac1168513003a 0x1c42013c343003b 0x144424f87550886 0xa0401dc01d0063) (w 0x216410803d8cfa 0xc204bc01d0a21 0x233400e800b07de 0xc61458009010a)) (q (w 0xc42c3821b0079 0xc406a88ce8063 0xc6146803b010a 0x19a201dc3390541) (w 0x181406f84d10616 0xf62f386af053a 0xf6c527800507c9 0xf4053c2a1010b)))))))) (q (q (q (q (q (q (w 0x47c0bb8037021e 0x742a3403d8d36 0x336185877e816f 0xfac20d887912e9) (w 0x43c03680cd0c12 0x4542f48084819b 0x5dc01b810f019a 0x70c04240cd823e)) (q (w 0x33434d808481ab 0x47c0bb8037021e 0x144201bc01d081e 0x1a02042c01d005a) (w 0x74255403d807a 0x165c08c8592819b 0x48c08d85b681bb 0x7417b40dd81ba))) (q (q (w 0x48e00e87de8217 0x1aca084c01d0211 0x1a20a1c60900ce 0x13141504069803a) (w 0x58e00e82d882bf 0xa820c2c4ad073d 0xe6c1504187872e 0x6e61ce82a0834b)) (q (w 0x12a20ddc4bd0541 0x7425241d1803a 0x77e00e850a83b3 0xa820f1c01d094d) (w 0x134c15041f5843a 0x7f611082a083ef 0xb520ffc21f0541 0x743b34209803a)))) (q (q (q (w 0x836256878a8417 0xa8210ec01d0f51 0x12b4448421f9072 0x89600e88a88443) (w 0x20b2102c01d0409 0x7410c4229803a 0x8b625687a28433 0xa82119c8e90541)) (q (w 0x238c150423b8bbe 0x92625688ac847f 0xb4a125c90f0541 0x27d41504269803a) (w 0x9de42982a084d7 0xa8214dc58d0541 0x7412c42a7939a 0x7412f82a084b3))) (q (q (w 0xaae00e8a9e84bf 0x294a156c01d1659 0x7451b42af803a 0xb4e00e8aba8573) (w 0x27fa16ac4ad0e21 0x12b43e942d7803a 0xb6e41782a085b3 0xea216fc8590541)) (q (w 0x12b405142e1895a 0x1600282a08147 0xbba095c12b0541 0x12c15042e5803a) (w 0x5a60b482a08097 0xa82177c40b0541 0x208415042f194fe 0xbfe256898285ef))))) (q (q (q (q (w 0xa8203fc07f0541 0x12415043018fde 0x2be05782a08093 0xa820a6c14d0541) (w 0x7418b402b8056 0xc5e00e8568862b 0xa82014c0290541 0x74193406d80da)) (q (w 0x4fe00e813e864f 0x2462079c0f30541 0x94150432b803a 0x39625680e4804b) (w 0x22a00ec01d09dd 0x354150408b895a 0xde01b82a081ab 0xa2a150c74b0d25))) (q (q (w 0x25a125c24b04c6 0x4340cb433989ca 0xd0e5628096821b 0xff414e825904f5) (w 0x122416440e381c6 0xd86051809684b3 0x78a1b2c02d0341 0x25a139c1d104e6)) (q (w 0x281c0f2437989c6 0x7941ec867c83cb 0xf942ce41e58cfe 0x180408881130b7e) (w 0xdee2f1866d0ce6 0xedc47a808301b1 0x19cc1ed841912ea 0x16741bd810f0cda)))) (q (q (q (w 0x178c08885bf0226 0x45430040838c02 0x20e2f180830cd2 0x19cc041866d0249) (w 0xdee0878370822b 0x3621bfc115063d 0x454087838d066a 0xd64339866d0762)) (q (w 0x19b4339829906f6 0xc3206cc37b0106 0xdec1bf80d90806 0x366041866d0ce6) (w 0x43c20a8103024d 0x454041831f01b2 0xfac11d40d987b6 0x4641f986688207))) (q (q (w 0x45606c85bf0c02 0x26cc33481190c01 0x45606c85bf022a 0x4542ce81170c01) (w 0x19a208ac0d90b7e 0x4543008119121a 0x43c04180d90b7e 0x3660968a508107)) (q (w 0x456339866d0281 0x20c33483a114ad 0x4bc4da82cc824f 0x100c1c289b68533) (w 0xa66097829901ce 0x872156c2ad0c95 0x19a41d0860114fa 0x20c33686730532)))))) (q (q (q (q (q (w 0x8da186c1150b3a 0x8de3aa8375092e 0xe84041849f0559 0x8dc20b812f0cd2) (w 0xc3408a859d0162 0x19cc33689d10eaa 0xfba058c6010ce2 0x25c11bc457025e)) (q (w 0x12058c0b1055b 0x24c420a431f8146 0xdee56282ac86b3 0x19cc465888d14bd) (w 0x116c067437f8cda 0xb341bf80cf89fe 0xab4051811501ca 0xdec0f2866d0ce6))) (q (q (w 0xab652a86008147 0xdee33c81150b3a 0x4bc427859906b1 0x19a41bd867e86ff) (w 0x199c336867306fe 0x1674156867e86f7 0xf6420a42ad822a 0xab4334812f0703)) (q (w 0x28c33c837b000a 0xfa407342ad8cce 0xc34094835706b2 0xab4186c66d0ce6) (w 0x4a4002837086f7 0xab40518237024e 0x2c2093c66706f6 0x28c00282cd07b6)))) (q (q (q (w 0x19fc093837b055a 0x28c5328004824f 0x12156c6730cda 0x28c1b882ad061a) (w 0x105418f809686e3 0xdc411b830d0162 0x2c415683808163 0xf6416f8a5e8163)) (q (w 0x28c186866d0ce6 0x3f43a282be855b 0x167430082ad0202 0x2c40978669022a) (w 0x3f609384a10c96 0x4a411b808305c9 0x2c4097866903e6 0x40608a859d0cf2))) (q (q (w 0x4bc08083d9019d 0x2c608a80fd0162 0x1d52067c49d0ea9 0xa0419c40fd87b2) (w 0x91c3fc86ae8203 0x49e0f486fe822b 0x19c50a84970df5 0x127413b86d70d1a)) (q (w 0x10e4219870709ba 0x127c0d087b5024e 0x54c4a783ef12aa 0x1872093c15902ae) (w 0x66a093c1270f6a 0x2dc34641538362 0x86413b4127824e 0x10cc3da8707024e))))) (q (q (q (w 0x1c1a093c3ef0872 0x49c3da867300d2 0x1384493412787de 0x214093800b0ce6) (w 0x55e0f481e2824f 0x25c55e806d1109 0x1dcc24e83630086 0x18441bc812705e6)) (q (w 0x5661b18043093a 0x58a11bc88304c9 0x2c30283630086 0xe1c06e81d7046e) (w 0x5641d683ab0826 0xefc060800b0c0a 0x75e530861a82b3 0x1daa11bc38706e5))) (q (q (w 0x124312808f14c2 0x15cc08c809709c6 0x1bc314849d0b76 0xd8c021823700d6) (w 0xefc098800b0142 0x12240cd406b8182 0x14b4220854b03c6 0x4ec326868b0d1e)) (q (w 0x10c24c81ce80df 0x5ec0d7806f06c6 0x72404b822f0072 0x25840e380750f5a) (w 0x10c02e81c50fd2 0x5d86c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4746593934770302373953888607191087),(2,14832746610),(5,1581239),(8,508942495779119121),(10,1121522765012779208),(12,657604719695413264),(13,138851822311340741454767479436266256547874),(14,4612231019410489835577),(15,1245208),(16,102816619552880),(18,616563963442863287431515881586),(19,1695862),(20,896319142465953906),(21,102816619323506),(22,63),(23,120960171901073),(24,9150427329908933083256),(26,126451823632439),(27,105563586183201),(29,1035941174060408946),(30,864793393506025505),(31,134155586650226),(32,124259109585010),(33,639039),(34,121509525069977),(35,9187410899393808179233),(36,102816619053134),(37,846779546564911218),(42,9150422813657874776121),(44,136901748514982),(45,136903493574802),(46,313094175114539077319083200795513526157343),(50,12282405011),(52,8120680503),(53,522473265942971952187548246047),(54,121504021757982),(55,172123424162579667485572282637887655904356932935483402),(56,14832697374),(57,1121510117407400081),(59,9187527997933735002286),(60,972892980448223384),(62,842259452384034928),(63,6899906538517925388402),(65,12214255649),(66,118),(67,563013732679901276),(68,7084252347423149916192),(69,995410430439587955),(71,100615448510576),(72,562985691508981786),(73,9187505490932459495618),(74,41209840850640997630094059500965462042),(75,966718),(77,3948013104425213583391),(78,12886147096),(79,1035927979517992976),(81,100066095161398),(82,134704335896755),(83,8412589083910464479346),(84,113811735674913),(87,56524034345510701504708722),(88,12215099446),(90,4132552607704149123101),(91,966715),(101,5755888612985625239583),(102,62129386946608),(103,136353334870135),(106,8412688163102266630258),(108,1026939475316678801),(110,83572547919905),(113,563008783400787997),(114,8523422704277908594803),(115,1026942224498704541),(117,129204831051806),(120,58639654561377445085495434),(121,124257364500594),(123,83566574952471),(125,1053955574985621586),(126,126458401308791),(127,102262097829915),(128,942135),(129,136901345615986),(130,35667111960142563678347289),(131,16711909457),(132,7718002743),(133,966711),(134,8338730024728659574810),(138,864793393506000955),(142,85772108693537),(143,105563586494497),(144,43985767317518),(145,64876488024095),(146,1026927378205712529),(147,229),(149,1040434330541809778),(152,118761148833927),(158,128648968003619),(159,15436529694),(160,125357345972369),(161,113262784274447),(162,873792345753075846),(163,869283247090688015),(164,124804368777350),(165,14905419600110310195234),(166,6936818045460558168178),(169,10994750418568285085706),(171,508966138500620335),(172,950373333110808606),(173,10469466139),(175,134154512908402),(176,43985767284750),(177,292768064398032928),(178,1121522765146996936),(180,58639839069354975934070898),(182,1121499123834757255),(183,128651182596171),(184,12282355847),(185,126456052023415),(186,107212853870625),(187,105563586428961),(188,38883813381633849330073613609208111118),(191,297137347494716231541116469282),(192,14564294776),(193,900811744359817350),(194,116562393710707),(195,14295916658),(196,34156102363165156679475231),(197,1116998272918429726),(198,114904267309126),(200,69520835551190734189494319),(203,124258908258418),(204,18943649122957368540276134029824450600),(205,10994736881380184383498),(208,11677450286),(210,117112149532786),(212,116562259484750),(213,1053944579064422538),(217,2312459644815663563120083932143647),(219,127005875363993),(220,14161174642),(221,134704335839346),(222,1035930181091385402),(223,360331405596942367),(224,5313198257322095738912),(225,1769667),(227,508942496047685664),(228,216198623455862798),(231,70729023284837746896928815),(232,62129655382064),(233,1117021363401318506),(235,4169256927072885145630),(236,62129655578704),(237,136904634384579),(239,68726725247036),(240,117269494144196338226946082),(241,62129655578672),(242,119309226369078),(248,1022419930287661190),(250,102816619585650),(251,136905641074802),(252,136352328237120),(253,995345550931353631),(254,102816350888050),(255,100617327632498),(256,1049465171511754958),(257,684626315714240545),(258,563013181447299101),(260,292768064666533920),(261,292766965087731744),(262,1116998268691046464),(263,282280554095039643588122443794),(264,2312442300355490579888528234397714),(265,136354878455872),(266,113257214238735),(267,211692274780987406),(268,8121114686),(270,292764765326147615),(271,1017928977057505394),(272,118761484501107),(273,136354877857904),(274,563013731203112989),(275,4021872137214577958926),(276,563009333156601885),(278,14027399283),(280,4612100385331395076128),(281,118759537926258),(282,43525941701110664744263710),(284,216198623455862801),(285,136903694655602),(287,8486344547653704286322),(288,37783322480813119646203930),(291,102265050898493),(292,1121522763133411443),(293,58639839069350577686233202),(295,102265050619931),(299,8522904704549994856480),(300,4612194984015260409898),(303,53801811172330366824841242),(305,7158178969948368552070),(306,1116976274834137118),(308,292766964886405167),(309,102816619225202),(311,4464621008333423632416),(313,2434168959531839468935591106019362),(316,12550856851),(317,32989308600346),(318,32438948806682),(321,12885868608),(324,64878769872943),(332,1026934527514648733),(333,102816619479154),(336,864793393506418749),(339,9150639005689361801330),(340,292768064666468384),(341,64876488187966),(343,292766964282286097),(346,292766964349403167),(347,8412706203342051221657),(348,292764765259030545),(350,481935193277063182),(351,292759817121161233),(352,355825057190502431),(353,8633778867209890963487),(354,4612167953620597694493),(355,9187505476085763776657),(356,486447589735653418),(358,120960776151197),(359,127005875363891),(361,292766964349526048),(362,136354877857907),(363,508963937799495697),(364,837770147750289523),(365,102816619348082),(366,68727396507710),(367,16711852146),(368,8486430097902803140723),(369,292766964819157017),(375,107214867447922),(376,136903359094898),(379,842273747041992818),(380,105561438167087),(383,69521204576160153377243251),(384,846779546565034098),(386,8633580679687484071950),(389,12282200097),(393,8634004010904221769771),(394,4169256927623446257681),(395,2398355985747641892881),(396,127008090022023),(397,1035941177416278150),(401,837769589873172507),(402,85769423691809),(403,508966136822898705),(405,6912720951),(407,3948017612972643278879),(408,16711819465),(409,1499254),(411,58033752566804211332284463),(412,7718027319),(414,58830449418317),(416,105562780860449),(417,126456051949630),(418,105565599481920),(419,12281888815),(421,128656552321162),(422,136903090692231),(423,8633913922418194497550),(424,58034195383254618657267743),(426,9150287690829002162204),(427,8412706203342050951321),(428,8412688188943541469341),(429,118761081536626),(430,16711811232),(431,1035946675645587662),(432,136351656599614),(434,1425454),(435,508932599234945041),(436,7084031653450363699214),(437,127005874454574),(438,58033051509449222906961949),(443,294663884419202946561789394975),(444,7718363198),(447,9187505483234871353501),(449,2040003),(457,648579924294361103),(464,1116998272919207993),(471,360331405865246737),(474,126456051982426),(480,70729023194730019282083854),(489,107212048482320),(490,14295441555),(494,7969475375035735818254),(498,1026941674339901585),(502,409872651033993247),(515,50583642456090),(518,1117021362663121002),(530,12282380435),(532,12885868591),(533,475414919653802221417068355616),(542,1117021365884346474),(553,13490135185),(554,475412500584538248063121621023),(556,70729023284803661029752846),(560,14027399318),(566,128108541313192),(573,127005875388591),(585,277331515939561726010775109666),(608,128651249950750),(628,14352107386729908715574),(661,270248416054075421),(664,8412688189493700214941),(666,15089887040847405711394),(667,3318029),(670,14647165183078376472610),(671,14794739135668052885538),(673,14757935756351518851126),(680,98967590600828),(682,80273610948638),(687,15052993570294320398402),(697,1035908187906162790),(704,80273610948720),(708,1053922586415644778),(709,15705358563),(712,118761216123083),(752,1035942827086372998),(783,4169256924873861890073),(786,837749804301860922),(788,864771402066083904),(791,927821796849270862),(793,80273610948698),(799,1053947876390469691),(801,4612194984015730270287),(804,136347428249630),(806,562985691509030944),(813,1035907085977919535),(905,8634004070284359319583),(918,864786795631353905),(924,4353895526037841174575),(932,4169256928722756689952),(938,136354878374007),(949,80273610948732),(953,1026937277300465858),(955,1117005969500332110),(956,819735405792378934),(957,16712106137),(959,136351656632350),(963,1597590),(966,1116998272918937664),(970,8633923006042299809964),(976,8486340029205837258813),(982,216198623187427342),(983,1035923583082487942),(984,1035930179346415643),(987,102816619372691),(988,4611978786491785805853),(996,118760746262673),(1018,13893181590),(1019,563012083009585200),(1022,125358889861314),(1026,16711876713),(1031,118761350357152),(1033,360331405596811281),(1037,14497194144),(1042,106115422855322),(1053,4612095881731566354463),(1054,120960037953681),(1056,16711827606),(1057,37783396267791064020287513),(1064,58336574317521527745773648),(1067,508950193568473105),(1079,562999985160208413),(1089,2040052),(1090,16711909584),(1091,118761551716560),(1092,1035928531555958952),(1098,106113676853264),(1100,136904701575337),(1109,128108541313191),(1113,15503015966),(1114,12282380441),(1117,4611978784841914384401),(1118,878307482668359705),(1119,136355885252797),(1124,869297544366366874),(1125,127008090243279),(1132,1121523315305275545),(1138,16712007881),(1142,100617260753031),(1143,950328246959071261),(1149,126456051982448),(1151,13288808598),(1152,1116992773347090489),(1160,508963937799643153),(1163,1117019164310954048),(1165,4612194960923368357905),(1166,127005875363990),(1172,11031603344631304355874),(1178,113259361722383),(1187,927847080649941007),(1192,1035941176207663182),(1197,4612167953620597465117),(1198,1053968768856678506),(1199,118761484189852),(1200,508942495779250208),(1203,14832705692),(1208,972892980448002194),(1210,1026937277300359313),(1222,106114617516192),(1233,869287097797943326),(1237,4612194984014522097681),(1240,1026919682631098536),(1244,4612167936026263937053),(1245,562982392370028573),(1256,1026942225639555229),(1257,4612194984014454849553),(1262,10470252679),(1266,4612194984014454841361),(1267,128656686153840),(1277,8412557571358731853959),(1290,481917598943272974),(1291,216198623187427345),(1303,3947868970543292342289),(1305,32989308665882),(1306,355810761995763743),(1310,270248416590946333),(1311,105562780344367),(1318,562985691509096480),(1319,118761148645521),(1327,8412706208291061620930),(1328,4612194960923368480800),(1330,75264044981717607803781277),(1338,355820107844632593),(1348,7158160957197448724614),(1353,85769423691837),(1356,85769423413275),(1358,8412557569709464420508),(1362,1116992773615968284),(1366,873798942822842502),(1370,927784408554381371),(1371,61577013731387),(1374,136354877857822),(1378,126456051982451),(1380,70728875710867016419557407),(1384,136351656632410),(1385,1053944574902657067),(1386,136351656673399),(1387,927843781712404495),(1388,1053968764628787306),(1389,927820693310414895),(1391,1116994974384054330),(1395,136351656632432),(1396,1035927980054863896),(1398,128656685768782),(1404,1117019163908300858),(1411,126451824091248),(1414,127008090218646),(1440,85772108431393),(1446,9150233644879191466009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a9a03ac1270ee5 0x4ee34085a1145e 0x126409d80dd00b9 0x304098800b0e5a) (w 0xd8c02480430342 0x1a4c55b82b480bb 0x30402e86a90406 0x2c02181a1147e)) (q (w 0xefc24e83630092 0x8840ac806b0942 0x13f416a405d877e 0xd8c0218097093a) (w 0x1741d68187077e 0x2c09c841480bb 0x2b4c03781ce8407 0xd8c021820301de))) (q (q (w 0x37401c800b147e 0x73e1d5877280df 0x204029805100de 0x8bc0d7818f02f6) (w 0xabc15f8a17012e 0x12741b1804300be 0x2ab40058a3f06ea 0x49c06e82f30262)) (q (w 0x94402c80a480a3 0x13f419884ff1156 0x1442c982710b62 0x10c06e8163093a) (w 0xefc0ac80a106c6 0x1460058a3f0182 0x25c34084e30091 0x1a943538367032a)))) (q (q (q (w 0x68402886a90b42 0xdcc24e84a10932 0xd8c021806b00ba 0x122028c1590016) (w 0x1a9409d805386f2 0x10f202ec00b0086 0x29427e8af9032a 0xa3c0ae82510516)) (q (w 0xabc15f8a17012e 0x169c1f6859e80d7 0x17403585a900a6 0x28fc556804f009a) (w 0x128424e84990342 0xe3c17983630086 0x4c4028833b0016 0x1360508159077e))) (q (q (w 0x882027c10f0831 0x6ec03b4053910e 0x71a02ec4fd09fe 0x88c57c85ed052a) (w 0x93c04b84070d3e 0x17420980d907ee 0x14c0248187060e 0x684005838f05e6)) (q (w 0x13c09383630086 0xd24250849d06de 0x13402883bf02b2 0xbcc1df8131155a) (w 0x1a02026c3c30142 0x25a028c115048e 0x6f2029c407076a 0x139c085405d806a))))) (q (q (q (q (w 0xdcc2c8834a80d7 0x61c24e834280df 0x10c179806f0ee6 0x15ca037c12706c6) (w 0x8c24e877900d6 0xefc02680a100de 0xcac34740238786 0x8e24c802280df)) (q (w 0x4d415b81cf0831 0x1d2203bc12705e6 0x20630a86050316 0x29602680cf004d) (w 0x53c12782bb0f29 0x6ec038846d00a6 0x13fc0c280450206 0x4a41fb83ab0ef6))) (q (q (w 0x127420c84130932 0x1dc1b18043071e 0x1340118007018e 0x1e05283bf0142) (w 0x294003805b0ee5 0x128409380a105e6 0x8e0938530800f 0xc1a021c1270281)) (q (w 0x49c3fe4045824e 0x14e0938974809b 0x299202dc12713f5 0x49c1f240a1824e) (w 0x33e0938124814b 0x26c2081c1271539 0x49c4e84115824e 0x39e09380e6824b)))) (q (q (q (w 0x92098c127058d 0x49c52f4025824e 0x50609383568277 0x352053c127014d) (w 0x49c07240d5824e 0x24e093809281cb 0xa6206cc12701b1 0x49c1ac4159824e)) (q (w 0x49e093837e830b 0x5560aa805b00b1 0x2c320c5c2ab0d61 0x181a0d7c8cb000e) (w 0x73e17482e70582 0x181c17582e907d9 0xbb417387388407 0x1aec24e818a846f))) (q (q (w 0x62e32882cb046e 0x73e24e81cf0d61 0x19440c584e70d76 0x8de1ec81ae8317) (w 0x139c123c49f0d75 0x22120c5c18b0216 0xb9c002818d831a 0xd1c335425185d2)) (q (w 0xd8c12842778316 0x9460c5866b0092 0xb0426f82470ca1 0xb40248607012e) (w 0x62c33582e905ce 0x1a0a128c2510d96 0x80e35a82510406 0x1942128c2951479)))))) (q (q (q (q (q (w 0x138c13b41cf839e 0x19440e786bb0406 0x80c2718246839f 0xccc33541cf839e) (w 0x4520c5c1cf0316 0x22120aac15502da 0xbcc544416d80a6 0x3bc07681f1032e)) (q (w 0x512077c26b03ea 0x16e0d3819f00b6 0x170c2d081170c09 0x22f42e340dd81ba) (w 0x20f4026419f8c12 0x73e5738096834f 0x8540f8c1070579 0x25c573849f0342))) (q (q (w 0x1bb424e86dd000a 0xb424b87170256 0x73e01681ce8407 0x2b41ed812901a5) (w 0x1c8c54981de848f 0x8c41a9849284ef 0x2a4c31e827701f2 0x17d439187b902fa)) (q (w 0x6d401682d10112 0xb4168808904ee 0x3e61f480e68113 0x2120dac3050db9) (w 0x6141ad4231960e 0x9de11e8ae707b2 0x2ec0dc83db078d 0x5c13b80968503)))) (q (q (q (w 0x3e40a04277805a 0x6941d9815e81f3 0x7fc00b841700ea 0x1c820a0c2770cf2) (w 0x50405087231086 0x2c3548119002e 0x19e41b180490d26 0x614016861504ee)) (q (w 0xdd40da4141802e 0x1401d8417092e 0x10c2d68061011e 0x3c00b81410dba) (w 0x9dc33c86150dda 0x3e40c241418baa 0x33c1f4818281f3 0x2406980d104aa))) (q (q (w 0x2e405681ff002e 0x2b613b86790282 0x212068c28f05c5 0x7fc21240d391f6) (w 0x3b4068824a8283 0xae40d080170012 0x4bc35485d504ba 0x50433c812d0b5a)) (q (w 0xb430a80ad0252 0x1a4c55b82e28013 0x1aa40a086790012 0x2b4094812f0baa) (w 0xc5c0d040098c2a 0x23c021891d0b5a 0x240078017160e 0x2b6016800b0d52))))) (q (q (q (q (w 0x25a068c12901f1 0x1aa43498297015a 0x94a056c02d0016 0x3c056821b011e) (w 0x5c06740ad8e46 0x2b408c85d50682 0x2b600586a90c2a 0x2b433c83390011)) (q (w 0x2a640444009805a 0x2c35483250c2a 0x17d4376872307fa 0x68448e8b068113) (w 0x1a4c04489b9010a 0x17d4007808f04f2 0x19e400487230c2a 0xe32007c02d0202))) (q (q (w 0xcc40fb805300ea 0xfac3bd84191036 0x3c1404075826a 0x1c5c05a86dc8113) (w 0x23ec1ec8497035e 0x1bb4005808515ce 0x240658614811f 0x1b7437684970e2e)) (q (w 0x30c47d8096815b 0xb400780ad0076 0x88c1ec82328077 0xea04bc00f11f6) (w 0xb8a013c097004e 0xee35486791526 0x9b4133820f04a1 0xa8429582090326)))) (q (q (q (w 0xec11e802b0d26 0x1aa401384970e2e 0x2242ea8b41011e 0x242fa86fd011a) (w 0x26016800f0c2a 0x732007c02d0395 0xb40b14027805a 0xee01682a88057)) (q (w 0x932044c02d0411 0x62c2af408d805a 0x2b60168218812f 0x95a00dc02d0035) (w 0xb422c40b5805a 0x33e01682dc8197 0x2076c02d062d 0xb40344001805a))) (q (q (w 0x3e6016835480d3 0x1ba040c02d0101 0xb41b0406f805a 0x3be07782f6805b) (w 0x53410b82bb031e 0xb6c0ae8151029e 0xd94135829b047e 0x854097c00b0042)) (q (w 0x1854069802106ca 0x48c27481e082bf 0x99c14d815d146a 0xa3c08c808904e2) (w 0xd942c0804b0c2a 0x8411983190d52 0x18f437e823d0016 0x31a0b1c43b0dba))))))) (q (q (q (q (q (q (w 0x60e0fe83c90406 0x113c27c81bb12e1 0xf6403a81fd0306 0x2c0e7800b0d8a) (w 0x60e00580d280eb 0x1d60c180751191 0x125c03a849d13cd 0x23c2fa40758306)) (q (w 0x1d603a807d0c2a 0x1d4005820301a5 0x21416d8ae680eb 0xa4069407d87b2) (w 0x23e02480d28053 0x57e0af818386c6 0xcfc042818d15cd 0x58c38b86dd000a))) (q (q (w 0x17540af8497035e 0x1f41e483090dda 0x58e09489e682bf 0x125c18880451036) (w 0xf1c0c383c90d8a 0x104a022c15f00fa 0x14022831b08c2 0x23a022c07d0792)) (q (w 0x1f40228363035e 0x1141018028808b 0x60a014c07d0792 0x127c47d4045893a) (w 0xf640e7407d810a 0xd9403a8428811f 0x24063407d80fa 0x1424b841502c6)))) (q (q (q (w 0x23c03e88fb0406 0x150a004c029008a 0x4bc138853f0876 0x2240be81dd04ce) (w 0xa3c08c8085056a 0xd942ea8615042a 0x8406280c1029a 0xa40228009047a)) (q (w 0x18f437e80750d52 0x8611e805c8013 0x212014c20d0109 0x2b14042404585aa) (w 0x1d6080808280bb 0x21203ec0b70c05 0x1104007408f89c6 0xa9a097c0cd018b))) (q (q (w 0xacc15885510262 0x9ac3db816900b6 0x16cc07786d10536 0x46401b811b0bb6) (w 0x46600586af021e 0xea0afc4df0109 0xd9400586af05f2 0x5341294163851e)) (q (w 0x58c0b4c1f504d6 0x162c0b7810c82c7 0xbdc06d86f30936 0x7d4129847b00fe) (w 0x186a03fc04902c6 0xd9203fc07f0232 0xf6c06340db8312 0x18ca086c7870386))))) (q (q (q (q (w 0x16242c084890592 0x1dac24e84970c5e 0x2cc3c34119831e 0x2ce2738167011a) (w 0x162431782590b01 0x2cc1b2849b0942 0x65c10386d10c66 0x4642b980af0ef2)) (q (w 0x5140a482f3031e 0x2be08c8573011e 0x2ce26f81650d99 0xbcc17d84a1010a) (w 0x46608c8573028a 0x7a42aa81430391 0xbbc0a1c00b0c52 0x4243bc41498b02))) (q (q (w 0x12642c081490286 0x189408c83650356 0x2be0a2818f015e 0x15cc17982fb0165) (w 0x23b400b80ae8167 0x3a434040af81e2 0x59c32d40f18d3e 0xbf40c081c28213)) (q (w 0x1411680e68233 0x182408b85a28287 0x3400b810c822f 0x20f2086c00b0086) (w 0x18241eb804d00e2 0x10543e48070809b 0x2a94042404d809a 0x43c02681110016)))) (q (q (q (w 0x10520a2c10d003e 0x4040024149834e 0x5241ec8a4f02c7 0x2c04181450bd2) (w 0x434087804d0222 0x58c041410d803e 0x7c08b81590016 0x1862088c10d023a)) (q (w 0x10541ec8069169a 0x43c00f810d0222 0x58a034c00b0106 0x70c1ed841502b2) (w 0x3e42fd410d87b6 0x43c42882c281f3 0x1c41ba83f70932 0x106420a8967071a))) (q (q (w 0x16b42d9810f1036 0xe3404980f90226 0x106440d896700e2 0x4341ed841502ea) (w 0x43c005808300d2 0x1403b880e8127 0x24c03bc3db082a 0xd92049c10f00d2)) (q (w 0x40406a40f9893e 0x43c034809307b6 0x212034c00b0106 0x84042409395f2) (w 0x13e1ed804e81ab 0x43608f804301b9 0x13e0068069009e 0x5dc1ed80e70829)))))) (q (q (q (q (q (w 0x34034810f01ba 0x47a027c04f066a 0x1a402780330086 0x1a40864033801a) (w 0xf6c06b404f801a 0xcc087804f017e 0x6140a184148067 0x2fe0098042809f)) (q (w 0x18a205dc0bb048d 0x662aa80190236 0xf1206bc7550109 0x1e3fa830f000e) (w 0x1062088c19f0219 0x70c08783d500a6 0x3641a8411387b6 0x1a40e181130aaa))) (q (q (w 0x62089c3db0066 0x1a408981770176 0x6603481110066 0x6400980c90219) (w 0x2fc00c403380d2 0xdc18580748177 0x106201bc0690176 0xdc0bb83db009e)) (q (w 0x640098033013a 0xd9200cc069021e 0xa5405a4033833a 0x13e147803a806f) (w 0x20ea034c0ad0d29 0x1440444075859e 0x2fe05686e08177 0xa44488832102fd)))) (q (q (q (w 0x204c18a802b0526 0x19142d881f306fa 0x10c01b85f88057 0x10ec36687210056) (w 0x127403480bf015a 0x1c8a015c0290032 0x13840d9836500ea 0x214390843b15ce)) (q (w 0x1a4c37684970e2e 0x15201bc02b0dba 0x10c05d4069836e 0xdc03480110b3e) (w 0x30447f40118d0a 0xb0410e830900aa 0xdc008836503d2 0x4624b8691067e))) (q (q (w 0x7a4033864d0781 0x125c01b849f06ca 0x2ad405a40118022 0x4601b80110d0e) (w 0x1a24375849f01b5 0x125c01b80110da6 0x19f41208ad48023 0xff456a403781d2)) (q (w 0x138405885e3065e 0x2b443bb8adf006e 0x125c0088085081a 0x6e00d89608023) (w 0x4201bc1e90439 0x10bc0f14011893a 0x125c3534055885a 0x10ec11e836b0366))))) (q (q (q (q (w 0x1a740fc86810d3e 0x6424e80110056 0xae24d83648023 0x372034c29705a5) (w 0xbe08780d1005e 0x76203ac0110089 0x1a05fc33d0916 0x24a003c0e7024a)) (q (w 0x57c37440c98022 0x199a068c0e90de2 0x5c41b2406f80de 0x1c5426f80b681b7) (w 0x37606480110e52 0x8ac0f681ef0331 0x9ec41d864d038e 0x39e0748297149a))) (q (q (w 0x1c1403a846f0e42 0x1a5437880d7047a 0x39a074c01101ba 0x11bc11184df0dea) (w 0x21426f86e9047a 0x1d406e80e90126 0x24e00880d70022 0x25621e82970129)) (q (w 0x122414b801d1499 0x34421e80950446 0x37400880c9010a 0x4406b80750126) (w 0x4600c80110426 0x2b5c0f4812f0109 0x2c016401d8d26 0x16c409b8148805b)))) (q (q (q (w 0x2b4419f86cd10ae 0x1034270877715ce 0x125c0058005010a 0x6cc07c4075805a) (w 0x19c433786670cee 0xb424b80750127 0x21ba016c43b0016 0x19fa03ac225095e)) (q (w 0x19c433385e3040a 0x25600581010146 0xf241e281b9018d 0x16ac16281468147) (w 0x58440985950b4e 0x9f40ca85f28193 0x32c07d82451376 0xe3c24f836500ce))) (q (q (w 0x125c0648309078a 0xb34127888506ea 0xf640028415026e 0x326042802d012a) (w 0x1b8c36d80e30bd5 0xb3424b80c90da6 0xb404a83d9000a 0xf6400282cd0e26)) (q (w 0x24c04a8497005a 0x10ec0058095092e 0x2c02e402d893a 0xb40374093805a) (w 0xbc412f406f8016 0x178c1af829d07fa 0xc8c002841302e6 0xd407e83b50162)))))))) (q (q (q (q (q (q (q (w 0x126404980850eaa 0x1be037802d0016 0xb400580d50161 0x13241fe80868127) (w 0xed444185e302e6 0x1d5401088fb12ba 0x1bc016800b010a 0x2b24337402d8126)) (q (w 0x3ac042406f8ce2 0x7ac03180c4810f 0x12841b2409385ae 0x21424b8020812b) (w 0xb4324807c818b 0x3260b5836480fb 0x128a065c1a306c9 0x7541b240d1838a))) (q (q (w 0x38e0e287ae81bb 0x2222073c1c5047d 0x2bc1b240e9838a 0x3ae4c68364815f) (w 0xd92018c03106c9 0xb641b240fb84c6 0x44624e80d4821b 0x44e1be80630579)) (q (w 0x165c4f280eb1345 0x183411485dd0262 0x186c26086150c26 0x22544f280f881d7) (w 0x182c30a861b01d6 0x44401686030c26 0x35603e80d5018a 0x180406a838300f9)))) (q (q (q (w 0x1842016c00b005a 0x1ae016801100d6 0x4c203ec1d70c29 0x28401740d5825a) (w 0x1a6c01e802f821e 0xa8c139403d805a 0x3e40de40a18912 0xa22075c23d010a)) (q (w 0x8601686810042 0x8dc34383770c05 0x9bc34a80210512 0x1a4c016868101d6) (w 0x18c1be82268043 0x82031ca75064e 0x3e403540218032 0x3ae1f081ae80d7))) (q (q (w 0x7e2088c02d0689 0x115208bc02d047a 0x1a7c31f869d01b2 0xd4302823707b2) (w 0x1aa435381170222 0x84062802d0d36 0x16cc0b783ae81b3 0x904088c61b0dc6)) (q (w 0x364052812902b6 0x104c1ba8415018a 0xd411b800507b2 0x42c08bc1190042) (w 0x476035810109d6 0x47400f825d0381 0x36606c80210216 0xeec420809912e1))))) (q (q (q (q (w 0x36402981f7030e 0xf640028413023a 0x42c01a8119046e 0x40411e806b09d6) (w 0x4404040538042 0x1ae029823d005a 0x1ac08084eb022d 0x251c1ee4081810a)) (q (w 0x181434f80f10d3a 0x70204cc02d0d4e 0x105401680bb025a 0xf6404c825d000a) (w 0x4040108035046e 0x7c062805300d6 0x7e00c80850102 0x18543028abd0511))) (q (q (w 0x127404a802d0022 0x298400f867e8043 0x20c01ac6670cd2 0x25400f8679005a) (w 0xb404786a480a7 0x1a3c271828880d7 0x6a040c0950d26 0x1bd410582910526)) (q (w 0x138c0f481950c6a 0x7c0428b0715b2 0x1ac04080950932 0x3fc04887228037) (w 0x1f4302406b95a6 0x8bc050407d8c06 0x8411b801a8103 0x1c02881de8037)))) (q (q (q (w 0xf6416f813b07ee 0x1aa435386af0912 0x126400d802d0d36 0x1440e340838042) (w 0xb7c08c813b000e 0x84275802d07b2 0x1e041801b012a 0x20c003806b0d25)) (q (w 0xb403e8499012a 0x1cc1e94007812a 0xf4017811b033e 0x14c1a6802d0152) (w 0x6e003810f0042 0x1814304802f008d 0x8401680070036 0x1c5445d85a8800f))) (q (q (w 0x8623388e48037 0xb400383690d39 0xf640280cc805f 0x11e00383130d0d) (w 0x2da029c0690e45 0x1a600f8667158a 0x3d2035c0430b51 0xc7404b80570156)) (q (w 0x116c23684b3017e 0x14d427f8a330a6e 0x64c133826d0296 0x1e842f8827b0112) (w 0xf6403d80430f62 0x1a3c01686a503b6 0x1c04286f50c6a 0xca40fd888480af)))))) (q (q (q (q (q (w 0xf241c7839905fe 0xf64003884105c2 0x1aa039c6e90d1e 0x1d414b85f1062a) (w 0x15c42b85a880d7 0xe4015870d067e 0x30c0608573013a 0x184436c86e900e6)) (q (w 0x43401680db011e 0x8c4022800700d2 0xb7c002816c80af 0x114c03880a480d3) (w 0x2af404240718c12 0x1d6016801100e7 0x16843538061005d 0x1c01686050d3a))) (q (q (w 0x167c4d58690805f 0x1ee48d85a480c3 0x165c2d3809b0b55 0xbc030807b1236) (w 0x41c088835f071e 0x140ed8069110a 0x15c015800707b2 0xe4c1ee402f80ea)) (q (w 0x1b7436283d900d2 0x185438b80ff0dda 0x1c03a802b005e 0x4455e402f80ae) (w 0xdf400e4057805a 0x1a4c343868f0b3e 0x168200ec02f000e 0x138c030c0690126)))) (q (q (q (w 0xb4354869d0d4a 0x21402b802f000e 0x1ba4035871480eb 0x1ae2718b070d1e) (w 0x15c00380690039 0x1a200ec075010a 0x15c03a806b000e 0x4bc00d407b810a)) (q (w 0x1ac00e8005020e 0x28fc042805700ea 0xbc03d8935005a 0x1ac00e8053000e) (w 0x1ec51f808500ea 0x4ba00dc02d005e 0x140348107126a 0x184430a84e303d2))) (q (q (w 0x21402b80750036 0x21200dc02f000e 0x3400980170166 0x3e400dc0070036) (w 0x167c0318690803b 0x177414a8268805f 0x14e038804304ca 0x22cc02989351429)) (q (w 0x1854301860503d2 0xb4008801b000e 0xb401a4011803a 0xf7434f4035803e) (w 0x179c06f84970d4e 0x1a04302869d128e 0x3541ec8007005a 0xb402880b480a7))))) (q (q (q (q (w 0x7400d805301aa 0x22c20a40518022 0xf2029c3d906ba 0x14c09c80e5020e) (w 0xf6446c8051147e 0x4400d8007005a 0x169201ac01d006a 0xbc00380470472)) (q (w 0x18144a38178805f 0x1c00f802d0d02 0x7a4326802e807b 0x7a400f8001069e) (w 0x10ec01a8497007a 0x7402889350036 0xf640084001800e 0xf7424b87168023))) (q (q (w 0x7410a86dd01fe 0x430a86ed000e 0x1b42000c0110036 0x1b1407c81c7052e) (w 0x6c000869b0d0a 0x9d4000c019005a 0x461428000800f 0x200dc2870001)) (q (w 0x1c0cd401d851a 0xb60fa8000803f 0x2017c0330001 0x9fc00040338196) (w 0xf610f8000806b 0x2023c0e70001 0x209400040518536 0x15e13c800080a7)))) (q (q (q (w 0x2031c12b0001 0xbdc000404b8096 0x1d6081800080d7 0x203dc3010001) (w 0x16400040498092 0x1f60a6800080b3 0x2041c0070421 0xc4000408981e6)) (q (w 0x22e07d80008063 0x2003c00702a5 0x3bc000408f82aa 0x16e02d80008123) (w 0x203fc07f0001 0x5a400040098012 0x24e06480588003 0x22a01dc2a50075))) (q (q (w 0x19fa045c02f011e 0x19a405885e30076 0xfe45f803e8077 0xfc00d4035806a) (w 0x8b417f835e8037 0xfc1d68882807f 0x88201fc3d906be 0x5418184ff065a)) (q (w 0x13f200ac3d9007e 0x215c04f403f83ee 0x25741da8069067e 0x4fc04288fb12a2) (w 0x35c02e80950056 0x1ec0208034811f 0x162c0478045005a 0x2b401840358056))))))) (q (q (q (q (q (q (w 0xc6047803500d6 0xbc04580650229 0x1aa017c08f0126 0x23c018802f002a) (w 0x374057402f812a 0xbc0088033011e 0x6e020801a8023 0x162c0478045005a)) (q (w 0x52017c0110056 0xce0178031812a 0x22d4034813912bd 0x104048809507b2) (w 0xac2c5800b0066 0x46008808f005e 0xbc00880310059 0x1a008c0f9011e))) (q (q (w 0x1e13981b11252 0x178a015c2350c29 0x19fc338895b0162 0xc633b866f005f) (w 0x404300805d092e 0x4040f2805d035e 0xa8c0bd80068067 0x28d40e4821d053e)) (q (w 0x1e03381e9056a 0x13fc02c846b1155 0x125c00a8044806b 0xb4c0408960802b) (w 0x2b4390404183d2 0x3541b685e680bb 0x4435783370d4e 0x54032c00b0d4e)))) (q (q (q (w 0x8c2fd406b8066 0x4841ee837501c2 0x19c38e816f0de6 0xe400340238022) (w 0x55a003c4eb0b12 0x1c2448039900a 0x1e00883d90046 0xc64003813d0c61)) (q (w 0x10ec1ec802100ae 0x1ac00881e900aa 0xe2003c033002a 0x1a74576802187b2) (w 0x54008800b000e 0x5400880d10066 0xcc0058028800f 0x1043944023800e))) (q (q (w 0x21426e871b0c8a 0x54008843b0046 0x1e0038045000e 0x256c2fa80e503e1) (w 0x1c5c36e87230dda 0x1c10a823100ba 0x82003c0150022 0x54309861b0912)) (q (w 0x1c30a800b0c0a 0x186200ac0330022 0x1e0038015015a 0x5440714015893a) (w 0xd3400880590492 0x1e00a80070066 0x6400380150089 0x19a408286a4800f))))) (q (q (q (q (w 0x178405140158c0a 0x542e140218826 0x8e4b08010802b 0xa62e4825d0cdd) (w 0x19a435284e70029 0x1a942738282802b 0x97430040338cd2 0x48c00840398b6e)) (q (w 0x20c001801e8083 0x6b429e808d0a9a 0x139c0b38191042e 0x5413080f704b6) (w 0x19a42e189470d4a 0x1c30286270d42 0x258406940038022 0x11bc24b80030022))) (q (q (w 0x80447785e2802b 0x97427f83b50162 0x1040b98ae901fa 0xc00a89010052) (w 0x5401c846f092e 0x6424b846f0006 0x9c0c780908007 0x5440a7815d0576)) (q (w 0x1c02380510002 0x1c02480670022 0x5624b80018022 0x1fa00fc0230c29) (w 0xc00386a9019e 0x8c03089168047 0x4402486a50d52 0x8e0038003092e)))) (q (q (q (w 0x99402383d90069 0x440118001003e 0x640038003092e 0x441bb80088003) (w 0x7c434f4003800e 0x1a9c4a3878d000a 0x8e00380110d3a 0xe001802f0ced)) (q (w 0xe2c1c481870049 0x142d288850352 0x25443bb80290572 0x1c04280230006) (w 0xe00c80110002 0x18042db825d003d 0xe00186050032 0x7a4007815d00a1))) (q (q (w 0x122007c0070022 0x6a00fc00700ca 0x190c23e841d031e 0x1a7c354833f0912) (w 0xb4353807f003e 0x400180070092 0x19c007401b8c0a 0x3e00380490022)) (q (w 0x18c2aa804f0095 0x3c0f4814101a2 0x4400c80070012 0x600080030036) (w 0x41b180490065 0x8dc0004003800e 0x42001c003001f 0x7a401d401b8c3e)))))) (q (q (q (q (q (w 0x214574801b0022 0x1c00083630092 0x3c00380030012 0xd8c02481f90007) (w 0x22007c0070002 0x3c00183a1006e 0x4400383630092 0x1dfc042400f8002)) (q (w 0x124001800f0037 0x64003800106c6 0xe17880788003 0x3e0e48109042d) (w 0x7e30582d71129 0x3c33782d70b39 0x63c27f845b003e 0x105449a89dd003a))) (q (q (w 0x1403482cd0042 0x125c00583d90006 0x1c00080090022 0x125c000800b01ae) (w 0x28c4ee80528007 0xdd403a81bf0612 0x22640028885059a 0x400583d90476)) (q (w 0x742007c011000e 0x10541ba813715b6 0x441ec8005110a 0x3c57680070dba) (w 0x132007c0010006 0x184c30d802b026e 0x400180110c16 0xc00880d1001e)))) (q (q (q (w 0x763bb8084801f 0x44c55280430b61 0x2b5427086f112b6 0x1c004812303a6) (w 0x74000800b0022 0x400780030016 0x4001800b0062 0x3c000800b0036)) (q (w 0x1ba2007c49d0007 0x25c430885f111de 0x5cc07e84e70112 0x162c0058127010a) (w 0x400180070932 0x23bc338401d801e 0x1c04483d912e2 0x2c05885e30c02))) (q (q (w 0x162c00e867f0002 0xc000800b0932 0x2c00780d7001e 0xddc4a840018002) (w 0x90c10e4003810a 0x24415d400f8f5a 0x3a402d8151029e 0x16405c80bd00fa)) (q (w 0xb4000801104a6 0x1ca00ec497000e 0x5624b801d002a 0x2200ec4970065) (w 0x126400880070006 0x257a001c01d092e 0x3b42ce8133007e 0x19fc05885e3054a))))) (q (q (q (q (w 0x441f5801d0006 0x35a001c001000e 0x540438003092e 0x22d400040038032) (w 0x28fc0074015805a 0x1c09980a6803b 0x274c34e401f8002 0x7c2d08a3f01d6)) (q (w 0x4435386af0d52 0x1ba010c0010006 0x24d40428a3f001e 0x4001801101d6) (w 0x7e4010c021003e 0x10343fb8ad48047 0x241ba81e9010a 0xc00881330836))) (q (q (w 0x6bc00280230042 0x16003800107b6 0x256c552801d0161 0x10345688ad50eee) (w 0x6bc0028935010a 0xc000801107b6 0xcc002c0230042 0x79c007803a8013)) (q (w 0x24042809f00be 0x160088005003e 0xa2403681070fed 0x165c0f380070c2a) (w 0x6c008800100e2 0x1430286130c36 0x1c00a80190006 0x4d400380768007)))) (q (q (w 0xbd4000c0030002 0x1600680008007 0x2003c2f30001 0x5c00040098026) (w 0x139c01e866c801b 0x4001800709c6 0x10aa001c6bd010a 0x1e1c1ed80c70016)) (w 0x3400c81190386 0x1600080050012 0x1400080f90005 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h61 h79 h92 h95 h107 h109 h112 h120 h123 h125 h126 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1231 u120 120),(R u112 Z2368 112),(R Z3964 u79 79)⟩,⟨(R Z377 u136 136),Z1479,(R u119 Z2727 119),Z4050⟩,⟨Z713,(R u98 Z1735 98),(R (R Z3123 u92 92) u128 128),Z4147⟩,⟨(R u82 Z997 82),(R Z2032 u48 48),Z3823,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1280,Z2512,Z3984⟩,⟨(R u65 Z447 65),Z1514,(R u127 (R u119 Z2852 119) 127),Z4071⟩,⟨Z791,(R u34 Z1802 34),(R u63 Z3268 63),(R Z4163 u120 120)⟩,⟨Z1059,Z2117,Z3903,Z1059⟩⟩,⟨⟨(R u65 Z221 65),Z1345,Z2603,Z4011⟩,⟨(R u107 Z548 107),(R u63 Z1562 63),(R (R Z2959 u123 123) u125 125),Z4094⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,Z3493,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R u107 Z2205 107),Z3924,(R u82 Z1120 82)⟩⟩,⟨⟨Z309,Z1402,Z2665,Z4031⟩,⟨Z622,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u63 Z3025 63),Z4112⟩,⟨Z924,(R u98 Z1949 98),Z3661,Z924⟩,⟨Z1187,(R u107 Z2259 107),Z3943,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1236,(R u63 Z2398 63),(R Z3968 u79 79)⟩,⟨Z403,(R (R Z1496 u95 95) u125 125),Z2755,(R Z4055 u109 109)⟩,⟨Z722,Z1746,(R (R Z3200 u61 61) u190 190),(R Z4151 u126 126)⟩,⟨(R u82 Z1009 82),(R u112 Z2052 112),Z3855,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2539,Z3988⟩,⟨Z471,Z1520,(R (R Z2883 u55 55) u184 184),(R Z4075 u120 120)⟩,⟨(R u112 Z816 112),(R u98 Z1826 98),(R Z3290 u48 48),(R Z4167 u126 126)⟩,⟨Z1072,(R u98 Z2145 98),Z3912,Z1072⟩⟩,⟨⟨(R u65 Z232 65),(R Z1364 u155 155),(R (R Z2619 u55 55) u179 179),(R Z4016 u126 126)⟩,⟨Z565,(R u63 Z1569 63),Z2965,Z4098⟩,⟨(R u82 (R u65 Z866 65) 82),Z1882,Z3500,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1153 u55 55) u151 151),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3928,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z329,Z1407,Z2682,Z4035⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R Z3042 u43 43),(R Z4127 u109 109)⟩,⟨Z941,(R (R Z1982 u55 55) u167 167),Z3690,Z941⟩,⟨Z1191,(R u112 Z2267 112),Z3948,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1260,(R u112 Z2476 112),(R Z3975 u79 79)⟩,⟨(R u1 Z421 1),Z1501,Z2768,Z4060⟩,⟨Z778,(R u107 Z1780 107),(R u63 Z3235 63),Z4155⟩,⟨Z1027,Z2070,Z3891,Z1027⟩⟩,⟨⟨Z159,(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),(R Z3997 u109 109)⟩,⟨(R Z510 u66 66),Z1532,Z2922,Z4079⟩,⟨Z820,(R u98 Z1836 98),Z3325,Z820⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3916,(R u18 Z1083 18)⟩⟩,⟨⟨Z244,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u119 Z2627 119),Z4020⟩,⟨(R Z612 u92 92),Z1606,Z2991,(R Z4102 u126 126)⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3559,(R u82 Z907 82)⟩,⟨(R u119 Z1159 119),(R u112 (R u107 Z2250 107) 112),Z3934,(R u119 Z1159 119)⟩⟩,⟨⟨Z342,Z1413,Z2706,(R Z4040 u109 109)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1692 65) 98),(R Z3092 u188 188),(R Z4131 u109 109)⟩,⟨Z960,(R u119 Z1990 119),Z3729,Z960⟩,⟨Z1201,(R (R Z2299 u61 61) u173 173),Z3955,Z1201⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1268,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z3979 u79 79)⟩,⟨(R u65 Z434 65),Z1507,(R u127 (R u119 Z2846 119) 127),Z4065⟩,⟨Z783,(R u107 Z1792 107),(R u63 Z3246 63),Z4159⟩,⟨Z1046,(R u107 Z2094 107),Z3899,Z1046⟩⟩,⟨⟨Z194,(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z4007⟩,⟨Z541,(R Z1551 u126 126),(R (R Z2938 u61 61) u185 185),Z4090⟩,⟨(R Z824 u79 79),(R u98 Z1841 98),Z3445,(R Z824 u79 79)⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3920,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),(R Z2644 u123 123),Z4027⟩,⟨(R Z617 u92 92),(R Z1631 u160 160),(R Z3016 u126 126),Z4108⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3633,(R u82 Z914 82)⟩,⟨(R Z1176 u95 95),(R u112 (R u107 Z2255 107) 112),Z3938,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z1470 u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4046 u120 120)⟩,⟨(R Z695 u142 142),(R u34 (R Z1729 u2 2) 34),(R (R Z3118 u123 123) u128 128),Z4143⟩,⟨(R u18 Z971 18),Z2017,Z3773,(R u18 Z971 18)⟩,⟨Z1214,Z2336,Z3959,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1232 u120 120),(R u112 Z2370 112),(R Z3965 u79 79)⟩,⟨Z398,Z1481,(R u119 Z2739 119),Z4051⟩,⟨Z716,(R u98 Z1736 98),Z3195,Z4148⟩,⟨(R u82 Z999 82),(R u112 Z2039 112),Z3849,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1282,Z2513,Z3985⟩,⟨(R u65 Z449 65),Z1515,(R (R u119 Z2855 119) u120 120),Z4072⟩,⟨Z794,(R u34 Z1810 34),(R u63 Z3269 63),(R (R Z4164 u120 120) u126 126)⟩,⟨Z1063,(R u34 Z2119 34),Z3905,Z1063⟩⟩,⟨⟨(R u65 Z226 65),Z1350,Z2614,Z4012⟩,⟨(R u107 Z554 107),(R u63 Z1563 63),(R (R Z2960 u123 123) u125 125),(R Z4095 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z3495,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1126,(R u107 Z2211 107),Z3925,Z1126⟩⟩,⟨⟨Z310,Z1403,Z2671,Z4032⟩,⟨Z628,(R (R Z1656 u95 95) u128 128),(R u63 Z3029 63),(R Z4113 u126 126)⟩,⟨Z926,Z1958,Z3665,Z926⟩,⟨Z1188,(R u112 Z2261 112),Z3944,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1247,(R u63 Z2402 63),(R Z3969 u79 79)⟩,⟨Z405,(R (R Z1497 u95 95) u125 125),Z2756,Z4057⟩,⟨Z723,Z1752,(R (R Z3201 u61 61) u190 190),(R Z4152 u126 126)⟩,⟨(R u82 Z1012 82),(R u112 Z2055 112),Z3857,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R u34 (R u18 Z2551 18) 34),Z3992⟩,⟨Z472,Z1527,(R (R Z2884 u55 55) u184 184),Z4076⟩,⟨Z817,(R u98 Z1827 98),Z3317,Z817⟩,⟨Z1075,(R u98 Z2148 98),Z3913,Z1075⟩⟩,⟨⟨(R u65 Z237 65),(R Z1366 u155 155),(R (R Z2620 u55 55) u179 179),Z4017⟩,⟨(R Z587 u140 140),(R u63 Z1571 63),Z2966,Z4099⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u109 109),Z3517,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R (R u107 Z2222 107) u111 111) u123 123),(R Z3930 u109 109),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z330,Z1410,Z2693,Z4036⟩,⟨Z639,(R u34 (R u1 Z1668 1) 34),Z3071,(R Z4128 u109 109)⟩,⟨Z948,(R (R Z1983 u55 55) u167 167),Z3697,Z948⟩,⟨Z1192,(R u112 Z2268 112),Z3949,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1262,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3976 u79 79)⟩,⟨(R u1 Z423 1),Z1502,Z2776,(R Z4061 u120 120)⟩,⟨Z779,(R u107 Z1781 107),(R u63 Z3236 63),Z4156⟩,⟨Z1032,Z2083,Z3895,Z1032⟩⟩,⟨⟨Z172,(R u18 Z1306 18),(R u98 (R u82 Z2577 82) 98),(R Z3998 u109 109)⟩,⟨Z512,Z1534,Z2927,Z4080⟩,⟨(R u112 Z821 112),(R u98 Z1837 98),Z3327,(R u112 Z821 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),(R Z3917 u126 126),(R u18 Z1087 18)⟩⟩,⟨⟨Z247,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2630,Z4021⟩,⟨(R Z614 u92 92),(R Z1628 u160 160),Z2994,(R Z4104 u109 109)⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),Z3582,(R u82 Z909 82)⟩,⟨(R u119 Z1162 119),(R u107 Z2252 107),Z3935,(R u119 Z1162 119)⟩⟩,⟨⟨Z345,Z1418,Z2707,Z4043⟩,⟨Z671,(R u98 (R u65 Z1694 65) 98),(R Z3093 u188 188),(R (R Z4132 u109 109) u126 126)⟩,⟨Z961,(R Z2006 u111 111),Z3756,Z961⟩,⟨Z1202,(R (R Z2300 u61 61) u173 173),Z3956,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1273,(R (R u112 Z2487 112) u128 128),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u65 Z440 65),Z1508,(R u127 (R u119 Z2847 119) 127),Z4066⟩,⟨Z785,Z1795,(R (R u63 (R (R Z3247 u55 55) u61 61) 63) u191 191),Z4160⟩,⟨Z1048,Z2100,Z3900,Z1048⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1332 82),Z2594,Z4008⟩,⟨(R u107 Z542 107),(R Z1552 u126 126),Z2946,Z4091⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3488,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1107 82),Z2166,Z3921,(R u82 Z1107 82)⟩⟩,⟨⟨Z282,Z1397,Z2647,Z4028⟩,⟨Z618,Z1646,(R Z3017 u126 126),Z4109⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3637,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1182,(R u112 (R u107 Z2256 107) 112),(R Z3939 u126 126),Z1182⟩⟩,⟨⟨Z353,(R (R Z1471 u61 61) u157 157),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4047⟩,⟨Z700,(R u98 Z1730 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4144⟩,⟨(R u18 Z972 18),Z2018,Z3774,(R u18 Z972 18)⟩,⟨Z1216,Z2338,(R Z3960 u126 126),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1233 u120 120),(R (R Z2380 u109 109) u126 126),(R Z3966 u79 79)⟩,⟨Z401,Z1490,(R Z2751 u125 125),Z4052⟩,⟨Z719,(R u98 Z1739 98),(R (R Z3198 u61 61) u190 190),Z4149⟩,⟨(R u82 Z1000 82),(R u112 Z2042 112),Z3850,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1285,Z2537,Z3986⟩,⟨(R u65 Z452 65),Z1516,(R (R Z2880 u55 55) u184 184),Z4073⟩,⟨Z814,(R u34 Z1811 34),(R u63 Z3271 63),Z4165⟩,⟨Z1064,(R u34 Z2122 34),Z3906,Z1064⟩⟩,⟨⟨(R u65 Z227 65),Z1356,(R (R Z2615 u55 55) u179 179),Z4013⟩,⟨(R u107 Z558 107),(R u63 Z1566 63),(R (R Z2961 u123 123) u125 125),(R Z4096 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,Z3496,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3926,Z1129⟩⟩,⟨⟨Z318,Z1404,Z2673,(R Z4033 u126 126)⟩,⟨Z631,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u63 Z3031 63),(R Z4125 u109 109)⟩,⟨Z934,Z1959,Z3668,Z934⟩,⟨Z1189,(R u112 Z2262 112),Z3945,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1248,(R u112 Z2472 112),(R (R Z3971 u79 79) u109 109)⟩,⟨Z406,(R (R Z1499 u95 95) u125 125),Z2762,Z4058⟩,⟨Z735,Z1765,(R (R Z3202 u61 61) u190 190),Z4153⟩,⟨(R Z1021 u92 92),(R Z2060 u120 120),Z3866,(R Z1021 u92 92)⟩⟩,⟨⟨Z146,(R u18 Z1293 18),(R u34 (R u18 Z2557 18) 34),Z3993⟩,⟨Z486,Z1528,Z2912,Z4077⟩,⟨(R u112 Z818 112),(R u98 Z1828 98),Z3321,(R u112 Z818 112)⟩,⟨(R u18 Z1077 18),(R u98 Z2151 98),(R Z3914 u120 120),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u155 155),Z2623,Z4018⟩,⟨(R Z588 u140 140),(R u63 Z1572 63),Z2977,Z4100⟩,⟨(R u82 Z903 82),Z1905,Z3521,(R u82 Z903 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2223,Z3932,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z333,Z1411,(R Z2696 u120 120),Z4037⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z3073,(R (R Z4129 u109 109) u120 120)⟩,⟨Z951,(R (R Z1984 u55 55) u167 167),Z3701,Z951⟩,⟨Z1197,Z2269,(R Z3951 u109 109),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1264,(R (R u112 (R Z2484 u111 111) 112) u128 128),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u1 Z426 1),Z1503,(R (R Z2800 u120 120) u126 126),Z4063⟩,⟨Z780,(R u107 Z1789 107),(R u63 Z3242 63),(R Z4157 u126 126)⟩,⟨Z1038,(R Z2088 u43 43),Z3896,Z1038⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z4005⟩,⟨Z517,Z1538,(R (R Z2933 u61 61) u185 185),(R Z4083 u109 109)⟩,⟨(R u112 Z822 112),(R u98 Z1838 98),Z3328,(R u112 Z822 112)⟩,⟨(R u18 Z1089 18),(R u98 Z2160 98),Z3918,(R u18 Z1089 18)⟩⟩,⟨⟨Z261,(R (R Z1391 u92 92) u123 123),(R u119 Z2632 119),Z4022⟩,⟨(R Z615 u92 92),(R Z1629 u160 160),Z2995,Z4106⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3613,(R u82 Z910 82)⟩,⟨(R u119 Z1168 119),(R u107 Z2253 107),(R Z3936 u120 120),(R u119 Z1168 119)⟩⟩,⟨⟨(R Z347 u79 79),Z1447,Z2710,Z4044⟩,⟨(R Z692 u142 142),(R u98 (R u65 Z1695 65) 98),(R Z3096 u188 188),Z4141⟩,⟨Z963,Z2011,Z3765,Z963⟩,⟨Z1210,(R (R Z2302 u61 61) u173 173),(R Z3957 u120 120),Z1210⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1274,Z2488,Z3981⟩,⟨(R u65 Z443 65),Z1510,(R u127 (R u119 Z2849 119) 127),Z4067⟩,⟨Z788,Z1799,(R u63 Z3265 63),(R Z4161 u126 126)⟩,⟨Z1051,(R u107 Z2106 107),Z3901,Z1051⟩⟩,⟨⟨(R u1 Z212 1),Z1341,Z2596,(R Z4009 u120 120)⟩,⟨Z546,(R u63 Z1557 63),Z2948,Z4092⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z3489,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),(R u107 Z2198 107),Z3922,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1400,Z2652,Z4029⟩,⟨Z619,(R (R Z1653 u92 92) u95 95),(R u63 Z3019 63),(R Z4110 u120 120)⟩,⟨Z917,(R u98 Z1944 98),Z3639,Z917⟩,⟨Z1184,(R u107 Z2257 107),(R Z3940 u79 79),Z1184⟩⟩,⟨⟨Z366,(R (R Z1473 u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4048⟩,⟨Z701,(R u98 Z1731 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4145 u120 120)⟩,⟨(R u18 Z981 18),Z2021,Z3800,(R u18 Z981 18)⟩,⟨Z1222,Z2339,(R Z3962 u79 79),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R u63 Z2396 63),(R Z3967 u79 79)⟩,⟨Z402,(R (R Z1495 u95 95) u125 125),Z2753,Z4053⟩,⟨Z721,(R u98 (R Z1745 u66 66) 98),(R (R Z3199 u61 61) u190 190),Z4150⟩,⟨(R u82 Z1008 82),(R u112 Z2046 112),Z3854,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1286,Z2538,Z3987⟩,⟨Z460,Z1519,(R (R Z2881 u55 55) u184 184),Z4074⟩,⟨Z815,(R u34 Z1812 34),(R u63 Z3273 63),(R Z4166 u126 126)⟩,⟨Z1069,(R u34 Z2125 34),(R Z3908 u109 109),Z1069⟩⟩,⟨⟨(R u65 Z231 65),(R Z1363 u155 155),(R (R Z2616 u55 55) u179 179),Z4014⟩,⟨(R Z559 u79 79),(R u63 Z1568 63),(R (R Z2964 u123 123) u125 125),Z4097⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z3498,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3927,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z320,Z1406,Z2681,Z4034⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R u63 Z3036 63),(R Z4126 u109 109)⟩,⟨Z935,(R (R Z1979 u55 55) u167 167),Z3689,Z935⟩,⟨Z1190,(R u112 Z2266 112),Z3946,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1259,(R u112 Z2474 112),(R Z3974 u79 79)⟩,⟨(R u1 Z415 1),Z1500,Z2767,Z4059⟩,⟨Z777,(R u107 Z1777 107),(R u63 Z3233 63),(R Z4154 u120 120)⟩,⟨Z1023,Z2064,Z3868,Z1023⟩⟩,⟨⟨Z158,(R u18 Z1299 18),(R u34 (R u18 Z2560 18) 34),Z3994⟩,⟨(R Z509 u66 66),Z1529,Z2916,(R Z4078 u126 126)⟩,⟨(R u112 Z819 112),(R u98 Z1829 98),Z3324,(R u112 Z819 112)⟩,⟨(R u18 Z1081 18),(R u98 Z2152 98),Z3915,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1381,(R u119 Z2626 119),Z4019⟩,⟨(R Z590 u140 140),(R u63 Z1573 63),Z2978,(R Z4101 u126 126)⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z3553,(R u82 Z906 82)⟩,⟨Z1156,(R (R Z2244 u43 43) u48 48),Z3933,Z1156⟩⟩,⟨⟨Z336,Z1412,Z2700,Z4038⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),Z3075,(R Z4130 u109 109)⟩,⟨Z952,(R u119 Z1987 119),Z3706,Z952⟩,⟨Z1200,(R (R Z2297 u61 61) u173 173),Z3954,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1265,(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z3978 u79 79)⟩,⟨(R Z429 u137 137),Z1504,(R u127 (R u119 Z2843 119) 127),(R Z4064 u126 126)⟩,⟨Z782,(R u107 Z1790 107),(R u63 Z3243 63),(R Z4158 u120 120)⟩,⟨Z1039,(R u107 Z2093 107),(R Z3897 u79 79),Z1039⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1322 82),(R u98 (R u82 Z2586 82) 98),Z4006⟩,⟨Z518,Z1540,(R (R Z2934 u61 61) u185 185),(R Z4084 u109 109)⟩,⟨(R u112 Z823 112),(R u98 Z1839 98),Z3378,(R u112 Z823 112)⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),(R Z3919 u79 79),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u119 Z2633 119),(R Z4024 u109 109)⟩,⟨(R Z616 u92 92),(R Z1630 u160 160),Z3007,Z4107⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3632,(R u82 Z912 82)⟩,⟨(R u119 Z1174 119),(R u112 (R u107 Z2254 107) 112),Z3937,(R u119 Z1174 119)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1469 u61 61) u157 157),Z2719,Z4045⟩,⟨(R Z693 u142 142),(R u34 Z1720 34),Z3111,Z4142⟩,⟨Z966,Z2014,Z3769,Z966⟩,⟨Z1213,Z2329,Z3958,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1277,Z2499,Z3982⟩,⟨(R u65 Z446 65),Z1513,(R u127 (R u119 Z2850 119) 127),(R Z4069 u109 109)⟩,⟨Z789,(R u34 Z1800 34),(R u63 Z3266 63),(R Z4162 u120 120)⟩,⟨Z1058,(R Z2115 u109 109),Z3902,Z1058⟩⟩,⟨⟨(R u1 Z213 1),Z1343,Z2602,(R Z4010 u120 120)⟩,⟨(R u107 Z547 107),(R u63 Z1560 63),Z2958,Z4093⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z3491,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1119 82),(R u107 Z2200 107),Z3923,(R u82 Z1119 82)⟩⟩,⟨⟨Z308,Z1401,Z2664,(R Z4030 u120 120)⟩,⟨Z621,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 Z3023 63),Z4111⟩,⟨Z922,(R u98 Z1948 98),Z3641,Z922⟩,⟨Z1185,(R u107 Z2258 107),Z3942,Z1185⟩⟩,⟨⟨(R Z374 u136 136),Z1478,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4049 u126 126)⟩,⟨Z707,(R u98 Z1732 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4146 u120 120)⟩,⟨(R u18 Z985 18),Z2030,Z3813,(R u18 Z985 18)⟩,⟨Z1225,Z2348,(R Z3963 u79 79),Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
