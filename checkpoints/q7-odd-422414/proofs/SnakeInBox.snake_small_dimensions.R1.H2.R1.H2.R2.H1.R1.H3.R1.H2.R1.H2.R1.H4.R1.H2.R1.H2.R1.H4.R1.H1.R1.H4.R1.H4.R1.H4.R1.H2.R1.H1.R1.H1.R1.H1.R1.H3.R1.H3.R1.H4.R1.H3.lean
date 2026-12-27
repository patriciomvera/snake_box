import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s1305694 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 129206509478091) (lf 3457393) (lf 9518817198302440800262)) (node (lf 47830433718279) (lf 12765570287405265141786) (lf 119857237147676) (lf 47830433718279)) (node (lf 3825606697) (lf 1630362445917274154) (lf 16107044931) (lf 3825606697)) (node (lf 1368215) (lf 3162371) (lf 1368215) (lf 1368215))) (node (node (lf 13745036271623) (lf 12322848423038629232654) (lf 3441021) (lf 13745036271623)) (node (lf 50031738724379) (lf 123709890978005) (lf 15033172003) (lf 50031738724379)) (node (lf 1417261) (lf 139104127639757) (lf 14630469718) (lf 1417261)) (node (lf 102816283967642) (lf 3309875) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 15944059559947) (lf 63228026216531) (lf 9664380944) (lf 15944059559947)) (node (lf 10403111055) (lf 6376087639) (lf 119858445107246) (lf 10403111055)) (node (lf 97318524477583) (lf 1666395641519816786) (lf 138553095848026) (lf 97318524477583)) (node (lf 581699) (lf 3277139) (lf 581699) (lf 581699))) (node (node (lf 96766755192972) (lf 12617996333166656897046) (lf 10201251864) (lf 96766755192972)) (node (lf 1859747) (lf 2007269) (lf 12483084346) (lf 1859747)) (node (lf 16174686353) (lf 14020102025498824900700) (lf 15704342630) (lf 16174686353)) (node (lf 1026937276964864194) (lf 3490145) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 1204363) (lf 129207314768011) (lf 3424627) (lf 1204363)) (node (lf 1237139) (lf 990912328639266970) (lf 128653330300956) (lf 1237139)) (node (lf 11879653513) (lf 129758144315562) (lf 1597560) (lf 11879653513)) (node (lf 66524279021593) (lf 3482023) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 900812294652502150) (lf 113813011087502) (lf 3408255) (lf 900812294652502150)) (node (lf 12550627475) (lf 139103053766869) (lf 1335398) (lf 12550627475)) (node (lf 15906218155) (lf 9298226494919463764140) (lf 15704342614) (lf 15906218155)) (node (lf 2072763) (lf 3473723) (lf 2072763) (lf 2072763))) (node (node (lf 43433863553039) (lf 14564368595) (lf 9664512016) (lf 43433863553039)) (node (lf 1228942) (lf 106390194929471084095537184) (lf 11677777966) (lf 1228942)) (node (lf 96218677297294) (lf 68727597867123) (lf 128657893703776) (lf 96218677297294)) (node (lf 1663171) (lf 3473751) (lf 1663171) (lf 1663171))) (node (node (lf 10134659219) (lf 66526426882133) (lf 10201382936) (lf 10134659219)) (node (lf 1417385) (lf 1612345848116297766) (lf 12483231802) (lf 1417385)) (node (lf 63225878437907) (lf 16980484317) (lf 16912449638) (lf 63225878437907)) (node (lf 109964519030918) (lf 3424615) (lf 109964519030918) (lf 109964519030918)))) (node (node (node (lf 873787397950750854) (lf 7315497035) (lf 3424633) (lf 873787397950750854)) (node (lf 84628054252200188107210760) (lf 1810525) (lf 138548935098396) (lf 84628054252200188107210760)) (node (lf 58827831894059) (lf 62129722712109) (lf 123159127523406) (lf 58827831894059)) (node (lf 12416622745) (lf 3522841) (lf 12416622745) (lf 12416622745))) (node (node (lf 9597722763) (lf 6510206993) (lf 3539327) (lf 9597722763)) (node (lf 14698373275) (lf 139103322218701) (lf 1335410) (lf 14698373275)) (node (lf 1941677) (lf 13577380161132188991536) (lf 16912449622) (lf 1941677)) (node (lf 2072749) (lf 3178821) (lf 2072749) (lf 2072749))) (node (node (lf 13892722831) (lf 14832836821) (lf 9664659472) (lf 13892722831)) (node (lf 53328528777233) (lf 1843416) (lf 11677925422) (lf 53328528777233)) (node (lf 132503030849709) (lf 68727597867061) (lf 138553498501216) (lf 132503030849709)) (node (lf 1646787) (lf 3391835) (lf 1646787) (lf 1646787))) (node (node (lf 12013756563) (lf 66526963769369) (lf 10201530392) (lf 12013756563)) (node (lf 1026919682631073954) (lf 66527500755017) (lf 1597526) (lf 1026919682631073954)) (node (lf 1482805) (lf 778303) (lf 138554169589866) (lf 1482805)) (node (lf 15638143177) (lf 3391851) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 11208351879) (lf 15906611405) (lf 3219847) (lf 11208351879)) (node (lf 972878684850651272) (lf 68725718605853) (lf 1597603) (lf 972878684850651272)) (node (lf 129205167022219) (lf 68727060930605) (lf 131955220676686) (lf 129205167022219)) (node (lf 1414164371814629402) (lf 3359023) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 13624270987) (lf 7584096273) (lf 95667175669776) (lf 13624270987)) (node (lf 10537361557) (lf 9298167940976408625308) (lf 11677491246) (lf 10537361557)) (node (lf 11142112670088899674126) (lf 16175136944) (lf 128657491050586) (lf 11142112670088899674126)) (node (lf 1135009372759752860) (lf 3293509) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 13892706439) (lf 52232775721043) (lf 95667712540696) (lf 13892706439)) (node (lf 417827) (lf 893029) (lf 12482953274) (lf 417827)) (node (lf 11879686289) (lf 13872528070710125068344) (lf 16108003440) (lf 11879686289)) (node (lf 1745097) (lf 3375457) (lf 1745097) (lf 1745097))) (node (node (lf 954862087250813074) (lf 1794139) (lf 102265050841116) (lf 954862087250813074)) (node (lf 11745435815) (lf 108807456308923179341512744) (lf 1876163) (lf 11745435815)) (node (lf 1482901) (lf 8658067553) (lf 983154) (lf 1482901)) (node (lf 58829979639883) (lf 3285391) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 1138823) (lf 129207314800843) (lf 3482023) (lf 1138823)) (node (lf 10268893331) (lf 121510733373595) (lf 123155772080156) (lf 10268893331)) (node (lf 7046897705) (lf 1630361895557480490) (lf 16107724912) (lf 7046897705)) (node (lf 101167016493206) (lf 3293443) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 40133852274697) (lf 13893189830) (lf 3539325) (lf 40133852274697)) (node (lf 10537361555) (lf 123709890977997) (lf 15033720928) (lf 10537361555)) (node (lf 7315234859) (lf 139104396091597) (lf 15033172054) (lf 7315234859)) (node (lf 1532085) (lf 3359035) (lf 1532085) (lf 1532085))) (node (node (lf 24740957921293) (lf 102158438020455122562727954) (lf 119856431841296) (lf 24740957921293)) (node (lf 10335993998) (lf 6376087631) (lf 123156980039726) (lf 10335993998)) (node (lf 96768768688294) (lf 1666395641519816754) (lf 15033213024) (lf 96768768688294)) (node (lf 614467) (lf 3359063) (lf 614467) (lf 614467))) (node (node (lf 96766755176584) (lf 12617996333166656798742) (lf 119856968712216) (lf 96766755176584)) (node (lf 10773348927599370633250) (lf 57731273482311) (lf 128655343566906) (lf 10773348927599370633250)) (node (lf 8855234388183685070992) (lf 1711438235534524524) (lf 16107044966) (lf 8855234388183685070992)) (node (lf 1630279) (lf 3514795) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335435) (lf 8043708269824413548682) (lf 3252619) (lf 1335435)) (node (lf 1237127) (lf 120960977617050) (lf 131951865233436) (lf 1237127)) (node (lf 15637815465) (lf 129207784521898) (lf 16913031292) (lf 15637815465)) (node (lf 1515701) (lf 3514795) (lf 1515701) (lf 1515701))) (node (node (lf 1138699) (lf 6510207053) (lf 3441023) (lf 1138699)) (node (lf 14698111123) (lf 139103053766861) (lf 15704809578) (lf 14698111123)) (node (lf 1450157) (lf 9298240007367613317292) (lf 16107044950) (lf 1450157)) (node (lf 1482909) (lf 3506491) (lf 1482909) (lf 1482909))) (node (node (lf 9731956875) (lf 14832804051) (lf 128652524994576) (lf 9731956875)) (node (lf 10335993998) (lf 15101296856) (lf 128654538260526) (lf 10335993998)) (node (lf 1450033) (lf 66528306159701) (lf 131956428636256) (lf 1450033)) (node (lf 1728707) (lf 3490135) (lf 1728707) (lf 1728707))) (node (node (lf 10403094675) (lf 66526963769431) (lf 128653061865496) (lf 10403094675)) (node (lf 1482921) (lf 1612345848116068390) (lf 138550948364346) (lf 1482921)) (node (lf 11289668610479358230546) (lf 139104597410012) (lf 131957099724906) (lf 11289668610479358230546)) (node (lf 1646665) (lf 3457383) (lf 1646665) (lf 1646665)))) (node (node (node (lf 9597689991) (lf 761933) (lf 3449251) (lf 9597689991)) (node (lf 828746454143238280) (lf 68725987057755) (lf 11677319203) (lf 828746454143238280)) (node (lf 129205167038635) (lf 68726792478797) (lf 15369617486) (lf 129205167038635)) (node (lf 12416524441) (lf 3522845) (lf 12416524441) (lf 12416524441))) (node (node (lf 10403029131) (lf 7583948817) (lf 83572547584016) (lf 10403029131)) (node (lf 120409073868939) (lf 123709890863261) (lf 1335416) (lf 120409073868939)) (node (lf 1433647) (lf 16175169768) (lf 123159932829786) (lf 1433647)) (node (lf 2072733) (lf 3195205) (lf 2072733) (lf 2072733))) (node (node (lf 11745222795) (lf 16443449557) (lf 138548129792016) (lf 11745222795)) (node (lf 53328528744465) (lf 63229100089443) (lf 138550143057966) (lf 53328528744465)) (node (lf 11879702697) (lf 134705476960436) (lf 1876070) (lf 11879702697)) (node (lf 1679555) (lf 3440987) (lf 1679555) (lf 1679555))) (node (node (lf 14161240211) (lf 123709622493337) (lf 138548666662936) (lf 14161240211)) (node (lf 1368103) (lf 66527500754985) (lf 14631329882) (lf 1368103)) (node (lf 7852171315) (lf 210015311609918) (lf 16107061360) (lf 7852171315)) (node (lf 14564270217) (lf 3441003) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 11208417415) (lf 1695823) (lf 3375485) (lf 11208417415)) (node (lf 1269787) (lf 68725987057741) (lf 13825761358) (lf 1269787)) (node (lf 6862972516324592599178) (lf 110016824881924623227781164) (lf 13825359950) (lf 6862972516324592599178)) (node (lf 1414164371814563866) (lf 3408175) (lf 1414164371814563866) (lf 1414164371814563866))) (node (node (lf 11476885643) (lf 1728595) (lf 102264245534736) (lf 11476885643)) (node (lf 14832345243) (lf 6510338139) (lf 13087653934) (lf 14832345243)) (node (lf 11142112670088899641358) (lf 132506990739632) (lf 131956025983066) (lf 11142112670088899641358)) (node (lf 4228341807) (lf 3162443) (lf 4228341807) (lf 4228341807))) (node (node (lf 13892968591) (lf 52232775721031) (lf 102264782405656) (lf 13892968591)) (node (lf 1368227) (lf 1876195) (lf 119859250413626) (lf 1368227)) (node (lf 16174686381) (lf 13872528070709319761976) (lf 1876082) (lf 16174686381)) (node (lf 1876169) (lf 3408225) (lf 1876169) (lf 1876169))) (node (node (lf 954862087519248530) (lf 12765570287955625001034) (lf 13087506460) (lf 954862087519248530)) (node (lf 11342766215) (lf 128108407095464) (lf 835651) (lf 11342766215)) (node (lf 2007221) (lf 8658034801) (lf 16912449650) (lf 2007221)) (node (lf 50033081278475) (lf 3375473) (lf 50033081278475) (lf 50033081278475))))) (node (node (node (node (lf 1204359) (lf 120410416439435) (lf 3359091) (lf 1204359)) (node (lf 10268893319) (lf 120410684874907) (lf 15369207836) (lf 10268893319)) (node (lf 11879653543) (lf 129758144512202) (lf 933955) (lf 11879653543)) (node (lf 1515577) (lf 3416479) (lf 1515577) (lf 1515577))) (node (node (lf 92919001325703) (lf 13893189774) (lf 3359103) (lf 92919001325703)) (node (lf 10537361547) (lf 139103322218715) (lf 1876131) (lf 10537361547)) (node (lf 11879686315) (lf 139104396091565) (lf 1876054) (lf 11879686315)) (node (lf 1532077) (lf 3391803) (lf 1532077) (lf 1532077))) (node (node (lf 1171471) (lf 116562394103954) (lf 123154966773776) (lf 1171471)) (node (lf 1261718) (lf 6376054863) (lf 11677769774) (lf 1261718)) (node (lf 96768768688270) (lf 1666395090623021106) (lf 15369764960) (lf 96768768688270)) (node (lf 680003) (lf 3408215) (lf 680003) (lf 680003))) (node (node (lf 1812127763) (lf 12617996332616565440534) (lf 123155503644696) (lf 1812127763)) (node (lf 1384611) (lf 57731273482279) (lf 131953878499386) (lf 1384611)) (node (lf 1466419) (lf 1711438235534524508) (lf 933990) (lf 1466419)) (node (lf 56630687948871) (lf 3359079) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1335443) (lf 8634004080183119200394) (lf 3375481) (lf 1335443)) (node (lf 31337759301653) (lf 120960977551514) (lf 10469916700) (lf 31337759301653)) (node (lf 15637881001) (lf 1941613) (lf 13825130574) (lf 15637881001)) (node (lf 1515689) (lf 3547567) (lf 1515689) (lf 1515689))) (node (node (lf 5033385995) (lf 6510207049) (lf 3473791) (lf 5033385995)) (node (lf 12550627467) (lf 139103053766813) (lf 16107044899) (lf 12550627467)) (node (lf 15906250925) (lf 1974385) (lf 933974) (lf 15906250925)) (node (lf 2072757) (lf 3522875) (lf 2072757) (lf 2072757))) (node (node (lf 9731956871) (lf 16443416787) (lf 131951059927056) (lf 9731956871)) (node (lf 18143888220177) (lf 15101296856) (lf 131953073193006) (lf 18143888220177)) (node (lf 62125695688721) (lf 66528306159669) (lf 15033319520) (lf 62125695688721)) (node (lf 1859779) (lf 3539287) (lf 1859779) (lf 1859779))) (node (node (lf 10403111059) (lf 53332287348761) (lf 131951596797976) (lf 10403111059)) (node (lf 1876137) (lf 1908841) (lf 13826023502) (lf 1876137)) (node (lf 12550824083) (lf 1056863) (lf 15704408170) (lf 12550824083)) (node (lf 14564270279) (lf 3211625) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 11208302727) (lf 14832738507) (lf 3506553) (lf 11208302727)) (node (lf 972878684850667668) (lf 53332555816989) (lf 11678277678) (lf 972878684850667668)) (node (lf 129205167055019) (lf 68726792478765) (lf 13825261646) (lf 129205167055019)) (node (lf 1531963) (lf 3178789) (lf 1531963) (lf 1531963))) (node (node (lf 10403045515) (lf 7584096333) (lf 85771570872336) (lf 10403045515)) (node (lf 8043618171440365453450) (lf 139103322218653) (lf 16912769148) (lf 8043618171440365453450)) (node (lf 34637770743847) (lf 132506990739632) (lf 15369715802) (lf 34637770743847)) (node (lf 16980025501) (lf 3227973) (lf 16980025501) (lf 16980025501))) (node (node (lf 13892706443) (lf 14564368533) (lf 85772107743256) (lf 13892706443)) (node (lf 319523) (lf 125359560868002) (lf 13087752250) (lf 319523)) (node (lf 11879702673) (lf 66528306077753) (lf 15705350250) (lf 11879702673)) (node (lf 1745091) (lf 3490139) (lf 1745091) (lf 1745091))) (node (node (lf 15944596496403) (lf 123709622395033) (lf 10940022812) (lf 15944596496403)) (node (lf 56628003282983) (lf 66528037642313) (lf 15033172035) (lf 56628003282983)) (node (lf 1482931) (lf 8658067577) (lf 16107110512) (lf 1482931)) (node (lf 1663051) (lf 3457387) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13355901063) (lf 5302214671) (lf 3391869) (lf 13355901063)) (node (lf 50029725442067) (lf 68725987057693) (lf 1335382) (lf 50029725442067)) (node (lf 8633859947400709554314) (lf 139104396091627) (lf 13825409102) (lf 8633859947400709554314)) (node (lf 11584834533905444192282) (lf 3457327) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 13624369291) (lf 63227757764691) (lf 13087408144) (lf 13624369291)) (node (lf 14832345237) (lf 6510338135) (lf 113261375242286) (lf 14832345237)) (node (lf 11142112669538808283150) (lf 64329148555347) (lf 14630666330) (lf 11142112669538808283150)) (node (lf 1515697) (lf 3490127) (lf 1515697) (lf 1515697))) (node (node (lf 7600842263877932630150) (lf 52232641470535) (lf 13087473688) (lf 7600842263877932630150)) (node (lf 1400995) (lf 1908965) (lf 123157785346106) (lf 1400995)) (node (lf 11879653521) (lf 2072701) (lf 1876088) (lf 11879653521)) (node (lf 1745101) (lf 3440993) (lf 1745101) (lf 1745101))) (node (node (lf 1237015) (lf 12765570287955625000986) (lf 113260167282716) (lf 1237015)) (node (lf 11745419399) (lf 1630362445917470794) (lf 1597542) (lf 11745419399)) (node (lf 12416508055) (lf 8658034785) (lf 16912449656) (lf 12416508055)) (node (lf 99739700883462732043010058) (lf 3408241) (lf 99739700883462732043010058) (lf 99739700883462732043010058))))) (node (node (node (node (lf 1335431) (lf 129206509461643) (lf 3391859) (lf 1335431)) (node (lf 1253527) (lf 120960977617098) (lf 10469818396) (lf 1253527)) (node (lf 15637749927) (lf 129758144512170) (lf 1597554) (lf 15637749927)) (node (lf 66524279119897) (lf 3449251) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 900812294115631238) (lf 13893157006) (lf 3383707) (lf 900812294115631238)) (node (lf 14698127515) (lf 123709890977949) (lf 835619) (lf 14698127515)) (node (lf 1417387) (lf 8855504637150434525356) (lf 835670) (lf 1417387)) (node (lf 1532061) (lf 3440955) (lf 1532061) (lf 1532061))) (node (node (lf 25839664226315) (lf 6241820755) (lf 15369109520) (lf 25839664226315)) (node (lf 1261710) (lf 1843297) (lf 15369355310) (lf 1261710)) (node (lf 96768768655502) (lf 2007157) (lf 15033221216) (lf 96768768655502)) (node (lf 1630403) (lf 3424599) (lf 1630403) (lf 1630403))) (node (node (lf 5570224147) (lf 1777753) (lf 15369175064) (lf 5570224147)) (node (lf 1482915) (lf 1612345848116297798) (lf 12483182650) (lf 1482915)) (node (lf 63225878454323) (lf 1711438235534458972) (lf 983142) (lf 63225878454323)) (node (lf 47834057990151) (lf 3408231) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 1597587) (lf 8634058123378647646346) (lf 3408249) (lf 1597587)) (node (lf 84628054252200188107210772) (lf 120410617757850) (lf 10469965852) (lf 84628054252200188107210772)) (node (lf 1400875) (lf 68727060930667) (lf 119860592590926) (lf 1400875)) (node (lf 1515673) (lf 3383707) (lf 1515673) (lf 1515673))) (node (node (lf 5033517067) (lf 7584096335) (lf 3506559) (lf 5033517067)) (node (lf 14698111115) (lf 139103322218709) (lf 16107462768) (lf 14698111115)) (node (lf 1417357) (lf 7584194665) (lf 983126) (lf 1417357)) (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373))) (node (node (lf 11745239183) (lf 14295916693) (lf 9664610320) (lf 11745239183)) (node (lf 53328528777241) (lf 1843420) (lf 11677876270) (lf 53328528777241)) (node (lf 11879702701) (lf 68727597867093) (lf 15033368672) (lf 11879702701)) (node (lf 11953940565911115726914) (lf 3359067) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161207443) (lf 66526426882073) (lf 10201481240) (lf 14161207443)) (node (lf 1482925) (lf 66528037642343) (lf 704579) (lf 1482925)) (node (lf 837768498751226002) (lf 1056831) (lf 15704457322) (lf 837768498751226002)) (node (lf 15638012103) (lf 3359083) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 3187075) (lf 10134610055)) (node (lf 972878684850667656) (lf 51133398229021) (lf 12483584058) (lf 972878684850667656)) (node (lf 129204361715851) (lf 68727060930637) (lf 128656685744206) (lf 129204361715851)) (node (lf 1414164371814629418) (lf 3309861) (lf 1414164371814629418) (lf 1414164371814629418))) (node (node (lf 11476787339) (lf 7584096329) (lf 10939924496) (lf 11476787339)) (node (lf 10478164982626875768844) (lf 9298154428528259072156) (lf 102266258800686) (lf 10478164982626875768844)) (node (lf 11142112670088899674150) (lf 16175169712) (lf 14630568026) (lf 11142112670088899674150)) (node (lf 16979959965) (lf 3260741) (lf 16979959965) (lf 16979959965))) (node (node (lf 11745222791) (lf 14832803989) (lf 10939990040) (lf 11745222791)) (node (lf 352291) (lf 860261) (lf 113262180548666) (lf 352291)) (node (lf 16174686383) (lf 13872528070710125199448) (lf 16107044965) (lf 16174686383)) (node (lf 1679561) (lf 3318163) (lf 1679561) (lf 1679561))) (node (node (lf 46731190542357) (lf 119311240331416) (lf 95667980976156) (lf 46731190542357)) (node (lf 56628003266567) (lf 66528037642281) (lf 15033983072) (lf 56628003266567)) (node (lf 1515701) (lf 8658067569) (lf 138554572243056) (lf 1515701)) (node (lf 50033081294923) (lf 3244397) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 13356032135) (lf 5302181903) (lf 3416479) (lf 13356032135)) (node (lf 32437539397643) (lf 68725718556701) (lf 14631067738) (lf 32437539397643)) (node (lf 8633913990596238000266) (lf 132507057873101) (lf 138552290541646) (lf 8633913990596238000266)) (node (lf 12550758555) (lf 3522863) (lf 12550758555) (lf 12550758555))) (node (node (lf 13624500363) (lf 63228026200147) (lf 113259361976336) (lf 13624500363)) (node (lf 990878240020267148) (lf 6510338127) (lf 11677646894) (lf 990878240020267148)) (node (lf 97318524510351) (lf 64329148555315) (lf 14630715482) (lf 97318524510351)) (node (lf 1507504) (lf 3162451) (lf 1507504) (lf 1507504))) (node (node (lf 97316511015049) (lf 12617996333166656897094) (lf 113259898847256) (lf 97316511015049)) (node (lf 1466531) (lf 1941733) (lf 15369453626) (lf 1466531)) (node (lf 16174686377) (lf 68727329366109) (lf 16913309820) (lf 16174686377)) (node (lf 1876173) (lf 3473761) (lf 1876173) (lf 1876173))) (node (node (lf 47830433718291) (lf 12765570287955624935450) (lf 10469687324) (lf 47830433718291)) (node (lf 783718705347707014) (lf 1630362445917470762) (lf 15705071722) (lf 783718705347707014)) (node (lf 1515671) (lf 8657969249) (lf 1515671) (lf 1515671)) (node (lf 120410416455883) (lf 3441009) (lf 120410416455883) (lf 120410416455883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8921f2c42707c9 0xbbc2a7457f806e 0x104c20845818a8e 0x104420983fe8b07) (w 0x1034213839887ff 0x104c1ee43998272 0xd5a208c4110b0b 0x10941b9458785de)) (q (w 0x109c2124589871e 0x162e1b983d9084b 0x11222c6c3e50819 0xe5a2c7c5630472) (w 0x73c07183b907ae 0xfae1c483ea8b23 0xdcc212c4250819 0xa1a2cac5870b27))) (q (q (w 0x78c11145978406 0x166e01a82248b33 0x11422cec205051a 0x15d42a7859f8472) (w 0x14ec14a848a8b43 0x169621783728b47 0x169e064806d018d 0x16a615d82bd0a41)) (q (w 0x16a429182c10a65 0x16ae08881388b53 0xbbc1ad83ff0661 0xcca2d6c375061e) (w 0xa9416745af863a 0x16ce13a82d08b63 0x16d620e841f07b5 0x16de278849d0021)))) (q (q (q (w 0xef21f0c3e307c1 0x109c1e743bd87c6 0xeaa2dcc3d9079f 0x421c5c3d50716) (w 0x106a1d5c4f3093e 0x142c008449f879e 0x13dc00844f3896a 0x125c00845bb8946)) (q (w 0x4ac0dc449789aa 0x10ae21583728b7b 0x9cc0f082b1059d 0x7822dfc2d104ea) (w 0xa32157c2b1055e 0x143a2e0c2ab03fe 0x14822e1c4c100b6 0x16fa161c2c3058a))) (q (q (w 0x16fe160852509e2 0x17161d580550a1d 0x14421cec3890739 0x422e3c5bb00aa) (w 0x13c424e850d00aa 0x148a2e3c5c7057a 0x171c2e4c2bf058a 0x144402d84c28b8f)) (q (w 0x143402d84be8b97 0x14d22e6c5cb057a 0x422e7c5250582 0x2bc00844a5894a) (w 0xa1a2e9c0ab0ba3 0xdaa2eac1c90396 0xf1a2ebc2df05c2 0x109c1e145d98826))))) (q (q (q (q (w 0x24a2edc40d0787 0xe7a2eec18f010e 0xaac0f0439f871a 0x177e20f841c8557) (w 0x3c22f0c05b0195 0x127425f81a302a6 0x178e09584d90a4a 0x134c2f2c14f01e1)) (q (w 0x134a2f3c55f096a 0x3c22f3c5e702a6 0x3c22f4c525093a 0x52225ac55f096a) (w 0x1bc14545eb8302 0x17be02980c68bdb 0x17c605480830189 0x13622f2c1530bc9))) (q (q (w 0xeaa2f9c4dd057a 0x17d605880ad0152 0x17de05680a90021 0xf141e8c41f07a1) (w 0xb3a2fdc27d0bf3 0xdd42a745fd855e 0xdfc2a745ff86f2 0xfac1e4437f86f6)) (q (w 0x1ea1e4c26305d6 0x2f60bc8257017a 0x78212bc1c703d1 0xb3c11181c9042a) (w 0xb3403480bc87d7 0x1ea034c099012e 0x9540bc806b0172 0x21c2ee8069018a)))) (q (q (q (w 0x12ec0084069831e 0x126c0084099892a 0x36c07f40bd89da 0x10be1f1842e81ff) (w 0xdfc2a5837d0ae9 0x126e0f8833886ff 0x1342200c3890801 0x14ca300c4bf04d6)) (q (w 0x180e24185510532 0x1034302c42707dd 0x21404185d08c0f 0x322041c0c9018e) (w 0x4440cd45d182fe 0xdc404d80b109ba 0xe1420e83648c13 0xd241ac840f0c17))) (q (q (w 0x2ac0bf80c48c1b 0x174402c85c70c1f 0xb1415e85a90a22 0x184620984088ba3) (w 0x7e00f82270a21 0xc3418783350a95 0x18562e885228c27 0xcda202c4270809)) (q (w 0x31a213c54b061a 0x7241114617806e 0x29c15c4619838e 0x74c0ea85d5051e) (w 0x6e215cc1c90396 0x8e4295461b82ee 0x16a430785b68c3b 0x14342e8805500b2)))))) (q (q (q (q (q (w 0x183e30a82bf0ba2 0xca230fc2bf0a19 0x74113462185be 0x31c03680af0022) (w 0x1744307861f0192 0x103a307c6150572 0x127430746158bbe 0x4722e8c5a90ba2)) (q (w 0x17dc0d0811d824e 0xe02307c05500b2 0x41ca8381882e 0xd2c1ac439581c6) (w 0x188e20f84068c3f 0x312312c14b066d 0x18a605586278112 0x143402a80590b6e))) (q (q (w 0x18ae15f82bd0b52 0x15402c86290b75 0x18ac2e485a90a22 0x5b60b6860e8c57) (w 0xf9a307c30d0665 0x1ea316c407083e 0x25c0d1825584aa 0x7cc013462f8126)) (q (w 0x3cc0b2818283e7 0x18ce10282248c63 0x18d604580890021 0xc0231bc0a7018d) (w 0xa3c1c781f507de 0xc061b3806f0836 0xff21f7c62b018d 0x49c08f46398bbe)))) (q (q (q (w 0x55c19c463b828a 0x44429582ed097e 0x103c0cd858706ae 0x10741c783850746) (w 0xd2413883650836 0x17cc296852f0a4e 0xa741f7809b0162 0x14c4041846108fe)) (q (w 0xdb42918529093a 0x16a431b82b906e2 0x184c18040838c56 0x3c400d81070b76) (w 0x47c05881a30196 0x51408781270c66 0x128c2d4836d028e 0x172428885490a8a))) (q (q (w 0xff42c08330820f 0xc3c1b3841d070a 0x41c0a581570a96 0x47a083c54906da) (w 0x43e25186330346 0x7e15e85c9003d 0x51605585ed0195 0x5242f2814f021d)) (q (w 0x1514065801b028e 0x51425186330b76 0x43c00f81488037 0x16ec2a285e5029e) (w 0x18cc0838291028a 0x128c2d485c90a22 0x6c058863b057a 0x18cc2a881070522))))) (q (q (q (q (w 0x20c15e85110946 0x6e31585a90b92 0x102409b86310685 0x4441c283870736) (w 0x182426e83a5074e 0x32c1a482d30162 0x22c2a7854d0a8e 0x16ea00fc5a906e2)) (q (w 0x7c06581078156 0x128c319814b0c6a 0x16a42e482bd0a22 0x152400d84c3037e) (w 0x174404182bd0aa2 0x6e2d482b90c56 0xe6a00fc125023d 0x43e1d28083883e))) (q (q (w 0x7e0a4801f028d 0x7c06d80dd0291 0x3a407581b8803f 0x13a408884d08603) (w 0xe361c683ac874f 0xd8a1d6c34906c9 0x1f406243ef861a 0x11fe037824487fb)) (q (w 0xa3c146824b018a 0x1be03780c48b03 0x136410180b10b01 0x6c2d484f10a1a) (w 0x8922c0c2bd057e 0xec08d85d180b6 0xc140948581032a 0x80c29280dd05aa)))) (q (q (q (w 0xaf415f82b90a1a 0x46a2f2c01b0b52 0x91400480890bc2 0x1794147828d0496) (w 0x65416a83050252 0x149428685810406 0xafc00d85a90572 0x892004c0dd057a)) (q (w 0xb54185458180b2 0x149424e850d0406 0x2415e82bf0036 0xb6c16a40098572) (w 0x16406442bf81c2 0x17b614e83608bcb 0xc2a004c0090b51 0x1602304c03b007a))) (q (q (w 0x6c2e485110406 0x2bc2dd85a90012 0x184e2d480090156 0x171c037c06f051d) (w 0x172428880590406 0x184c2d480090036 0x13dc23f80ca8c57 0xa34125862b0012)) (q (w 0x32e2d48613051e 0x32c10185c90a21 0x2600d80090b52 0x6e28882bd0a19) (w 0x32e2e485a90406 0xd6a23fc2390a31 0xd1c1b5461385de 0x153c15e852e8c57))))))) (q (q (q (q (q (q (w 0x187630e84408c63 0x46a30bc03b0c2d 0xec02c805b0bee 0x17de06e80c50192) (w 0x6a154c2a90555 0xaf42dd401b8b92 0x6a155c01d0b6e 0x2bc05582ab0452)) (q (w 0x16a406580c70192 0x171c055806e8b93 0x16a4065801b00b2 0xc34315406f8b92) (w 0x100c1fa40cb8682 0x5222e3c3a90807 0x7e00f85c98076 0xbfa315c41f07e1))) (q (q (w 0x6a2e3c19b0b8e 0xaac064463b844a 0x16a400d8205028a 0x51600d82270c76) (w 0x18ec0a28283018d 0xe340cb41458b52 0x2ac31a80c4832f 0x15424e80590022)) (q (w 0x16a427881450036 0x4e404183f08557 0xa3a041c3710606 0xefa24ec1c90396) (w 0xb9a1dfc3b1082e 0xe1419c83e705da 0x52c0a683f10a96 0xa3c0fa80830606)))) (q (q (q (w 0x1114022823b04ba 0xb4c2d480ab00a2 0x5b42f981110a9a 0x15402c80110266) (w 0x152427b84a30036 0x5142e6806f057a 0x109a041c2ab058a 0x4e417f814b029a)) (q (w 0xe141c3839b07e6 0xdc41a284070812 0xb4c0288445008a 0x5b42f981110a9a) (w 0x15402c80110266 0x152427b84a30036 0x5142e6806f057a 0x97604182ab058a))) (q (q (w 0x62c19b832501e1 0x5340c1854b031a 0x4f409c80f30296 0x1514022800906e2) (w 0x44431a8051088a 0x44099816d0be6 0x128c00d805500b2 0x1bc15e854909ee)) (q (w 0xaac16281450b9a 0xeea09cc25d02ca 0x73c0fe83b1082e 0x120c0f5819b013e) (w 0xd2c14682ad0552 0xbfc1a081f50422 0xe941f884070606 0x20c09c839b070a))))) (q (q (q (q (w 0x15342f982d30222 0x241b8863102da 0x15142a184f50582 0x1734099806f0a92) (w 0x128c00880ab058a 0x15415e84f700b2 0xaac2d481450036 0x2615582bd0a8e)) (q (w 0x26200dc3490a3d 0x184a037c05900b6 0xc3c1b3408386da 0x4e60f682d0813f) (w 0x78209ec41307d1 0x42c17d414584a2 0x7820b6c333066e 0xc3431241fd83da))) (q (q (w 0x4dc17282fe84bb 0xfec1cd83f50662 0xea41c783850712 0xc3c0cd83a3074a) (w 0xaa6088837106da 0x171a155c26f06b1 0x32c17e42bd86e2 0xb9602a82268197)) (q (w 0x8a21c2c283059d 0xb042db422980b6 0x115c00843878756 0x5dc0df438988ba) (w 0x41c083b0871f 0x8c0108381839e 0x23c048807700ea 0x3940084021819a)))) (q (q (q (w 0x1d602580c68047 0x77403bc27705a1 0xb04286408f83ae 0x16da048c2c30a1e) (w 0xdaa072c0bd058a 0xb14294425384a6 0xb1421f439b8a2e 0xb1425f43a38882)) (q (w 0xb1428c43a5897a 0xb0426d43a98a56 0xb0429b43b189b2 0xb0423143bb8a4e) (w 0xb0429d43e788c2 0x80c11143e98a56 0xa3c10a828a87e3 0xdcc212835887e7))) (q (q (w 0xb22203c34907eb 0xf4421444098b16 0xe02209c37304f6 0x8320fbc1f703f6) (w 0x7ee1458287007a 0xd5a194c2190651 0xbf220bc2ed068e 0x9cc0f04425861e)) (q (w 0x4b4194427384ea 0xa213ac3390666 0xa603180610026 0xb22031c03d0b35) (w 0xb22194c27d0b72 0x13321e3c3c70b0a 0x41407f4427845e 0xdcc21783ca88af)))))) (q (q (q (q (q (w 0x10a62148372885f 0x10a222ec29d0811 0xd8420ec41d083e 0xf2e1f183ca883f) (w 0xb42231c38d0861 0xe406344a384ce 0x145e0c281be89ef 0x125625d84950ba5)) (q (w 0x57c19c810d037d 0x161613382ca821b 0x7a6111858103d1 0xb9a2c5c2cf0985) (w 0xed40e7459b85de 0x10e40288224876b 0x80610081e88b53 0xdca1dcc3b9039d))) (q (q (w 0xefc0e7442d885a 0x16e61768332877f 0xa3a1eac3e307a9 0x118c1b940b38166) (w 0x13242ca84cc87c7 0x6661f1819888c7 0xf8e167825105a1 0xafa2e3c5db04bd)) (q (w 0x37c0b742bf839a 0xb86170835282df 0x47a08dc0dd0235 0x724105411f81ba) (w 0x72e0e582448417 0xc9a107c1c9041d 0x724106424585be 0xc9e16f832a841b)))) (q (q (q (w 0x1ba17dc2dd05f5 0x38416a406f80aa 0xcae1bd858685ab 0x5aa17cc2d705f1) (w 0xb6418d40d981b2 0x7160e2824282d7 0x18ca08ec0dd0239 0x70c0fb424380aa)) (q (w 0x7de15d83288387 0x216cc1d707d5 0xe5c07140018706 0xc6e1d981ce81c7) (w 0xdca0e7c3b7039d 0xebc1c843298862 0xdce1d7839286a7 0xed218dc4190635))) (q (q (w 0xfe40e743838816 0x61eb8000839f 0x421c8c3d70771 0x39c00840db81b6) (w 0x386070801081cf 0x4206ec0dd0021 0x12a400840df81be 0xe5e25880108727)) (q (w 0x421d7c4af0021 0x12cc00843b388ea 0xede2558010876b 0x3c2008c4370021) (w 0x2c0784007800e 0x3600680f08017 0x1292078c49901e1 0x73416a43b989f2))))) (q (q (q (q (w 0x3860e680e085ab 0xe4a078c4f901e1 0x141c1cb439389fa 0xebe28183ae872f) (w 0xed21d9c47b0765 0x13fc1db43b58a12 0x4621e8010876f 0xcaa16cc1df05b1)) (q (w 0xbec19c43d78b8e 0xfae310812d01d2 0x10a21fcc291059d 0x7e4209440b87a2) (w 0x10c630a832a8833 0xbc617882f30b21 0x7a2000c0010741 0xf8c0f043a183fe))) (q (q (w 0x10f625d84c7086f 0x83a23ac32302d9 0x83e11382230072 0xccc19c812d0c41) (w 0x31c01880be88f7 0x18e41b14031814a 0x340038098817f 0x105c19944998016)) (q (w 0x12961868360882f 0xd9424fc49f04f9 0x182c21444a98142 0x12be09483268957) (w 0x322258c3050616 0x181c212404d809a 0x10961a482d30656 0xa1403185810131)))) (q (q (q (w 0x118e1a48462850b 0x12a2259c08b0191 0xc5c2c844a98532 0x4ac0b143178632) (w 0x26c1fe4319837e 0x12c610184b087fb 0x58a0bdc17b05c1 0x63c0df812b0212)) (q (w 0x5ec1b542e180d2 0xbf4091816a82f7 0x131c24c41238606 0x12660d9847682d7) (w 0x13f626184f9852a 0xfd41ab810305f1 0x10ac2c182d3067a 0xe0c1f683f70246))) (q (q (w 0x7e420c823f0636 0xd5a081c4290c56 0x58419b41238b72 0x40c21c84cb063a) (w 0x1314116822b0462 0x8bc26684d30972 0x130c26784fd09a2 0x8fe26984c1097a)) (q (w 0x8c419b81610871 0x6fc0c9816a85f3 0x180411f431b835a 0x944129423f8986) (w 0x40a19ec17b04a7 0xd82081c22d0456 0xc7417c4383861e 0xbb430742f989a6)))))))) (q (q (q (q (q (q (q (w 0xbe41a4835706c2 0x10a42ef842b0b06 0x132c1d6810285f3 0x10a42ef860105f2) (w 0x133426884b9098a 0x33c24c4103845e 0xb1c10d823e85f3 0x40e081829304f2)) (q (w 0x6460c9819102d5 0x7ea081c103099d 0x86c25d831d0646 0x131411681ce847f) (w 0xd241b141cf8972 0xa6c0e783c1038a 0x1304186823f09a6 0x8ec21485df0522))) (q (q (w 0x97c1318067048e 0x9e60f2842b0bb2 0xa6e268841706d5 0xa6c26983490245) (w 0x84c0e783c1038a 0x98c123806704f2 0x10ac2ec858304be 0xa4408184d103ca)) (q (w 0x5aa091c601097e 0x19c0e241cf835a 0x1322033c25f04c6 0x58418d41238246) (w 0xbe422c80d10872 0x11405380c2838b 0x9340bd40c380fa 0xefc033421386d6)))) (q (q (q (w 0x6b40ae816a80cf 0x9360d881bf048f 0x109a13cc0d10872 0x5840df41238246) (w 0x97c0f284c885f3 0xc7419181fb0476 0x177c1d684d30536 0x10ac21485d90b06)) (q (w 0x1304268821b0976 0x8bc26684bf0206 0x6c40e241fb8246 0x134c10dc2ad08ee) (w 0x10a420485df075a 0x40c26084d103f6 0x7ee091822f099a 0x794255834f00cd))) (q (q (w 0x134425c84c50992 0x17640fd84bf0206 0x48c115822d0856 0x8840fa828680cf) (w 0x30e13c84770186 0xfd41a3823f06d5 0x98c11d80c3030a 0x102426481e504be)) (q (w 0x16941de842b0bb2 0x86c11784cd09a6 0x1334204806709a6 0x130426884bf045e) (w 0xb22033c1230206 0xeb2061c3650b6a 0x19a081c4290bbe 0xd241c140678c02))))) (q (q (q (q (w 0x7ee0f885ae8247 0x86e14680730395 0x11ea110c0670b15 0xd92115c2d103e2) (w 0x133c1a482210522 0x10a42ef84d309a2 0xb4413384628443 0x44c193422d89a6)) (q (w 0x70a089c30b060a 0x984132826903ce 0x26c04e80c500fa 0x17641e8827d04f6) (w 0x1314120842b0852 0x12fc0f584d10926 0xad415284770982 0x12ec1678291055e))) (q (q (w 0x19c2618221098e 0x8341464067899e 0xc2c10c84ae813b 0xd7c17e41c3860a) (w 0xa3411d81f50682 0xa7423b80a70516 0x7ae02280c683cf 0xa3411d81f50195)) (q (w 0x86c14340cb8516 0x10ac30883408437 0x7640ee843c8443 0x6d40db816a847f) (w 0x6de0fa8598836b 0x9ea132c051018d 0xf0c1e7825f036e 0x70c0ee821a836f)))) (q (q (q (w 0x92410d41c38962 0xff413e42498b2e 0xf2c1ea826104d3 0x10e4053826484f3) (w 0x99606780d308ee 0x7a611181ed03d1 0x9e612082790b49 0xa3a0ffc1ff0435)) (q (w 0x78c12f823b092a 0x46a11dc2230b02 0xafc18241298252 0x70e10181c28537) (w 0x5ee0f0832102f5 0x81c156c57f0615 0xa6e0fa829a8637 0xa34142c0730509))) (q (q (w 0xb22190c2030b2e 0x56412343238822 0x73e0d881ce848f 0x134a1afc4a509a5) (w 0x8e42d443838206 0x12f413c84c10406 0x9040db43bd80ce 0x133c1de84cc836f)) (q (w 0xef62618601097e 0xbb42d7835f0665 0x1624206841b06ae 0x90414d827a86bf) (w 0x80c11d429b879e 0xf641e1829b0982 0x8ee18e84cf097a 0x4ac0da81c508ed)))))) (q (q (q (q (q (w 0xb242d783370216 0xd24269831d0476 0x134403383bd06be 0x130c30084bf099e) (w 0x6d60c2824c8217 0x38c09081910499 0xd641c882f7069a 0x10e40da861f06b6)) (q (w 0x8e411a823709a6 0x1304132812308b2 0x9e4204840d0836 0x12e426284cd0b12) (w 0x132c03384bd0926 0x4861c184ce81c7 0x38c090810d039d 0x12fc26884cf0216))) (q (q (w 0x512071c4c30c02 0x81c112410b842a 0x51610b83328243 0x7820c8c1d70401) (w 0x6d618e81fb04a6 0xfaa01ec03d018d 0x18c06341c5842e 0x5160a2847a8403)) (q (w 0xcda0e2c1c502d9 0x164c1ad4207863a 0x38c1488320846b 0x79a11dc067097a) (w 0xb4c214862b0c46 0x29c14682030996 0x1304148829d08ee 0x12f426180e30526)))) (q (q (q (w 0x134c26784c900ce 0x130c27c80e283cf 0x8ec126c1e70982 0x94e055806e8477) (w 0xbb419783330999 0x89c18681e305ce 0x18ac09e825305fa 0x132c16984290856)) (q (w 0xa1c145859703ea 0x19c25e80e30522 0x94e26784c9049a 0x18ac31182850195) (w 0x8ec26582d30852 0x79c071829104a6 0x132403384bd049a 0x90413040cb899e))) (q (q (w 0x79e120825e81c7 0x189a11dc2cf0195 0x89c037824d8146 0xacc21e82d103da) (w 0x19c25e80cb0476 0x12fc21781e684a7 0x99c15b82d903c6 0x32c11f82d1059e)) (q (w 0x94c2608067097a 0x9861c5819a84a7 0x8b6065822d09a1 0x7c40f683f108f5) (w 0xa8c0ff4265887a 0x8fc116826503ff 0x94c03384bd0196 0x8b626780cb05a2))))) (q (q (q (q (w 0x32c25d84c70bfa 0x5ee157817a84a7 0x7d411d82910825 0x7b425f82230482) (w 0x19c25e823f02f6 0x32c11684bb098e 0x7b4107417b899e 0x5ec12981d70477)) (q (w 0x19e2608067097a 0x75c0f681fb041d 0x32c03382d082f7 0x19e065822d0b62) (w 0x32e19c815f039d 0x7ee261837d09a1 0x19c269837509a1 0x19c1bd84d0845b))) (q (q (w 0x7c42fe4253899a 0xb4406584c70976 0x94c116806703f6 0x32e1c6819a80cf) (w 0x30a0fdc29d0185 0x322061c29d01a2 0x6340b5422d810e 0x1832129c177035e)) (q (w 0x144064426586de 0xd6c17784c884f3 0xc5a142c3dd0b06 0xeb214dc351069e) (w 0xace1ed85df06de 0x144116c22d08b1 0xc5c25e84390312 0xd6c11782370472)))) (q (q (q (w 0x124c25c84c50662 0xbdc1ad810106de 0xd3c11b829b06de 0xd941b384d106a2) (w 0xf7420085df0b06 0x12e426283df07b6 0x406033836f0926 0x11dc02880cf0459)) (q (w 0x10e40ae816b0356 0xb241178239097a 0x6fc095836f0202 0x93c144410180ce) (w 0x264018803900f2 0x3143138087002e 0x11dc0d58637014e 0xa44149829d0982))) (q (q (w 0x42402f83188063 0x40203cc0970192 0x130c26680310c02 0x28413e409989a6) (w 0x19c1b78284814f 0x62609780608203 0x12f40c9805102d6 0x33c117843908b2)) (q (w 0x134408082c901a2 0x6f40bb825308ee 0xc40c2806706de 0x130c04c8601099a) (w 0xbdc18b403189a6 0x9042fd409985ea 0x80c124410183ce 0xa340398286845b))))))) (q (q (q (q (q (q (w 0x8de08f814280e7 0x97a124c05b044d 0x7f2127c2810bf2 0x7f61128227042a) (w 0x8561ad858d05d5 0xd02129c5830655 0x54419b425f8c5a 0x111411985ca82a3)) (q (w 0xa1e1198444850b 0xa2606e80db0291 0x8a60e381c90451 0x41a087c10f0335) (w 0x1642594107815e 0xc2c09483048337 0xa6e05780c68253 0x3d607b80f50729))) (q (q (w 0x4da07bc14d0875 0x8e41d74137873e 0x22c04485b685b3 0x72c125828c85d7) (w 0x18541b140b38166 0xbf602280c885ef 0xc5e08882d305fd 0xb3c16883e303f9)) (q (w 0xe1a190c00900a2 0xd362e78007001a 0x60c07f8105037d 0x1714313808900e2) (w 0x4cc04882c300b2 0x22c0448386869f 0xd441a780c886a3 0x4c41a6434f8582)))) (q (q (q (w 0xfa40c6818b066e 0x144221814b029a 0xd7e04883510192 0x15041f485ad0a71) (w 0x4c40d88337060e 0xe0e29f83bb024e 0x14e404181110731 0x4b40ad830707d2)) (q (w 0xd341378383024a 0x63c0c6818b07ce 0xec4022818506e2 0x32402c80c50bea) (w 0xb541dd809106a2 0xd3c1af853f0b9e 0x8ec15740838582 0x4b61678008824b))) (q (q (w 0xd8a0f7c1ef04ad 0x5d40b7423b861e 0xd360f6825685ab 0x89404880550079) (w 0x20e048808300aa 0x89c031801d0755 0x170c06480c700da 0x24404182c30582)) (q (w 0x1040218394803b 0xc1c10b830a8083 0x20e14385108087 0xca2143c29d0591) (w 0x1c1cb4197832e 0x1a161c55b0016 0x50a1a7c153029e 0x3c4005800701ba))))) (q (q (q (q (w 0xd7e005800701b6 0x137c0058007092d 0xd7e078835e8707 0xe2e04280570191) (w 0x7da1c8c26b03ed 0x341c141f78482 0xd7e006835e8707 0xe56029805701cd)) (q (w 0x3fa191c32306b1 0xe6606485e500b6 0xe461b782410721 0x11fa0a8c32502a1) (w 0xa5424843258462 0x8e426e43b18526 0x16ea1ddc4e50876 0xef626e80ad0152))) (q (q (w 0xefe27282390875 0xf0622d80cf08f1 0xf2e247827108a9 0x15c02780530021) (w 0xf7e117844c87ab 0x83614783f30419 0xec4240829d0a81 0x6e00d851a8763)) (q (w 0x15b21f3c59f0ae9 0xd2422743e98692 0xdbc19143eb88a6 0xf1c071432386e2) (w 0x25c12a8092878f 0x1102012c085004a 0x10fa12ac50d0462 0xada192c32507be)))) (q (q (q (w 0x180a1efc1d703b2 0xf7c16743b18762 0x16121f6c43707bf 0xbbc19843f38522) (w 0x97e12f82e68663 0x15f2173c11105fd 0xfde2ff855106fa 0x116a1fec18f0129)) (q (w 0x153a208c4e904de 0x99c136826f05a2 0x9ac16884648827 0x104e133841308e2) (w 0x14bc13882d10a45 0x104e209846104ce 0xed220bc241014d 0xcda20cc38904de))) (q (q (w 0x6c41ef44278262 0x189c00680a30156 0x9bc23241db83b6 0x9b42a7446384d6) (w 0x1182136c46308e2 0x6fa230c52304e2 0x11c60a98463831a 0x9b613684610a5d)) (q (w 0x5aa01bc0370285 0x6fc09581790212 0x99c04383fd012e 0x76403d4461831e) (w 0x5e4013806b0172 0x21c1fe8097018a 0x6fc0a981550716 0x63c0dd826708c2)))))) (q (q (q (q (q (w 0xdc0a3407b8826 0x2e615382ce806f 0x22085c1c90215 0xdd41d6438b8b7e) (w 0xff61bb809e875b 0x132209c2c101c5 0x240184085810a 0x7f612881fc8063)) (q (w 0x1652012c0eb0049 0xdd4203446186f6 0xe860eb83a0880f 0x262127c2c1049d) (w 0xde4061409985ae 0x35606a80f48187 0x82a07ac2d705e1 0x82e1828307007e))) (q (q (w 0x48a0f3c2c103cd 0x14012412386f6 0x4061608100804b 0x2160c2c1036d) (w 0x2040b980d9005a 0xd0413e827b00ca 0xb4c1208413068a 0x137c1c1400186e2)) (q (w 0x19614c83ac805b 0x36614a80a103ed 0xb74098835f02d5 0xe3c0c68339066e) (w 0x114a0b9c1bb037e 0x11f20fbc51f0462 0xd7a13dc4350462 0x1342178c18d0316)))) (q (q (q (w 0x5aa19cc18506b6 0xcd21a2c18d0316 0x60a19ac2dd05be 0xb56002801705aa) (w 0x7ee1b8836f03f5 0x3721c1c3710791 0x15c1dc40dd8112 0x8cc22843b985e2)) (q (w 0xa160dd82848793 0x151a23fc2310a39 0x2ac1054481845e 0x47c1dc81df05be) (w 0x16c062812705e2 0xdc15f81bf02fe 0x47e0ca81470286 0x50e2b482ef0af9))) (q (q (w 0x32401a82d907a9 0x75403b4147818a 0x16ec06d807783a2 0x51c06280c9006a) (w 0x114402780c881b7 0x51e2ba851d0466 0x10da0eac36f0429 0x3e00781db011e)) (q (w 0x1134027c04f0311 0x34007854b0462 0x14420c4c5590a32 0x148a0edc513001e) (w 0x76c0f28525001e 0x10fc027800c83b7 0x76c11782390a26 0x36c0c482ef03aa))))) (q (q (q (q (w 0x61407e80f300f6 0x3e41cc81470316 0x5cc08f81bf02fa 0x14540078480809f) (w 0x36c02781890aa6 0x62c0be8399031e 0x3f407c8173037e 0xd24061400f823e)) (q (w 0x133a027c07b06e2 0x177c1678291075a 0x1334177835b081e 0x6ec00784d102e6) (w 0x5cc018807b06de 0x13241ae81bb001e 0xd1206dc1bb001e 0x36c26981bf0362))) (q (q (w 0x46a007c1bb001e 0x36e1838305007e 0xc2007c517001d 0x47e11c8439048e) (w 0xce20a3c2c7065a 0x5ce0dd807b06de 0x6ec00781470999 0x10405b41478986)) (q (w 0x98c03f808d0102 0xfc406684bd03ca 0x9cc15b81ed08b2 0xccc13a831f087a) (w 0xbb417982cf05a2 0xdcc1e1858306ae 0x994211841b0842 0x12fc1a483f906ca)))) (q (q (q (w 0x73c26984cf09a2 0x1ec1b8836f047e 0x12e42628493098e 0x58421c84bb0992) (w 0x5ac0d5847702e2 0x6ec007815b02be 0x133c02784d08083 0x58421c81cf09a6)) (q (w 0x57c0b581ab08ee 0x104261800f02b6 0x4140c140418376 0x224313831900e2) (w 0x1034037805102e6 0x1ec1b881b703fa 0x130425d84c7001e 0x134417784bf099e))) (q (q (w 0x6ec02084cd0992 0x73c269404f8522 0x10e41eb815d0692 0x13c25e823303ca) (w 0x1ec1b882d1059e 0x13042678241001e 0x133426484d1097e 0x130a027c1bb0082)) (q (w 0x1334007804f023e 0x51a027c1bb0082 0xeb2037c1bb0082 0x133c14883490862) (w 0x16c426984d1059e 0x13c03784cd0992 0x1060dd807b0082 0x13e044808b0511))))))))) (q (q (q (q (q (q (q (q (w 0x18c01f85eb0bc1 0x32201fc5d100b6 0x16c01f8063809e 0x10fc01fc0410452) (w 0x3c11c822f02aa 0x8a4031406f8082 0x22c008408d80b6 0x2f205bc0c90b4e)) (q (w 0x23406485a70116 0x31c0c085c8819b 0x47e02080530192 0x2de05b82330199) (w 0x79404d81010885 0x112422786270156 0x33611980110882 0x34038818b0305))) (q (q (w 0x51e04481018c4e 0x5040668513017a 0xb3c14880b700ae 0x55408f807b011a) (w 0x3c0208153029e 0x2de120824e811b 0x80c08380fd003d 0x178404d80b70a66)) (q (w 0x174402781e303ea 0x148c04182290492 0x554046854d050a 0x104007807b032a) (w 0x18a00fc11f00de 0xc9a027c13f022e 0x15e2021c3070086 0x60a031c56505de)))) (q (q (q (w 0x341c9406f80e2 0x54c0a7834f0016 0x2c00683b48107 0x148a046c55d000e) (w 0x2de2a685330826 0x33629683490a61 0xeba07ec5ef0081 0x31c02b8141028e)) (q (w 0x15640a9814f01fa 0x7c007804102ae 0x30408083ae81fb 0x54c0a780570282) (w 0xeba060c1570ab2 0x55c07e80c10b4e 0x12cc0078041003e 0x7c00780410182))) (q (q (w 0x14c06440c181fa 0x82080c0410182 0xd9c13f83550422 0x15dc2ba829906ca) (w 0xd4c1e885df035a 0x98c1c183cd078a 0x21c236852b03ca 0x122c079810100fa)) (q (w 0x2bc05281490a76 0xac029800b0076 0x146407e809b0182 0x15642ab8563007e) (w 0x54c22684ad0a02 0xdbc0aa8157029e 0x104007807b06e2 0x3fc0c1400f803e))))) (q (q (q (q (w 0xc8a002c00500da 0xbc200fc271053a 0xd242af402185b6 0xb0a015c55d0ab6) (w 0x341da84f30692 0xae01580070016 0x38201dc2330a35 0xb6c003800b001a)) (q (w 0x15dc1a48572807f 0x123c14c853e8083 0x7a40e3822280a7 0x7240e9811280db) (w 0x3ec0c1407b839a 0x38613784128183 0xdc414c849f0759 0xf0c07040fd8482))) (q (q (w 0x44e13784608203 0xfba081c3750205 0x13dc14741178836 0x22c1c4411f815e) (w 0x341c4413f8112 0x119c00384670016 0x2c00383b68283 0x2f20a3c555001a)) (q (w 0x144c006800b000e 0x19c00784b6817b 0xb7416f833280cf 0x5c619a835e8293) (w 0x2c00680070b75 0xecc068801082e7 0x2c006800702fb 0x34406784328303)))) (q (q (q (w 0x5ce2a2817281a3 0x2c00680070725 0x3416141898aa6 0x4de09b8328836f) (w 0x6ee00783770859 0x9220ccc00f0331 0x98413f41398272 0x73620182fe838f)) (q (w 0x7ea052c0a500e9 0x187429141cf819e 0x76e007858883ab 0x73618781cd0375) (w 0x17a2065c0cb0651 0x64c2f441e9835e 0x64e0d581bf035e 0x6ac0a9814f0bd1))) (q (q (w 0x7740ff41938326 0x7a60d581e883fb 0x10220ffc3f907f9 0x540f9421184da) (w 0x5dc0bc80950126 0x2413683f4802b 0x5e600784088127 0x4a20f9c1b10bd1)) (q (w 0x78210ac203055a 0x86619b849b0432 0x65e0078111032d 0x7ca114c3f90759) (w 0x94410c41f3835a 0x73616981cc8433 0x16aa01bc037046d 0x8de1cf800f05fa)))))) (q (q (q (q (q (w 0xb4c214862b0605 0x40c1f98460847f 0x93e19e82ca848f 0x43c2d54261854a) (w 0x540c1410f8222 0x7ca00ac17501d6 0x5740f94273831a 0x1242139c273037e)) (q (w 0x11fa13ac48d0692 0x8e42bb428584d6 0xa1614282c88513 0xa14164826b08a1) (w 0x9ec14e81f6850b 0xa4c2554285850a 0x6de2ad81b6855b 0xb0e2bb82930a75))) (q (q (w 0xa4e22982930885 0xeca16cc3a70add 0xb6e0058007001a 0x2c003800d075d) (w 0xbc613583f485bf 0xbce0d881ad007d 0xbf60d881ad0119 0x7de0fb845d04f5)) (q (w 0x58a13dc14d08a5 0x1392077c0eb01de 0x53421f40f781ee 0x162408b41638a32) (w 0x7241048022822f 0x2c00383aa8393 0x156416f4303801a 0x117c138851c85bf)))) (q (q (q (w 0xc0e29a8302860b 0x8c422882710865 0x10d2182c2c9060a 0x346068845501a6) (w 0x34e0a080cf05b5 0xc7e23982710af9 0x122a191c29d091d 0xb0a196c577053a)) (q (w 0x15f2149c2930472 0xec410842c38646 0xb7c11780bc8423 0x117c067847c8647) (w 0xce620381b68667 0x8bc23680cf0915 0x33c24243338666 0x14f2069c0d30282))) (q (q (w 0xace29f85410566 0x14c429780cd06c9 0x6bc0d58302869f 0xc7618e80da86a7) (w 0xb221aac1b1057e 0xce404642938526 0x3342304339896a 0x14bc136852b0a4e)) (q (w 0x15dc2038572819b 0x13ac088857086b7 0xb640e6857486bb 0x15f42bc85670ade) (w 0xd6c2ba41cd89d2 0x11341f5832a85b3 0x5ba1adc4510b1e 0x6bc16f436f835a))))) (q (q (q (q (w 0xc3c19843718356 0xdce229844b089a 0x8ea1c1c30f07d1 0x15a42b285610692) (w 0x484094423b8ac6 0xa7409141218406 0xebc1cb83b3076e 0xa1412a412389e6)) (q (w 0xb6a12ac58907b2 0x8e41964285890a 0x1624206840906b6 0xb6c13581d485b7) (w 0x80c19241d5858e 0x8461638210865b 0xac06d800f022d 0x6bc0af802d096a))) (q (q (w 0xafc09981ab037e 0x84410a8254822f 0x85606882bf0266 0x7ea1c4c30d01b5) (w 0x11e427384e90692 0x8541ccc00f09d6 0xb1c136811701a2 0xc7c14e83ca822f)) (q (w 0xf6406881f7060a 0x1142d541f78b12 0xca41a9839f0c6e 0xac0a3800f055a) (w 0x52c0af802d096a 0xab60d581bf035e 0x15c42b4823f0af5 0x86c14e81f506ba)))) (q (q (q (w 0xbec1ab81d904ea 0xb0c1d0847b05da 0x102420682b90522 0x9b42c481f70422) (w 0xe640ecc0d1058e 0x9b415680d10602 0xefa08bc2c7022e 0xa2422941f7801e)) (q (w 0xb1c13682da8423 0x46a13ac0d1047f 0xb9428c411b8c2e 0x8e411881e3075e) (w 0x176411d826306e6 0x10a421584010bbe 0xb1c13680cd085a 0x10c0fb8133039a))) (q (q (w 0x60c03e808b0236 0x6bc0a582bf020a 0x6ac0df831902de 0x33608b8133049a) (w 0x3340688117047d 0xa6a066c11703ee 0x12c01e41178096 0x136045804c807b)) (q (w 0x1182118c3330811 0x9b41c9823f8692 0xebc279800f076a 0x9340528397092e) (w 0x33402682c705f2 0x3c14e81028513 0x125c27983b3076a 0x3f426d42ad872e))))))) (q (q (q (q (q (q (w 0x13ac27384d908f2 0x89404d8231001e 0x45c01e80c70762 0x60c04482ad0096) (w 0x46c0218175039a 0x3fc0ac81610372 0xc0415f81bf04da 0x4cc066804d0512)) (q (w 0x6422b403d858e 0x6ac0df816f0306 0x33604380c9049a 0x3340df80150b79) (w 0x1bc15640fd810e 0x214066830101fe 0x314064803501fa 0xf6099803d010e))) (q (q (w 0xbbc037c00f0469 0xed424b83af010b 0x3c20340cd8726 0xe5c1da849709e6) (w 0x11e41a4801e81ff 0x116c27584e709d2 0x8540ec4175801e 0x3c19c41d9831a)) (q (w 0xfd210ac1af005a 0x234015800f04e2 0x6140d78141005a 0xf40c6818f0316) (w 0x3440ba81d884e3 0xf40c2818f04e2 0x3c10a827483b3 0xb1c13681d9077e)))) (q (q (q (w 0x6340c7818b030a 0xf040ba41d9807a 0x29407f4175801e 0x186a138c04d049a) (w 0x5841368271084e 0xf40c78185058e 0x9b410a427183b2 0xec40288230842b)) (q (w 0x22431380ab0192 0x764138821502ea 0x9b40c2818b031a 0x8c601e818f058e) (w 0xcc03081590671 0x8c4156804b018e 0x8540ba804d04da 0xb1c0c5818d03b2))) (q (q (w 0xce01e8185031e 0xe5c17583c70755 0x4fa01ec08900fa 0x3c0ce4061810e) (w 0x4fe00785aa8113 0x642041c5530105 0x6416a415983a6 0x6461bc85ec8033)) (q (w 0x43a0cec37b0661 0x1c4002410f801e 0x7e067801e800b 0x52038c00f038d) (w 0x3c065401582ee 0x5de15d83c68197 0x862000c00f0001 0xe405941c7866a))))) (q (q (q (q (w 0x111c0c081fa8167 0x9ac20d80c30b12 0xa142f4829d075a 0x12d40db808d0056) (w 0x69c0d1815f02c2 0xa1a061c1a5037e 0xf840d3828501a6 0xac1368359082a)) (q (w 0x62c0c784b5011a 0xb1c0618185031a 0x642061c033034a 0x12d40158285061e) (w 0x420b0c14705be 0x22c06e40118472 0x145400d832a81bb 0xe0c020401b8a32))) (q (q (w 0x6061f3836506ce 0x2720c8c23906b5 0x8340e5824b03ba 0x4740d080df00b2) (w 0x10a02cc49d0166 0x27615f81a5033e 0x14ac2b180010ad5 0x15cc2368501095a)) (q (w 0xf3c20285830322 0xf641ee82b30786 0xec413682c905b6 0x160c0c84001858e) (w 0x79c277411d87ba 0xaaa0c8c1c10a0a 0x11b42ba852b0082 0xd3c071857a8083)))) (q (q (q (w 0xacc1e185df0302 0xb6c14983d907b6 0x31403e808704da 0x2071c2c70762) (w 0x60410840018186 0xa4c1ed85df0186 0x60616383b10186 0x4c1da826b0b6d)) (q (w 0x3240c08267012e 0x2b40548001010e 0x6061803301c6 0x2c4063862700b1) (w 0x5f4009862e80b3 0x17c406280c9015a 0x16400080d1010e 0x60198133034e))) (q (q (w 0x12c043826d0079 0x13416380c7018a 0xd241c8841e812f 0x16dc2798397061e) (w 0x17d41da83b7075e 0x25c04d80ad0152 0x33c1d940e3809a 0x314313804b00c2)) (q (w 0x127a030c04d018e 0x16dc1cb81230482 0x2b405485f5076a 0xec407180610136) (w 0x13416381a700b2 0x30c01981330002 0x5dc1b3857a8003 0xc241a782b3061a)))))) (q (q (q (q (q (w 0x46401c85df04aa 0xb2401e83db00aa 0x5c03e808704da 0xb1c1d880c7018a) (w 0xcc0618001013a 0x9601283188003 0x2cc06e80df0341 0x31c0628627002e)) (q (w 0x5f200bc0b1093a 0x17c406280ad004a 0x4cc00080d1010e 0xcc00b80c3034e) (w 0x9ac1c884088003 0x17d41da85b7072e 0x25c04d80ad0152 0xcac1c94025809a))) (q (q (w 0x90413e83d30b06 0x13cc1cb826b0692 0x17d41da83af0b6e 0x18404d80ad0152) (w 0x13416383b1004a 0xcc0d380170002 0x47402040018186 0x34414983dd0b06)) (q (w 0x69c163826d030a 0x5c000818f0186 0x694069403d8066 0x63416383b1004a) (w 0x5c000818f0316 0xcc0d3803d0066 0x110c14a84348003 0x9620485a30472)))) (q (q (q (w 0xb2019c1a90001 0x17a40db828501b2 0x7dc012403d8606 0x25e0fb840880b3) (w 0xc942e082450425 0x16404b82910516 0xa44196828c813b 0xefc007802502f2)) (q (w 0x2a6000813306aa 0x17540b780c10045 0x25c05780ab0522 0xc2a056c0eb00b2) (w 0x5bc0c180fb0392 0xf2058c0eb057e 0x6cc019805902ba 0x40d881ad037e))) (q (q (w 0xd403580b480b3 0x21c06280c9012a 0xb1c02c826704da 0x16600081b30066) (w 0xa4404585d50045 0x25c05780ab015a 0x6cc019815d013a 0x402c81b1037e)) (q (w 0x31c04d80ca8047 0xb40a380510222 0xcc01183190646 0x40d881ad0266) (w 0x9b404380788047 0xdba02cc1bf04ce 0x21c062818300d6 0x41408480d10bba))))) (q (q (q (q (w 0x1ae0df81b302ba 0x21c00782370651 0x1ac069802d028e 0x6c40a580590046) (w 0xb1c0d981bf035a 0x8e09980330002 0x3400580070021 0xa440d885d705be)) (q (w 0x222008c1f70812 0x18ac173809b067e 0x10a419780c7071a 0x8d408880510652) (w 0x51c191800f05e2 0xb7c016808d036e 0x9b400882730362 0x6cc0694011858e))) (q (q (w 0x63c00881b100f3 0x8c0c2818d0316 0x2c2008c0330002 0x4a405581c90116) (w 0xefc304800f004a 0x4cc15f815d0152 0x482011c0010366 0xbcc191803d00a2)) (q (w 0x6c408d80230632 0x6fc0d980330022 0x6b409982c700b2 0x3cc0c140118002) (w 0xe7c02281650276 0x26c19480c90332 0x34c030800f010e 0x440358319005a)))) (q (q (q (w 0x6cc0df81ad0296 0x40d880330266 0x5fc13c858e8023 0x3c11a82ef0646) (w 0xb7c016808d04da 0x6140c6818b031e 0x416381b10022 0x7ac09f40118066)) (q (w 0xca4065839f0136 0xb40a3800f0222 0x6fc0d6814b02be 0xc5c1c940238362) (w 0x340058007061a 0x18ac14885d706d6 0xbc42148409068e 0x17a40db8147001e))) (q (q (w 0x6340c2802d011a 0x8c0c7826d0316 0xcc008813306aa 0x6c403c82c70002) (w 0x8c0c6818b031e 0x4099801106aa 0x53409f40018066 0x162008c5290a56)) (q (w 0x118a011c26d031e 0x2641b1402582ba 0x160c2ef829f06ae 0x10ac2148103030e) (w 0xce1a4800f080e 0x79c1ab82e30681 0x10841e184050b06 0x3d201ec2410836)))))))) (q (q (q (q (q (q (q (w 0xc4c18a823d02ce 0xb4c17382210686 0x184421684030692 0x4d417440518856) (w 0x18142c482d305fe 0xc3c0ce83fb07ca 0x3142f283bc80b3 0xf0c28880b700fa)) (q (w 0xcac1eb840d03ca 0x153429185330482 0x153c0ca80170046 0x63c07e40238a96) (w 0x3c230826d00c3 0x15441a4802309ba 0x151c2a5854f0a9a 0x16ea011c0010266))) (q (q (w 0x13406386270096 0x93405285ba8097 0x14cc12084a90906 0x13402583bd020e) (w 0x6940d181728097 0xe241b1406b821a 0x1440df85490256 0x9b40498357030a)) (q (w 0x148c25084f50266 0x3c2a785510692 0x151c0ed841b081a 0xafc000806b09ba) (w 0x1ac03080010a9a 0x15441a4804b0046 0x4cc2a785230a9a 0x19429c40238002)))) (q (q (q (w 0x103c02c85df0912 0x12e1a4832b05de 0x14ec14c803d0759 0xf61a4804b0916) (w 0x106c11982c10a29 0x158c29b823b0532 0xf601e8449090e 0x11ac025c2ef00b1)) (q (w 0xf4137846908da 0xf42848436807b 0x46406e85f6807b 0xf403d80430416) (w 0xf61ef8327057e 0xf4028c507086d 0x5c1ef814b011e 0x1662858436807b))) (q (q (w 0x69c07683df007a 0x5c0df8319034a 0xf6011808f0266 0x9bc14c8265080d) (w 0x504142808d0606 0x6340c28017034a 0xf601e81a70316 0x14202cc55f00b1)) (q (w 0xf7c02c803d0ab6 0x8c0478017034e 0x13c40d383ec807b 0x8c047803d0a4a) (w 0xf8c13b403d802e 0x1661ef805185a2 0x8c09982e10079 0xe4c02583b6807b))))) (q (q (q (q (w 0x116c08084da80c3 0x40c1d6800f0836 0x384007842e80cb 0x19423984eb0a82) (w 0x6ec1ce813e80cb 0x139c2bd85730ada 0x14ac025852880d7 0x19203cc5310a4e)) (q (w 0x1140358079054e 0xb3c14880bb018e 0x36c0c181cd00fa 0xc9c0dc824d02de) (w 0x52c09580ef020a 0xb8404781bf0632 0x4cc15f803d0046 0x40c1f9840680cb))) (q (q (w 0x1032035c0f7001e 0x106272804103b6 0x13ac0a1826f00dd 0xb8402c406f88e6) (w 0x9bc20384b480f7 0xb40a0808d001e 0xb8403d81af03d2 0x614099803d0046)) (q (w 0x226032818b031a 0x12e270804b09c5 0x12c00784a307e9 0x12e03c806f0692) (w 0x734025806b04f5 0xc1a020c1330082 0xa9c30d81270262 0xb840448041059e)))) (q (q (q (w 0xafc01e81330046 0x8d2020c065030a 0x15cc137800f00c6 0x11bc296857909ce) (w 0xb8403281850082 0xf601e81330046 0x102a020c41901fd 0x69c02c404b801e)) (q (w 0x6fa032c023002e 0x63c03480c900be 0x1841d7405f810e 0x1ae026862700ea) (w 0x6e416f80a500c1 0x1be0d5805880c3 0x4cc035800500c2 0x4ac0a5805f009a))) (q (q (w 0x1242002c025037e 0xd740d580cb0142 0x142758541096a 0x17c0328025039a) (w 0x8c0df812b007a 0xafc06d40058266 0xc3c200819c80c3 0x15cc2b2856d0376)) (q (w 0x73400284e70af6 0x52c032813300c2 0x23c0df812b064e 0x16011803d00be) (w 0x13a4120804b014d 0xe4a025c53f00a6 0x10641a4800f08c2 0xed41d784f3092e)))))) (q (q (q (q (q (w 0x45c31483970b6e 0x17c032804d000a 0xfd2002c023007a 0x2342f4800f04de) (w 0x14e01681410056 0x6bc09783df0051 0x6140c581bd00a6 0x17c0328025000a)) (q (w 0x16da014c023007a 0x13408b86290082 0x19400281850052 0x16011803d00be) (w 0xf0c1e7826901c1 0xa6412083ad0836 0x50404683030bd2 0x68c14281b7096a))) (q (q (w 0x17c0134029834e 0x16cc03480c90026 0xa2009c10d010e 0x4c08681a5002e) (w 0xa601a805c804f 0xb400783f90205 0x4ac08684b5011a 0x12c2be4035837e)) (q (w 0x64064403d891e 0x1bc01a40198116 0x8c00280270026 0xd403781b6806b) (w 0x4c08681bf0256 0x16201ac023000a 0x6140c58053035e 0x140138013021a)))) (q (q (q (w 0x39a01ac0350046 0x1440e581d1023e 0x4ac05c81b907c6 0x18a400981bf0032) (w 0xcec0f880508083 0x14c0ad813105a2 0xd402081850316 0x140868013004e)) (q (w 0x101c0a140058046 0x6340294023846a 0x68c0464027830a 0x3a40304035834a) (w 0x59c02380d48083 0x4fc188813702d2 0x1042a48111032e 0xfec1ce819d061a))) (q (q (w 0x162421684450a8e 0x13740b9800f004a 0x153c2a1854d0a96 0x52c000813309ea) (w 0x49419e4047837e 0xda4167404b848a 0xb44025804100bb 0x12e0d881a901da)) (q (w 0x12c3148243092d 0x1354272823309ae 0x23c09980250876 0x11f202fc1a90032) (w 0x186287850d082e 0x98c20981e50a6d 0x32401480c480cb 0x19625180648053))))) (q (q (q (q (w 0x19422080490021 0x104030802900fa 0x12c167829106d2 0x23c01281b30266) (w 0x1dc2d881a90032 0x10b42ec83d1073a 0x17c007842b0852 0x6b40d481b1008e)) (q (w 0x12c01d4011800a 0x15cc012844f0a0e 0x23c09980110b62 0x6b40d481b1008e) (w 0x6fc0848069000a 0x6b40d481b1008e 0xa441274011800a 0x9841818241014e))) (q (q (w 0x3c21483d100ba 0x7cc01681b7050a 0x6c40d980470022 0x4600281ad0352) (w 0xa5c01780d70701 0xa0403f80810196 0x3840508191014e 0x10ac2ec826f0482)) (q (w 0xa6007842907a2 0x1c005800d0199 0xa418182a50bae 0xfd416b82f50696) (w 0xa14137800f046a 0x6dc16f8141005a 0x6cc17e81f302e6 0x6340c781a90362)))) (q (q (q (w 0x6b40008011030a 0x16c41814007800a 0x51c08880cb0142 0x6cc1aa802d050a) (w 0x6c408681730352 0x6b40008133000e 0xffc1954001800a 0xbdc1954005833a)) (q (w 0xc3c1a48004800f 0x15342a585490a8e 0x7c14240058aa2 0x2e01584b50282) (w 0x151a006c00f0775 0x15442a6854b047e 0x8d401180628023 0x11bc1d68472803f))) (q (q (w 0x8c137834e8047 0x162420d82cb0522 0x752011c267001e 0xac25a8141039e) (w 0x68c0d28173050a 0xcc26e402984da 0x15342a584650906 0x75427a84a10aa2)) (q (w 0xa61368029001a 0xbe0d281150085 0xf411781c30a39 0xee2ba852f0af2) (w 0x10842c1832b0311 0x504187826f06c6 0x17a401584b505be 0x1060d181a5028e))))))) (q (q (q (q (q (w 0xc3c2088349000d 0x13ac27384e509c2 0x5aa003c4e309b2 0x10e03381a3034a) (w 0x11e007817509b9 0x54c01780410069 0xce202ec2bf0093 0x6340b9808d0016)) (q (w 0xe3c0df81a5030a 0x94a005c26d00ba 0xac041842104d6 0xb7c0b98161011a) (w 0x54c0d1802f0bc6 0x2c0c781bf034a 0x69c0ca8031057e 0x62c029400b8002))) (q (q (w 0x14e0a78153030a 0x9b401480d10009 0x3440ea40058b42 0x153a006c00d0022) (w 0xafc002800d0076 0x9b40aa81530296 0x360438014800b 0x53c00280118372)) (q (w 0xb0c04f400582aa 0x7c2a7857d0ade 0xc1c2c482d90836 0x11c0938131057e) (w 0x6e40c2818f04da 0x16002838f037e 0xac041800f08c1 0x6ac01682df011a)))) (q (q (q (w 0x53c0a9800504da 0x3c1358460802b 0x5cc046802b0106 0x64c0d58371005a) (w 0x140a9814f002a 0x9e0c78026802b 0x541c781bf035e 0x4018800b000a)) (q (w 0x10f400b83de800b 0x124002808f0002 0x94170400b857e 0x5600280010086) (w 0x51c18780bf0339 0x52c15f8083005e 0x4ac0d1815305be 0x540a980350056))) (q (q (w 0x2c09581a30bce 0x102005c1a70002 0xd14010808d005e 0x6fc0d2818f031a) (w 0x2e000800b071e 0x8cc00d813900a1 0x177c1144015881a 0x10441a4832b081e)) (q (w 0x13ac27384e509c2 0xfaa00dc00f09b2 0x562c48461002a 0x542b982290aed) (w 0x6c0aa85890836 0x2c002800100ce 0x121c01984e0802b 0x15a42b2856308d2))))) (w 0x2c00a84a709f6 0x2b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8590704687),(2,1135039062526132318),(3,623994323982922515897876684858),(4,1835103),(5,1135039060043104350),(6,12147957904),(7,516155),(8,9297996777248775151760),(9,16175079577),(10,5111761484839801516082517489991768),(11,1794235),(12,12483756167),(13,76171182086289199532548159),(14,14630510679),(15,623960469890680350961306157112),(17,623989787485571707127005388859),(18,1384593),(19,76169189657781956613505118),(21,1135006073687965813),(22,837768498281513018),(26,12550733944),(27,8633913992795529773222),(30,5111707018198155945392548065558615),(31,124806650757288),(33,95668786675758),(37,5132043908952850665886920668987561),(38,1187975),(39,1058452576939663531),(41,623978001676536279429830148190),(44,1135030815786500248),(51,102266259095598),(54,14564319434),(56,28413151371721600143802394),(57,120960977551507),(61,76171182086306793195274384),(65,98967926202470),(66,316949224232528776009641058360),(70,98967590600824),(71,15101173912),(72,14631419999),(94,927840490828922958),(109,8707921672960638042284),(114,927821796849270879),(120,107214464712872),(133,1026942225639629000),(134,1974441),(135,3947868970543292301326),(137,299616552525258933874517852185),(141,102266259734699),(143,14698561675),(148,8670987639222433071242),(150,1802335),(158,3449191),(160,810742502202212376),(162,1135039612953886923),(163,1053941280395296874),(164,1974501),(168,139104395583661),(172,15772278989),(177,8855364976073895190575),(182,132506990706888),(184,8892141388229699272872),(185,1008905284121591904),(189,9335137988668561154249),(196,98967590600806),(205,1695879),(206,13577348635934797389872),(218,76473450479740094625972418),(219,98967590600818),(225,9298240006267967594703),(226,9298244509317973237960),(227,1085489020795371696),(229,14228807826),(244,11275575382),(247,15637995654),(254,123709756661965),(255,1711491561848447083),(256,13892698251),(259,139104396075184),(263,1053962173465329862),(269,120960977633482),(277,9298244509317771919561),(278,1058466873409741007),(290,1080994218401956012),(291,4563851682405733396400575938805822),(292,13893157039),(294,1286291),(299,13423403142),(302,16174129201),(303,35063091988392191936053318),(322,810742502202245148),(333,14698004619),(340,2535581007247903430780451618676762),(343,9335079445721964413122),(350,32644945174231755805507610),(351,227),(364,76171181577331859809353784),(367,1080962878159519856),(373,10134569046),(385,981883686357368922),(397,129207784562827),(398,76473450479738993033724076),(400,1026934527514255455),(410,16175112368),(414,139104060408025),(422,14564253830),(423,1711506405456576598),(424,119856901996639),(431,8412526042313250930856),(440,131952670908528),(447,16107962497),(450,123709756629147),(451,981864992377716831),(453,139098489348187),(455,1482928),(457,80273610948710),(458,873797845257437327),(459,80273610948722),(461,128656685744223),(465,113259362115600),(466,113261375381550),(468,131955220676703),(471,1080944184179867760),(474,80273610948728),(475,1053922586415644778),(484,79172891189327),(488,3416411),(495,1135030815786868892),(507,16913268865),(508,1843293),(512,3481969),(520,837753099548024890),(526,209465555796030),(530,309521584070648513799190675530),(531,16174678189),(533,230906032537662),(534,233105055793214),(536,14056963983500848717912),(568,1433769),(570,1139543212178383048),(573,1135039612953886924),(602,1135006073687965820),(633,1134987379708313724),(708,227057741840446),(717,13208413754460270772294),(718,120960977592459),(728,16980386011),(731,80273610948694),(743,15369715807),(754,13892763783),(755,1135006074023149614),(756,98967590600790),(780,1695939),(787,1261715),(788,1794195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1305694,get4 s1305694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1305694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xa440118411069d 0x8620e8267059a 0x2c002801b002a 0xed41ca829a802b) (w 0x142401e86290032 0x6e400a85790a5e 0x2c0338053029e 0x3c08940158002)) (q (w 0x50416f808d0056 0x6ac0f4802d0106 0x19c0a78153002a 0x4200ac0010016) (w 0x91a008c14f02aa 0x20c01581b7001e 0x6ac1b885e7005a 0x53c0a980050022))) (q (q (w 0x54000800b00ce 0x44006808c8023 0x54c0aa814f002a 0x36000800b00ce) (w 0xafc0078307000d 0x8400f82d8800f 0x6e40988127000e 0xc1c0ff856e800f)) (q (w 0x13a400785890836 0x49c003857d0aea 0xafc0138131035e 0x6141c7800b000a) (w 0x1600681bf031e 0x10c0ab838f02e1 0x56c2134007821a 0x400280070017)))) (q (q (q (w 0x19a006c1a9000b 0x2f2000c00d0002 0x166c0f181e50492 0xb4c007842b027a) (w 0x51c01682df011a 0x20c0a981b70bd2 0x6c400681ad037e 0xc1a008c001000a)) (q (w 0x10040ce830d009e 0xb7c046800f085a 0x52c0a980f1005a 0x440d681bf0106) (w 0x140d8800d057e 0x9bc042400f8002 0xb416f808d0312 0x6340d881410bd2))) (q (q (w 0x3c0c2818b031e 0xda007c00d000a 0xb7a008c15301f2 0x4200ac1b108e2) (w 0xcd40d6835f040e 0x3c000815702a2 0x782000c005001a 0x85c0b6400588ea)) (q (w 0x83c11181d703be 0x160ee8004801b 0xafc00183850251 0x2404580c900ae) (w 0xb3c152851e801f 0x241d481630552 0x43c12e82bc8023 0x145408882d30022))))) (q (q (q (q (w 0xaf2008c4d70a36 0x5341d48337061a 0xb4c088810f0296 0xb14296852709b2) (w 0xe94007839b0022 0x26c064804500ae 0x31402683a30116 0x3e0cd80170116)) (q (w 0x4612c825b04bd 0xc04883510bc9 0xa840e54003801e 0x3e004828f051a) (w 0x99c21281f500d9 0xa94098833c802f 0x6411682448033 0x240fe82a5067a))) (q (q (w 0x6e00482a50596 0x7e0ee82170435 0x1cc00780af01c9 0x82431480e48043) (w 0xcf400c801f048a 0x24152801b0042 0x2415282cb0006 0xe4c00b83968033)) (q (w 0x13cc1d783b5076e 0x640e180030c52 0x24165859d057e 0xb4c0088430802f) (w 0xd24187836105de 0xed41db8393072e 0xdb427983af0b6e 0x2bc102800e8023)))) (q (q (q (w 0x70c00186290022 0x5c14882bf0032 0x18a414d80e48023 0x3a00bc0110006) (w 0x39405780170072 0x3e00880030c52 0x17a2008c0550401 0x6b404781b10096)) (q (w 0x16c27885210716 0x2400e82eb0192 0x5c190807a802f 0x189c05180c900b6) (w 0x16dc27885cf0012 0x4400e82eb0006 0x3e0078091001e 0x460e282dd0289))) (q (q (w 0x51200bc5b10011 0x1b4101801103e2 0x3c00482d10023 0x6d40064017802e) (w 0xb440bd834d000a 0x173c00780090006 0x1600b801d09e2 0x7bc12b81d708f5)) (q (w 0x93415b400d801a 0xe1c168812d04a2 0xc00681590636 0x1415f800f0012) (w 0x72c08f4005802e 0x4b4150862901ca 0x1400480910006 0xdec1ba85768007)))))) (q (q (q (q (q (w 0xdd41bb8574800b 0xc05080708013 0x16002857c801b 0x3e28e837b0a31) (w 0x5e29f837b0a75 0x660b9837d0119 0x1200dc37b0791 0xc13f40058012)) (q (w 0x7600182628013 0x2003c003000d 0xf4400440018006 0x260e382d08007) (w 0x89411381ed0215 0xf140018016803f 0x14ac002801d054a 0x7c28c821f043a))) (q (q (w 0x1f404d829104ce 0x32406382cf05a2 0x12001c0450ab2 0x1200bc2cf056a) (w 0x43c2b5401d854a 0x46c15f80a1060e 0x6a41b4814b09ca 0x6b416f818d037e)) (q (w 0x14ec16781b1099a 0x122c00281ad002a 0xc1678017003a 0x6a400240038a96) (w 0x186427640158002 0xb7c1bd808c802f 0x9400ec1ad0362 0x36c107401f800a)))) (q (q (q (w 0xabc1b481ed057e 0xb4416785b10562 0x1424010c0e908e2 0xdec076800506fe) (w 0x8c28180208047 0x3c076800506fe 0x74002400f8002 0x12d2007c00f0002)) (q (w 0x86046801d86ea 0x42c0ad83df0356 0xb3c0368011038e 0xfdc00b814905a2) (w 0x2008c00f0002 0x434008402387ee 0x6b400c4011801e 0x400cc10d0362))) (q (q (w 0xaba012c00f0022 0xb442d882cf02f6 0x9400b80278292 0x2f2008c00f0022) (w 0x3c08681b1035a 0xdd428e400f8022 0x44007851f0002 0xd2008c015001f)) (q (w 0x9a00ac1a3003a 0x6b400c80bd01e2 0x408681a5002a 0xdfa007c011001e) (w 0x4601180010032 0x78400080050456 0xa8c150855f002f 0x415283750a16))))) (q (q (q (w 0x142400b40198022 0xa8c15080190aba 0x2200bc011054a 0x261ba850b02ae) (w 0x13cc00cc08b0189 0x18a418582090506 0x71c0ad80150236 0x142c00482d1021a)) (q (w 0x1400b82bf06ea 0x260088001054a 0x82414180190769 0x55c08d86290616) (w 0x4340e3803502b6 0x2428482bf05a2 0x41528005002e 0x1600882cf0022))) (q (q (w 0x42001c01b0005 0x1400880590026 0x4441fc800c8013 0xb418e814703f2) (w 0xa140d4803f0266 0x4400481ad0606 0x2c003810d000a 0x6cc0104005801e)) (q (w 0x43400281ab0002 0x7c00140058016 0x4416380050002 0x1e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h91 h94 h95 h96 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1305694 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1881,Z3829,(R (R u1 Z18 1) u2 2)⟩,⟨Z521,(R Z2302 u61 61),Z3951,Z521⟩,⟨(R u18 Z981 18),(R (R Z2724 u55 55) u61 61),Z4095,(R u18 Z981 18)⟩,⟨(R u123 (R u91 Z1387 91) 123),Z3317,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨Z146,(R Z1984 u55 55),Z3876,Z146⟩,⟨Z628,Z2356,Z3999,Z628⟩,⟨Z1076,Z2787,(R Z4114 u107 107),Z1076⟩,⟨(R (R Z1499 u95 95) u125 125),Z3560,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z249,Z2076,(R Z3907 u107 107),Z249⟩,⟨(R u79 Z761 79),(R u63 Z2394 63),Z4024,(R u79 Z761 79)⟩,⟨Z1161,(R (R Z2933 u59 59) u61 61),Z4132,Z1161⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3703,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z2193 u59 59),(R Z3929 u107 107),(R (R Z403 u80 80) u104 104)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2587 82) 98),(R Z4059 u115 115),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1228 96),(R Z3198 u61 61),(R Z4153 u115 115),(R u96 Z1228 96)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3762,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1898,Z3837,(R u65 Z28 65)⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z2324 u111 111),Z3956,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u82 Z1008 82),(R (R Z2750 u119 119) u125 125),(R Z4100 u124 124),(R u82 Z1008 82)⟩,⟨Z1414,Z3335,Z1414,Z1414⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z2010 u111 111) u119 119),Z3882,(R Z191 u66 66)⟩,⟨(R u79 Z656 79),Z2361,(R Z4006 u115 115),(R u79 Z656 79)⟩,⟨(R u82 Z1109 82),Z2804,(R Z4119 u107 107),(R u82 Z1109 82)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3594,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩,⟨⟨Z310,(R u98 Z2145 98),(R Z3912 u115 115),Z310⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2458,(R Z4028 u115 115),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2966,Z4136,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3721,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z434 65),Z2226,(R Z3934 u115 115),(R u65 Z434 65)⟩,⟨(R u82 Z906 82),(R (R Z2616 u55 55) u59 59),(R Z4063 u124 124),(R u82 Z906 82)⟩,⟨Z1254,(R u94 Z3223 94),(R Z4157 u115 115),Z1254⟩,⟨(R (R Z1796 u107 107) u115 115),Z3787,(R (R Z1796 u107 107) u115 115),(R (R Z1796 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 Z1911 34),Z3860,(R (R u65 Z34 65) u66 66)⟩,⟨Z590,Z2329,Z3960,Z590⟩,⟨Z1038,Z2757,Z4105,Z1038⟩,⟨(R u96 Z1432 96),Z3439,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u40 Z2020 40),Z3886,(R u65 Z221 65)⟩,⟨(R u79 Z660 79),Z2369,(R Z4012 u121 121),(R u79 Z660 79)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2881 u55 55),(R Z4123 u107 107),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3632,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z2154 98),(R Z3916 u124 124),(R u79 Z335 79)⟩,⟨Z792,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),(R Z4032 u124 124),Z792⟩,⟨Z1212,Z2978,Z4140,Z1212⟩,⟨(R u98 Z1730 98),Z3735,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2242,(R Z3938 u124 124),(R u65 Z449 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2655,(R Z4082 u107 107),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1288,(R u63 Z3246 63),Z4161,Z1288⟩,⟨(R u98 Z1839 98),Z3803,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1948 98),Z3868,(R u65 Z126 65)⟩,⟨(R Z617 u80 80),Z2339,Z3992,(R Z617 u80 80)⟩,⟨Z1069,Z2768,Z4110,Z1069⟩,⟨(R (R Z1470 u30 30) u61 61),Z3536,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z233 65),(R u40 Z2031 40),Z3900,(R u65 Z233 65)⟩,⟨(R u94 Z703 94),Z2381,Z4020,(R u94 Z703 94)⟩,⟨(R Z1153 u55 55),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4128,(R Z1153 u55 55)⟩,⟨(R u94 Z1551 94),Z3639,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R u79 Z344 79),Z2171,Z3922,(R u79 Z344 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u18 Z2560 18) 34),(R Z4054 u107 107),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u96 Z1222 96),(R Z3094 u59 59),Z4146,(R u96 Z1222 96)⟩,⟨(R u98 Z1736 98),Z3758,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R Z509 u66 66),Z2276,Z3945,(R Z509 u66 66)⟩,⟨(R u91 Z948 91),Z2670,Z4090,(R u91 Z948 91)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R u63 Z3267 63),(R (R Z4165 u121 121) u124 124),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z1866,Z3823,Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1892,Z3830,(R u65 Z24 65)⟩,⟨(R u79 Z539 79),Z2311,Z3952,(R u79 Z539 79)⟩,⟨(R u18 Z985 18),(R (R Z2726 u55 55) u61 61),Z4096,(R u18 Z985 18)⟩,⟨(R (R u91 Z1388 91) u95 95),Z3325,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨Z159,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3879,Z159⟩,⟨(R u79 Z645 79),Z2357,Z4000,(R u79 Z645 79)⟩,⟨(R u18 Z1083 18),Z2793,(R Z4115 u107 107),(R u18 Z1083 18)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3589,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨Z261,Z2089,Z3908,Z261⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u63 Z2396 63),Z4025,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2934 u59 59) u61 61),Z4133,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3716,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z2195 u59 59),Z3930,(R (R Z405 u80 80) u104 104)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2597,Z4060,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1231,(R (R Z3199 u30 30) u61 61),(R Z4154 u115 115),Z1231⟩,⟨Z1746,Z3763,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1900,Z3854,(R u65 Z29 65)⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z2325 u111 111) u125 125),Z3957,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u82 Z1009 82),(R (R Z2752 u119 119) u125 125),Z4102,(R u82 Z1009 82)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z3337,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨Z194,(R u40 Z2013 40),Z3883,Z194⟩,⟨(R u79 Z657 79),Z2363,Z4008,(R u79 Z657 79)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2805,(R Z4120 u107 107),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3595,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2148 98),Z3913,(R u79 Z328 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4029,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1182,Z2968,Z4137,Z1182⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3722,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z437 65),Z2229,Z3935,(R u65 Z437 65)⟩,⟨(R u82 Z907 82),(R (R Z2619 u55 55) u59 59),Z4064,(R u82 Z907 82)⟩,⟨(R Z1256 u27 27),(R (R Z3224 u125 125) u128 128),Z4158,(R Z1256 u27 27)⟩,⟨Z1799,Z3789,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u40 (R u34 Z1916 34) 40),Z3861,(R u65 Z115 65)⟩,⟨(R Z612 u80 80),Z2332,Z3981,(R Z612 u80 80)⟩,⟨Z1058,Z2761,Z4107,Z1058⟩,⟨(R u96 Z1437 96),Z3458,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z225 65),(R u40 Z2021 40),Z3895,(R u65 Z225 65)⟩,⟨Z664,Z2370,(R Z4014 u124 124),Z664⟩,⟨Z1129,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4124,Z1129⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3633,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2157 98),Z3917,(R u79 Z340 79)⟩,⟨Z795,Z2499,Z4033,Z795⟩,⟨(R u96 Z1213 96),(R (R Z3015 u121 121) u124 124),(R Z4142 u115 115),(R u96 Z1213 96)⟩,⟨(R u98 Z1731 98),Z3737,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2262,Z3939,(R u65 Z450 65)⟩,⟨Z917,Z2656,Z4084,Z917⟩,⟨(R u18 Z1297 18),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4162 u121 121),(R u18 Z1297 18)⟩,⟨(R u98 Z1840 98),Z3805,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1958,Z3873,(R u65 Z128 65)⟩,⟨Z618,Z2343,Z3994,Z618⟩,⟨Z1070,Z2779,(R Z4111 u121 121),Z1070⟩,⟨(R (R Z1471 u30 30) u61 61),Z3538,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),Z2064,Z3902,(R u65 Z237 65)⟩,⟨(R u94 Z707 94),(R u63 Z2385 63),Z4021,(R u94 Z707 94)⟩,⟨(R Z1154 u55 55),(R (R Z2911 u104 104) u128 128),Z4129,(R Z1154 u55 55)⟩,⟨(R u63 Z1568 63),Z3661,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z346 79),Z2175,Z3924,(R u79 Z346 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2577 82) 98),Z4055,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1223 96),(R Z3096 u59 59),(R Z4148 u121 121),(R u96 Z1223 96)⟩,⟨(R u98 Z1737 98),Z3759,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R Z510 u66 66),(R Z2297 u61 61),Z3948,(R Z510 u66 66)⟩,⟨(R u91 Z951 91),(R (R Z2697 u115 115) u124 124),(R Z4091 u115 115),(R u91 Z951 91)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R u63 Z3269 63),(R Z4166 u121 121),(R u94 (R u82 Z1332 82) 94)⟩,⟨Z1867,Z3826,Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1893,Z3833,(R u65 Z25 65)⟩,⟨(R u79 Z543 79),Z2320,Z3954,(R u79 Z543 79)⟩,⟨(R u82 Z997 82),(R (R Z2747 u119 119) u125 125),(R Z4097 u121 121),(R u82 Z997 82)⟩,⟨Z1394,Z3331,Z1394,Z1394⟩⟩,⟨⟨Z175,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3880,Z175⟩,⟨(R u79 Z646 79),Z2358,Z4004,(R u79 Z646 79)⟩,⟨(R u82 Z1103 82),Z2794,(R Z4117 u107 107),(R u82 Z1103 82)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3591,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨Z300,(R (R Z2114 u107 107) u121 121),Z3909,Z300⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u63 Z2399 63),Z4026,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2938 u59 59) u61 61),Z4134,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3718,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u1 Z417 1),(R Z2196 u59 59),Z3931,(R u1 Z417 1)⟩,⟨(R u82 Z901 82),Z2598,Z4061,(R u82 Z901 82)⟩,⟨Z1235,(R (R Z3200 u30 30) u61 61),(R (R Z4155 u115 115) u121 121),Z1235⟩,⟨Z1763,Z3784,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1901,Z3858,(R u65 Z31 65)⟩,⟨Z568,(R (R Z2326 u111 111) u125 125),(R Z3958 u121 121),Z568⟩,⟨(R u82 Z1011 82),Z2753,(R Z4103 u107 107),(R u82 Z1011 82)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z3339,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u40 Z2016 40),Z3884,(R u1 Z212 1)⟩,⟨(R u79 Z658 79),Z2365,Z4009,(R u79 Z658 79)⟩,⟨(R u82 Z1115 82),Z2859,(R (R Z4121 u107 107) u121 121),(R u82 Z1115 82)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3596,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2151 98),Z3914,(R u79 Z331 79)⟩,⟨Z788,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4030,Z788⟩,⟨Z1192,Z2969,(R Z4138 u121 121),Z1192⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3724,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2230,Z3936,(R u65 Z443 65)⟩,⟨(R u82 Z909 82),Z2647,Z4080,(R u82 Z909 82)⟩,⟨(R u91 Z1273 91),(R u63 Z3235 63),(R Z4159 u121 121),(R u91 Z1273 91)⟩,⟨(R u98 Z1827 98),Z3794,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1936 98),Z3863,(R u65 Z117 65)⟩,⟨(R Z614 u80 80),Z2333,Z3982,(R Z614 u80 80)⟩,⟨Z1064,Z2762,(R Z4108 u115 115),Z1064⟩,⟨Z1447,Z3488,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z231 65),(R u40 Z2025 40),Z3896,(R u65 Z231 65)⟩,⟨Z669,Z2371,Z4016,Z669⟩,⟨Z1140,(R (R Z2907 u119 119) u128 128),Z4126,Z1140⟩,⟨(R u94 Z1545 94),Z3635,(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z2158 98),Z3918,(R u79 Z341 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2538 u115 115) u121 121),Z4052,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u96 Z1216 96),Z3086,Z4144,(R u96 Z1216 96)⟩,⟨(R u98 Z1732 98),Z3739,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z460,Z2267,Z3942,Z460⟩,⟨Z924,Z2664,Z4085,Z924⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u63 Z3265 63),(R Z4163 u124 124),(R u94 (R u82 Z1319 82) 94)⟩,⟨Z1852,Z3806,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u40 Z1962 40),Z3874,(R u65 Z129 65)⟩,⟨Z625,Z2345,(R Z3996 u107 107),Z625⟩,⟨Z1072,Z2781,(R Z4112 u124 124),Z1072⟩,⟨(R Z1473 u61 61),Z3540,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z238 65),Z2067,Z3905,(R u65 Z238 65)⟩,⟨(R u94 Z716 94),(R u63 Z2388 63),Z4022,(R u94 Z716 94)⟩,⟨(R Z1155 u55 55),Z2920,(R Z4130 u121 121),(R Z1155 u55 55)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z3686,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩⟩,⟨⟨Z349,Z2181,Z3927,Z349⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2583 82) 98),Z4056,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1225 96),Z3177,(R Z4150 u124 124),(R u96 Z1225 96)⟩,⟨(R u98 Z1739 98),Z3760,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z512,(R Z2299 u61 61),Z3949,Z512⟩,⟨(R u91 Z960 91),(R (R Z2721 u55 55) u61 61),(R Z4092 u115 115),(R u91 Z960 91)⟩,⟨(R u91 Z1375 91),(R u63 Z3270 63),(R Z4167 u124 124),(R u91 Z1375 91)⟩,⟨Z1874,Z3827,Z1874,Z1874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1894,Z3835,(R u65 Z26 65)⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R Z2323 u111 111) u125 125),(R Z3955 u115 115),(R u91 (R u79 Z544 79) 91)⟩,⟨(R u82 Z1000 82),(R (R Z2748 u119 119) u125 125),(R Z4098 u121 121),(R u82 Z1000 82)⟩,⟨Z1410,Z3333,Z1410,Z1410⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3881,(R Z190 u66 66)⟩,⟨(R u79 Z648 79),Z2359,(R Z4005 u115 115),(R u79 Z648 79)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2802,(R (R Z4118 u107 107) u115 115),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3593,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨Z303,(R u34 Z2122 34),Z3911,Z303⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2435,Z4027,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2965,(R Z4135 u115 115),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3719,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2223,Z3933,(R u1 Z421 1)⟩,⟨(R u82 Z903 82),(R (R Z2615 u55 55) u59 59),(R Z4062 u121 121),(R u82 Z903 82)⟩,⟨Z1242,(R (R Z3201 u30 30) u61 61),(R (R Z4156 u115 115) u124 124),Z1242⟩,⟨Z1764,Z3786,Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1903,Z3859,(R u65 Z32 65)⟩,⟨Z588,(R (R Z2328 u111 111) u125 125),(R Z3959 u124 124),Z588⟩,⟨Z1023,Z2755,Z4104,Z1023⟩,⟨(R u96 (R u91 Z1426 91) 96),Z3341,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u40 Z2019 40),Z3885,(R u1 Z213 1)⟩,⟨(R u79 Z659 79),Z2367,Z4010,(R u79 Z659 79)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u40 Z2871 40),(R (R Z4122 u107 107) u124 124),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3620,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z2152 98),(R Z3915 u121 121),(R u79 Z334 79)⟩,⟨Z790,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R Z4031 u121 121),Z790⟩,⟨(R u96 Z1210 96),Z2977,(R Z4139 u124 124),(R u96 Z1210 96)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3733,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2233,(R Z3937 u121 121),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2652,(R Z4081 u107 107),(R u82 Z910 82)⟩,⟨(R Z1286 u121 121),(R u63 Z3236 63),(R Z4160 u124 124),(R Z1286 u121 121)⟩,⟨(R u98 Z1828 98),Z3801,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),Z3866,(R u65 Z125 65)⟩,⟨(R Z616 u80 80),Z2338,Z3986,(R Z616 u80 80)⟩,⟨Z1065,Z2767,Z4109,Z1065⟩,⟨(R (R Z1469 u30 30) u61 61),Z3495,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),(R u40 Z2028 40),Z3899,(R u65 Z232 65)⟩,⟨(R Z697 u30 30),Z2380,Z4018,(R Z697 u30 30)⟩,⟨(R Z1151 u55 55),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4127 u115 115),(R Z1151 u55 55)⟩,⟨(R u94 Z1546 94),Z3637,(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z2161 98),Z3921,(R u79 Z343 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u18 Z2557 18) 34),Z4053,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u96 Z1217 96),(R Z3092 u59 59),Z4145,(R u96 Z1217 96)⟩,⟨(R u98 Z1735 98),Z3756,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z472,(R (R Z2273 u107 107) u124 124),Z3943,Z472⟩,⟨Z936,Z2665,Z4086,Z936⟩,⟨(R u94 (R u82 Z1325 82) 94),(R u63 Z3266 63),Z4164,(R u94 (R u82 Z1325 82) 94)⟩,⟨Z1854,Z3813,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u40 Z1965 40),Z3875,(R u65 Z130 65)⟩,⟨Z626,Z2348,Z3998,Z626⟩,⟨Z1074,Z2782,Z4113,Z1074⟩,⟨(R u94 Z1481 94),Z3543,(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩,⟨⟨(R u65 Z239 65),Z2070,Z3906,(R u65 Z239 65)⟩,⟨(R Z719 u80 80),(R u63 Z2390 63),(R Z4023 u107 107),(R Z719 u80 80)⟩,⟨Z1158,Z2921,(R Z4131 u124 124),Z1158⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3697,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨Z385,(R Z2191 u59 59),Z3928,Z385⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2586 82) 98),Z4058,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1226 96),Z3194,Z4152,(R u96 Z1226 96)⟩,⟨(R u98 Z1740 98),Z3761,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z516,(R Z2300 u61 61),(R Z3950 u107 107),Z516⟩,⟨(R Z966 u115 115),(R (R Z2722 u55 55) u61 61),Z4094,(R Z966 u115 115)⟩,⟨(R u123 (R u91 Z1377 91) 123),(R u63 Z3272 63),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,⟨Z1880,Z3828,Z1880,Z1880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
