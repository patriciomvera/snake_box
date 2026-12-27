import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 524323) (lf 286727) (lf 286727)) (lf 7181000715) (lf 12322848423038629232654) (lf 1999084)) (node (node (lf 5301723143) (lf 128656685744206) (lf 5301723143) (lf 5301723143)) (lf 133603213631667) (lf 16443416787) (lf 3309867)) (node (lf 10330573028832560988168) (lf 33539064422427) (lf 893029) (lf 3318163)) (node (lf 15100780697) (lf 15503843527) (lf 15906726093) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 16241680498) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 62128917192781) (lf 3227907)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 12148170901) (lf 12691900403601361141784) (lf 3359035)) (node (lf 50031738740763) (lf 35738222026805) (lf 127558852591782) (lf 3178857)) (node (lf 1859747) (lf 13490512009) (lf 132506789224625) (lf 10200834072))) (node (node (node (lf 900812294115631238) (lf 12482797626) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 132505178579089) (lf 3326221)) (node (lf 46732801187861) (lf 101717107957911) (lf 120410617757850) (lf 3547567)) (node (lf 120409073868939) (lf 1532063) (lf 136904835915945) (lf 3441009)) (node (lf 3691307015) (lf 129206509478091) (lf 134156727763122) (lf 10469269532))) (node (node (node (lf 9887797121270329483274) (lf 15704342592) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 131953275011216) (lf 14295916691) (lf 3440927)) (node (lf 10256632912558071889926) (lf 35737953443865) (lf 53332555800657) (lf 3539279)) (node (lf 17044242358287) (lf 827477) (lf 1630361895557480490) (lf 3449251)) (node (lf 7046766601) (lf 7315497035) (lf 2039929) (lf 102265185058846)))) (node (node (node (node (lf 1204359) (lf 14630469667) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 936862535504150670) (lf 16376496316)) (node (node (lf 113809185431687) (lf 123159932829786) (lf 113809185431687) (lf 113809185431687)) (lf 8929043885775664726162) (lf 1720518) (lf 3457327)) (node (lf 1269787) (lf 1414163272303001626) (lf 57731273252903) (lf 3490145)) (node (lf 123155906789528) (lf 1035941177416278150) (lf 132507057627309) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 12214337590) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 101553901283135817486237712) (lf 3326211)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 51133398212635) (lf 3506491)) (node (lf 87421711769739) (lf 33539064438813) (lf 62129454243913) (lf 3391851)) (node (lf 10773348927599370633250) (lf 1044949476249747592) (lf 132506722107568) (lf 10201071640))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 7583703081) (lf 132506252353681) (lf 3490065)) (node (lf 954862087250813074) (lf 12282388631) (lf 51133398294557) (lf 3293509)) (node (lf 8043618171440365453450) (lf 11806492703664571351088) (lf 136904835670185) (lf 3539313)) (node (lf 127005875314855) (lf 129206375243915) (lf 66528306159669) (lf 113260167282716))) (node (node (node (lf 112711552966797) (lf 13825065027) (lf 112711552966797) (lf 112711552966797)) (lf 63225610018867) (lf 16309182611) (lf 3178789)) (node (lf 12282175639) (lf 136901614297257) (lf 1843408) (lf 3342675)) (node (lf 10671579287) (lf 1745101) (lf 129758144512202) (lf 3416479)) (node (lf 15637749927) (lf 7315628109) (lf 13872528070710125199448) (lf 119857371365406)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1712209) (lf 8658034785)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 4094074931) (lf 1622166) (lf 3277107)) (node (lf 50029859676187) (lf 12685107371) (lf 1612345848116068390) (lf 3309923)) (node (lf 1335331) (lf 7047028807) (lf 62129722695729) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 3288686631) (lf 123709085573321) (lf 3514795)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3326269)) (node (lf 102814874558603) (lf 11658630518499183001628) (lf 66528037642281) (lf 3539307)) (node (lf 1417385) (lf 58829979623499) (lf 1666395641519816754) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 62126769446957) (lf 1728595) (lf 3211543)) (node (lf 17044108140563) (lf 35737953558581) (lf 12839352759550854397980) (lf 3342663)) (node (lf 51131384569883) (lf 581699) (lf 1117024664621220008) (lf 3473779)) (node (lf 1035920284480454790) (lf 129207314768011) (lf 136905641320661) (lf 126454307012636))) (node (node (node (lf 2080514063) (lf 15704342595) (lf 2080514063) (lf 2080514063)) (lf 63225878470707) (lf 5973385299) (lf 3309861)) (node (lf 10671546503) (lf 833265998702641304) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 10671546511) (lf 56630151012359) (lf 1941613) (lf 3441023)) (node (lf 15637749897) (lf 14027432077) (lf 136905641238713) (lf 128653464518686)))) (node (node (node (node (lf 1543626759) (lf 15704809578) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 62127843434569) (lf 8657838145)) (node (node (lf 11879456911) (lf 126458870415456) (lf 11879456911) (lf 11879456911)) (lf 7852204085) (lf 66526426865689) (lf 3424567)) (node (lf 32437673615379) (lf 12550824107) (lf 127008828350631) (lf 3424615)) (node (lf 811043) (lf 7047159881) (lf 13577380161132188794928) (lf 133050571571216))) (node (node (node (lf 9740205152083657170950) (lf 131953610063926) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 166029477363750) (lf 123709085573265) (lf 3227913)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 120410617757850) (lf 3440961)) (node (lf 102815008776331) (lf 12685058205) (lf 136905372803303) (lf 3342701)) (node (lf 1368103) (lf 99739700883462732043010058) (lf 134706483716275) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 14630469696) (lf 13624270987) (lf 13624270987)) (lf 62126769446929) (lf 12470404363979179180050) (lf 3490077)) (node (lf 30238247673863) (lf 66524279136297) (lf 6376087631) (lf 3342667)) (node (lf 12684861595) (lf 598083) (lf 58830516477995) (lf 3342709)) (node (lf 2751782921) (lf 1053962173398212746) (lf 16712114389) (lf 136349911810076))) (node (node (node (lf 43432789794827) (lf 119860592590926) (lf 43432789794827) (lf 43432789794827)) (lf 92487031301390908245950482) (lf 7852466261) (lf 3309863)) (node (lf 48929945346057) (lf 1116994424494424216) (lf 133056343859362) (lf 3178845)) (node (lf 10671562897) (lf 127007486189767) (lf 13429734148748914294828) (lf 83572547584016)) (node (lf 7181017131) (lf 44535523106831) (lf 136905574121656) (lf 12214255651))))) (node (node (node (node (node (lf 548871) (lf 1335360) (lf 548871) (lf 548871)) (lf 58827831861259) (lf 114912858300615) (lf 16376496316)) (node (node (lf 5301854223) (lf 131955220676686) (lf 5301854223) (lf 5301854223)) (lf 133602945163411) (lf 16443416725) (lf 3359023)) (node (lf 10268893333) (lf 32439015923739) (lf 958565) (lf 3375457)) (node (lf 15100780689) (lf 13893165191) (lf 15906726061) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 7315234829) (lf 62128917192777) (lf 3260675)) (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 1794139) (lf 3391803)) (node (lf 50031738707987) (lf 35738222026797) (lf 127008761233574) (lf 3211625)) (node (lf 434211) (lf 15638077641) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 900812294652502150) (lf 113262180548666) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362477613) (lf 132506252353737) (lf 3162383)) (node (lf 10182981059645284720658) (lf 12416639143) (lf 53332555817045) (lf 3178821)) (node (lf 6862900449933387776138) (lf 1499295) (lf 136905372803273) (lf 3457393)) (node (lf 6912663591) (lf 113813212455051) (lf 133605831098546) (lf 100066027552796))) (node (node (node (lf 9887797121271134789642) (lf 16107044928) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 131953274978448) (lf 133605361361107) (lf 3473695)) (node (lf 10268893331) (lf 66524816023593) (lf 12987084341976450695256) (lf 3244369)) (node (lf 1288081172555055126) (lf 11953940565911115726914) (lf 130307900334283) (lf 3539321)) (node (lf 89464347826477860678582280) (lf 6241787981) (lf 66528306077785) (lf 10603724830)))) (node (node (node (node (lf 1335431) (lf 14631067738) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 114363102478478) (lf 1056863)) (node (node (lf 113810124972175) (lf 14630559834) (lf 113810124972175) (lf 113810124972175)) (lf 8929061900174174208146) (lf 14094483606) (lf 3506479)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 56631493189671) (lf 3514795)) (node (lf 123155906789520) (lf 1646665) (lf 15906480301) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 123709085573325) (lf 3350935)) (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 50033349713947) (lf 3522875)) (node (lf 120407194837147) (lf 35738221977629) (lf 62129454243881) (lf 3441003)) (node (lf 1384611) (lf 1663051) (lf 1990771) (lf 10201096216))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 4362477585) (lf 8265082710607389065360) (lf 3522833)) (node (lf 954862087519248530) (lf 12282290327) (lf 51133398229021) (lf 3342661)) (node (lf 8043618172539877081226) (lf 1441222253865304120) (lf 1117024664621465768) (lf 3359091)) (node (lf 127004935774343) (lf 129207314800843) (lf 13724904574675183108148) (lf 119857237147676))) (node (node (node (lf 1171471) (lf 14630469699) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 133605361344659) (lf 3195173)) (node (lf 100615985488019) (lf 136901614297241) (lf 1859683) (lf 3211609)) (node (lf 1302683) (lf 14228750536) (lf 129758144512170) (lf 3359103)) (node (lf 12416589993) (lf 14027432139) (lf 13872528070710125199416) (lf 123155906297886)))) (node (node (node (node (lf 89070240874630) (lf 15435874339) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 53331750412365) (lf 8658034753)) (node (node (lf 10035389090457605750796) (lf 133055537627226) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852171315) (lf 14094483606) (lf 3309875)) (node (lf 32437539397651) (lf 12685107355) (lf 1612345298024710182) (lf 3342691)) (node (lf 319523) (lf 5973352521) (lf 62129454063665) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 3288686607) (lf 132505178595529) (lf 3547567)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 12765570287405265141786) (lf 3350935)) (node (lf 120407060603019) (lf 12685107381) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 1482921) (lf 58829979639883) (lf 1666395641519685682) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 62125695672337) (lf 63228026200147) (lf 3277079)) (node (lf 30238247673875) (lf 35737953558569) (lf 6510338139) (lf 3162443)) (node (lf 10478164998020038606868) (lf 614467) (lf 1925227) (lf 3539315)) (node (lf 1384489) (lf 981897982156300426) (lf 136905641320629) (lf 128653330300956))) (node (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 6241820755) (lf 3326245)) (node (lf 12282224791) (lf 1116994424628740264) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 10671595673) (lf 12027628456416746422278) (lf 62129722712141) (lf 3473791)) (node (lf 8560118009301034123400) (lf 1062963875027697804) (lf 16712106216) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 62128917192783) (lf 3162371)) (node (node (lf 7674638247921714299016) (lf 128657893703776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 66526963769417) (lf 3473719)) (node (lf 50029859659795) (lf 12550824091) (lf 127558852821190) (lf 3457383)) (node (lf 1368227) (lf 5973286921) (lf 13577380161131920359472) (lf 136349106503696))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 166029477363726) (lf 132505178595473) (lf 3293449)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 14698561690) (lf 3473729)) (node (lf 120407194820747) (lf 12684992669) (lf 132506789404873) (lf 3285391)) (node (lf 3691323431) (lf 99740291179273090748661770) (lf 134706483585203) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 15033172032) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 12470512450370236071954) (lf 3522845)) (node (lf 30238650327059) (lf 66524279136281) (lf 6376087583) (lf 3359055)) (node (lf 103914386186389) (lf 630851) (lf 1630362445917470794) (lf 3252619)) (node (lf 3825606697) (lf 1679437) (lf 16712114357) (lf 10603487262))) (node (node (node (lf 5301723147) (lf 123159127523406) (lf 5301723147) (lf 5301723147)) (lf 92487031319405306755432466) (lf 5973385237) (lf 3457321)) (node (lf 48932092846103) (lf 1531963) (lf 133056612294818) (lf 3244381)) (node (lf 15100797081) (lf 113812943986823) (lf 16175177963) (lf 85771570872336)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 16712007864) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825064995) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 114912858300559) (lf 1999036)) (node (node (lf 81605370651179753903570950) (lf 133054732320846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 133603213598867) (lf 134154714497172) (lf 3408175)) (node (lf 12416393367) (lf 11584825526706189451290) (lf 1892455) (lf 3440993)) (node (lf 15100747921) (lf 127007486173319) (lf 16175177933) (lf 102264245534736))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 53331750363153) (lf 3285391)) (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 51133398278219) (lf 3440955)) (node (lf 50031738707979) (lf 35738222026781) (lf 1908841) (lf 3309929)) (node (lf 368681) (lf 14027399305) (lf 132506990739632) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 7583703085) (lf 123709085524113) (lf 3211535)) (node (lf 86321931657363) (lf 12416639127) (lf 53332555817037) (lf 3195205)) (node (lf 8043618172539944263826) (lf 12483739806) (lf 136905372803241) (lf 3482023)) (node (lf 6912532487) (lf 129207314784459) (lf 2007157) (lf 102265050841116))) (node (node (node (lf 95118293049483) (lf 16241279040) (lf 95118293049483) (lf 95118293049483)) (lf 1466419) (lf 16309248211) (lf 3490079)) (node (lf 10671562903) (lf 66524816023577) (lf 12987084341976450695248) (lf 3277139)) (node (lf 1288081172555055118) (lf 1679561) (lf 130307900334251) (lf 3187075)) (node (lf 11879653543) (lf 7315529805) (lf 66528306077753) (lf 10603749406)))) (node (node (node (node (lf 1204363) (lf 15033172003) (lf 1204363) (lf 1204363)) (lf 837764100167843978) (lf 114363102445710) (lf 25636634718)) (node (node (lf 113810124955787) (lf 126458467762266) (lf 113810124955787) (lf 113810124955787)) (lf 1482805) (lf 1720470) (lf 3522863)) (node (lf 17044376608779) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3539297)) (node (lf 123155906756752) (lf 5436416071) (lf 1080994218401956012) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 132505178595533) (lf 3449251)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 12765570287955625001034) (lf 3277117)) (node (lf 102814874558611) (lf 35738221912093) (lf 66527500755017) (lf 3457387)) (node (lf 1417379) (lf 50033081294923) (lf 63228563054643) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 7583834161) (lf 8855378520966094717072) (lf 3277077)) (node (lf 954862087519273109) (lf 828762948696850582) (lf 53332555767837) (lf 3162439)) (node (lf 1286173) (lf 1441222253865304112) (lf 1080992019110232232) (lf 3391859)) (node (lf 127005875298439) (lf 120410416439435) (lf 13724918087123332661300) (lf 123155772080156))) (node (node (node (lf 17043571204107) (lf 15033172035) (lf 17043571204107) (lf 17043571204107)) (lf 63225475784723) (lf 1089990970819895442) (lf 3227941)) (node (lf 10671546515) (lf 136901614280857) (lf 63229100089443) (lf 3359067)) (node (lf 1302679) (lf 1630279) (lf 129758144315562) (lf 3383707)) (node (lf 15637815465) (lf 15906480331) (lf 13872528070710125068344) (lf 10604027934)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 62127843434573) (lf 8657969249)) (node (node (lf 10035389090457605750792) (lf 136354072559706) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4094107701) (lf 66526963769429) (lf 3359031)) (node (lf 32437539397643) (lf 103916399648939) (lf 128108608643271) (lf 3359079)) (node (lf 352291) (lf 7047094345) (lf 13577380161132188991568) (lf 128652524994576))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288653839) (lf 114912858284177) (lf 3383707)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 30239992635415) (lf 120410684874907) (lf 3375425)) (node (lf 120409073885339) (lf 12685107373) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 1482925) (lf 50033081278475) (lf 1666395090623021106) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 548928) (lf 10403045515) (lf 10403045515)) (lf 35737416572945) (lf 63227623530515) (lf 3522841)) (node (lf 17044108140551) (lf 35737953558553) (lf 6510338127) (lf 3244363)) (node (lf 10478164998020038606860) (lf 680003) (lf 59930565173323) (lf 3277173)) (node (lf 3288670247) (lf 1053955576194228362) (lf 16443662549) (lf 131951865233436))) (node (node (node (lf 5301739535) (lf 16241279043) (lf 5301739535) (lf 5301739535)) (lf 63225878437907) (lf 7852433491) (lf 3162407)) (node (lf 12282159239) (lf 1116994424628740248) (lf 133606435250403) (lf 3490139)) (node (lf 10671595665) (lf 12027736542807803314182) (lf 62129722712109) (lf 3506559)) (node (lf 1400875) (lf 1695823) (lf 136905574121656) (lf 133051511095326)))) (node (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 53331750412305) (lf 3187075)) (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 53332287234073) (lf 3506487)) (node (lf 32437673615371) (lf 846779546229620890) (lf 127558852821158) (lf 3506535)) (node (lf 1400995) (lf 14027399367) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 166029477330958) (lf 132506252353741) (lf 3178765)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 14698496154) (lf 3506497)) (node (lf 120409073901723) (lf 851282596235411612) (lf 132506789404841) (lf 3375473)) (node (lf 6912548903) (lf 99740291233316286277107722) (lf 134156727894226) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 827456) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 14698586323) (lf 3359007)) (node (lf 30238650327047) (lf 35737953542169) (lf 6375989279) (lf 3457359)) (node (lf 846763051944411276) (lf 630857) (lf 1630362445917470762) (lf 3375481)) (node (lf 7046832169) (lf 5436448843) (lf 16443416757) (lf 10940039198))) (node (node (node (lf 2080497671) (lf 13825253454) (lf 2080497671) (lf 2080497671)) (lf 133602945179827) (lf 7852499029) (lf 3162411)) (node (lf 48932092846101) (lf 33539064487979) (lf 827491) (lf 3293533)) (node (lf 15100797073) (lf 15503794375) (lf 132507057873101) (lf 86871082516496)) (node (lf 3959775243) (lf 12322848423588720623630) (lf 136905574121656) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 13825761358) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 114363102478534) (lf 1933500)) (node (node (lf 113809185431691) (lf 136353267253326) (lf 113809185431691) (lf 113809185431691)) (lf 6863008549520194945170) (lf 14161600663) (lf 3440943)) (node (lf 828746454143238280) (lf 1414163272303001642) (lf 57731273482279) (lf 3473761)) (node (lf 86871888822416) (lf 15503777927) (lf 16175177901) (lf 9664200720))) (node (node (node (lf 11208302727) (lf 102266795671606) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 62128917192721) (lf 3293443)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 51133398278171) (lf 3473723)) (node (lf 87421711769747) (lf 33539064504349) (lf 66528037642343) (lf 3342697)) (node (lf 434221) (lf 15638012041) (lf 132506990543024) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 123157785346106) (lf 1812062219) (lf 1812062219)) (lf 4362477609) (lf 132505178546321) (lf 3375377)) (node (lf 117108525703317) (lf 101717107859607) (lf 53332555816989) (lf 3227973)) (node (lf 8043618172539944263818) (lf 35738222010417) (lf 132506789159081) (lf 3506545)) (node (lf 88859811120682653817520134) (lf 120410282221707) (lf 66528306159701) (lf 10469507100))) (node (node (node (lf 95118293082253) (lf 16643981376) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 14698569875) (lf 3522847)) (node (lf 10268893319) (lf 136901614297269) (lf 12987084341976450662480) (lf 3293523)) (node (lf 1288081172555022350) (lf 1745097) (lf 130307900137643) (lf 3219847)) (node (lf 12416524455) (lf 5436448781) (lf 66527500640313) (lf 113260301500446)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (lf 1053936882281627786) (lf 113813011087502) (lf 8658034801)) (node (node (lf 711647915559436422) (lf 128657491050586) (lf 711647915559436422) (lf 711647915559436422)) (lf 3825639475) (lf 14094483606) (lf 3162419)) (node (lf 32437673631771) (lf 12685107379) (lf 1612345848116297766) (lf 3162467)) (node (lf 123155772539024) (lf 5973286983) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 119858981978166) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 114912858316945) (lf 3482023)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 31339772796967) (lf 12765570287955625000986) (lf 3309885)) (node (lf 120407060603027) (lf 11658617006051033448476) (lf 66527500754985) (lf 3506539)) (node (lf 1482915) (lf 58829174317131) (lf 1666395641519816786) (lf 119856968712216))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 7583703057) (lf 8855446076609772716176) (lf 3162391)) (node (lf 1237015) (lf 1515577) (lf 53332555702301) (lf 3211591)) (node (lf 51129237069837) (lf 1441222253865271344) (lf 1117020816129196200) (lf 3424627)) (node (lf 819747502366670982) (lf 129206509461643) (lf 16712114419) (lf 10469810204))) (node (node (node (lf 1140973575) (lf 15435874371) (lf 1140973575) (lf 1140973575)) (lf 32439284424723) (lf 1744981) (lf 3260709)) (node (lf 12282159251) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1302671) (lf 56630151028807) (lf 129207784521898) (lf 3408255)) (node (lf 15637881001) (lf 15906513101) (lf 13872528070709319761976) (lf 126454441230366)))) (node (node (node (node (lf 2617319431) (lf 15704342563) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 53331750412361) (lf 8657969217)) (node (node (lf 9731956873) (lf 15033213024) (lf 9731956873) (lf 9731956873)) (lf 3825639445) (lf 53332287332377) (lf 3408183)) (node (lf 50031738724379) (lf 103916399583387) (lf 128108608413863) (lf 3408231)) (node (lf 417827) (lf 5436416009) (lf 13577380161132188991536) (lf 131951059927056))) (node (node (node (lf 22541666230281) (lf 128655075131446) (lf 22541666230281) (lf 22541666230281)) (lf 2886000655) (lf 132506252353743) (lf 3211529)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 14698561738) (lf 3408193)) (node (lf 120407194820755) (lf 12685107357) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 98967590600866) (lf 58829979607051) (lf 134706483716307) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 13825065024) (lf 11476787339) (lf 11476787339)) (lf 62126769446953) (lf 63228026183699) (lf 3375389)) (node (lf 30238650343447) (lf 66524816023607) (lf 6510338079) (lf 3293515)) (node (lf 10478164998020038557708) (lf 811075) (lf 59930564976683) (lf 3309941)) (node (lf 3825541159) (lf 1053962173263995018) (lf 16443662517) (lf 133051376877596))) (node (node (node (lf 2080497675) (lf 16643981379) (lf 2080497675) (lf 2080497675)) (lf 92484965266054652776169490) (lf 6241853525) (lf 3211559)) (node (lf 6715326495144419672198) (lf 1116994424628641944) (lf 128658297348258) (lf 3539291)) (node (lf 15100797085) (lf 13893181639) (lf 13429720636300764741676) (lf 3539327)) (node (lf 3959791659) (lf 44535523139599) (lf 16712106168) (lf 136350046027806)))) (node (node (node (node (lf 2617434119) (lf 16241279011) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 62127843434513) (lf 3195139)) (node (node (lf 1812111379) (lf 133055940280416) (lf 1812111379) (lf 1812111379)) (lf 12685058227) (lf 66526963769369) (lf 3522871)) (node (lf 50029859659787) (lf 1548349) (lf 1044962122311188646) (lf 3539303)) (node (lf 1466531) (lf 15638012103) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 110511187435657) (lf 12482773050) (lf 110511187435657) (lf 110511187435657)) (lf 166029074677774) (lf 123709085556881) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 136355683172466) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 120410617757850) (lf 3522881)) (node (lf 120409073868947) (lf 1532087) (lf 136904835915977) (lf 3408241)) (node (lf 56628540153895) (lf 120410416455883) (lf 134156727894194) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 15435874368) (lf 13624500363) (lf 13624500363)) (lf 97318323159184) (lf 16309199059) (lf 3408159)) (node (lf 10256524826167014998022) (lf 66524816023605) (lf 1843297) (lf 3490127)) (node (lf 1302559) (lf 827469) (lf 1630362445917274154) (lf 3424633)) (node (lf 7046897705) (lf 6241755211) (lf 1117027414004367540) (lf 100066161770526))) (node (node (node (lf 43432789794823) (lf 126457662455886) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 6241820693) (lf 3244331)) (node (lf 10330573028832560988180) (lf 33539064487963) (lf 860261) (lf 3342685)) (node (lf 10537345169) (lf 13490512007) (lf 132507057873069) (lf 9663963152)) (node (lf 7181131819) (lf 12322848423588720590862) (lf 16443613373) (lf 12483584058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15da460c4650911 0x9343c348c38a02 0x13541fd48c5849e 0xd5c28648c78836) (w 0x66428748c986a2 0xe7420548cb8326 0xdb424448cd881e 0x2346462859a919f)) (q (w 0x1c52469c0710475 0x1db432e48d58eda 0x1a1a46bc6b50cbb 0x236e38c88d98ec2) (w 0x237644c85271141 0x1ad246fc49f0f69 0x235c1a648e18eda 0x227424f87b891c7))) (q (q (w 0x4840b148e5917a 0x1fdc42984d311cf 0x15c04748e9912a 0x23b6217840a91d7) (w 0x2262477c6330d7d 0x1af246fc8b311be 0x23c6332834f0c62 0x1ae4479c7610ebd)) (q (w 0x23de12c834e91eb 0x146a47cc121108d 0x1db434148fb89ea 0x1d7c3b0870491fb) (w 0x139a3afc4e70e0b 0x149c2f448ff89ae 0x240e32e87029203 0x1832482c8ff02ce)))) (q (q (q (w 0x199431889078eea 0x1832485c1671213 0x1d74486c6350ed6 0x1c0c3b6876a921f) (w 0x244e27389118c1a 0x1e4a48ac76d0d41 0x1df248bc8af084e 0x19c248cc7f3084e)) (q (w 0x246e0d486c90e02 0x243c2f6491d86c6 0x2486317871a923f 0x243c48049238a26) (w 0x238647086829203 0x1542492c3cb096d 0x119425b492783d2 0x24ae014840c9253))) (q (q (w 0xe0c1b583c30025 0x1db439e492d86ee 0x18342cd876b125f 0x10d41b5476b8a4e) (w 0xf0c1b54931885e 0x199e31986669267 0x18343bb812102ca 0x24de3ad8734926b)) (q (w 0x24e60d485770cda 0xd8c2bb89370d8d 0x192638586488aef 0x70c11c49378e8e) (w 0x24f647e873c9277 0x1f5249fc24d069d 0x198a4a0c891098e 0x1f524a1c6890e8a))))) (q (q (q (q (w 0xc943e54945864a 0x109c27349478696 0x252e07384909293 0x12f24a6c12102c9) (w 0x149c468494f80aa 0x134c26b87e891a3 0x222426d87ea92a3 0x7fc11d495192a2)) (q (w 0x166a4aac7e112a7 0xd3c27389578bce 0x256635a87030e7a 0x256e0cf82850025) (w 0x1a3a4aec3811119 0x9e4334868f8eca 0xb5c15b495f8352 0x924298859692c3))) (q (q (w 0x25961ce849092c7 0xdaa38ac92f0e29 0xe741c4892f885a 0x25a64a1816492cf) (w 0xa1a4b5c0d702cd 0x8a4301496d853a 0x245435a496f844e 0x25ce2bd85a292e3)) (q (w 0x25d631786890479 0x15a24bbc1670cc6 0xcdc41f49798af6 0x25f6385870892f7) (w 0x1d1436e497f8d7a 0x260e30c87e29303 0x18643d849858fd6 0x1c2c36f49878f52)))) (q (q (q (w 0x18b631686988dbf 0x4a481c90309c9 0x1bb24c4c12f0266 0x1da435146ed8eda) (w 0x211a4c6c65f1317 0x21624c7c83f0c32 0x4a4c8c8890c32 0x200c009480b9016)) (q (w 0x265640780129327 0x19ba3ffc7ff0025 0x30c0d4864d0e76 0x19361c084068187) (w 0x215a3b8c7710c19 0xefc25e4997879a 0x266e4bf834c9333 0x1aea4cec62f0d11))) (q (q (w 0xb3c15d497592ea 0x51c0068144933f 0x51e02e84b6828b 0x215c4d0c42b06d5) (w 0x4dc09d80129347 0x1a563b68694934b 0x1ad24d3c8f50bd9 0x26ae15d89a98d2a)) (q (w 0xaec4d6c6310d39 0x18b433049af8cca 0x166c31987489363 0xaf235fc6bf1367) (w 0x1ad24d6c665135a 0x26de1a689b5921a 0x1dca3fdc7fb0025 0x1a2630686890e8a)))))) (q (q (q (q (q (w 0x18cc34649b9847a 0x18c631886649377 0x1ad431a86a10611 0x216c16b88a08d43) (w 0x1a424dfc831137b 0x1896337827b0c4a 0x19ca4e0c6c306c5 0x246a315c1a90c56)) (q (w 0x12f2339c363052e 0x173c2fb491b879a 0x271648884e49387 0x168a4e3c4670919) (w 0x173c2df49c98b0a 0x273627a856a9397 0x1bba36dc76d0db5 0x184c3fb49cf8ed2))) (q (q (w 0x10f427449d18fc6 0x274e2ec854306d6 0x10324eac5f70bf6 0x173c2f949d786ee) (w 0x183c30b886693b3 0x27764c0866293b7 0x16142d349df87fe 0x216c308886693c3)) (q (w 0x186430988a093c7 0x38c08349e393c6 0x1a6646c869893cb 0x10342038059011d) (w 0x279e1e684b691b3 0x27a642583250fa1 0x27ae3eb832510a1 0x27b63fb84db1129)))) (q (q (q (w 0x221a4f7c5270a21 0x59a4f8c7f709ba 0x201c00948f191e2 0x226426b87ee900f) (w 0x27d627687f093e7 0x13b444d49f78fea 0x27dc26b889f13f3 0x203c26b87dc93f7)) (q (w 0x1f340888888901f 0x27fe4b385a893fb 0x1232500c33b02b9 0x66c0e84a0388c2) (w 0x7940f485a883a3 0x16941d1854e940b 0x1c2c3ba4a078b4e 0x18bc3a146658cca))) (q (q (w 0x89c117856c8eeb 0xd9c1b4844e9413 0x282e0ff830a889f 0xbd617b81b305e9) (w 0xd3a17bc24b069d 0x2836305824b12ea 0x1a94507c7610e9d 0x1d2e3b6874a8d4b)) (q (w 0xbca3b6c5710b49 0x97a179c1b1036a 0x70c446425f83d6 0x70c5064a11905e) (w 0x1d343b48696941b 0x28561c1840e9427 0x285e07880ed0025 0xd2a50cc4110819))))) (q (q (q (q (w 0x136444446a18d42 0x1d9430d4a1b90f6 0x6a40028669143b 0x28860fc8201143f) (w 0x1d32511c49f0bd9 0x7fc11f4a258ed2 0x1d343b48716944f 0x22e416b88608e2f)) (q (w 0x8ec470834c8e9b 0x187430d80049453 0x1a8c3b486848c37 0xb5416b87bc8c3b) (w 0x28b64b8830a9457 0x2212517c1ff10a5 0x20b2518c89f09aa 0x221a519c83109aa))) (q (q (w 0x12ea51ac8a109aa 0x135443c4a37827a 0xdaa50dca1b09a6 0x18cc3554a398866) (w 0x1aae16d8a228c67 0x13e2511c1c30a25 0x18bc34d44f98342 0x16c02e856e9477)) (q (w 0x28fe1e5840e947b 0xd3a520ca130b65 0x93c2cd4a4385ae 0x291e3058a45884e) (w 0x1aea524c57b0ad5 0x135c3f3462f8c5e 0x13743f54a4b89aa 0xf2c525ca4b10f6)))) (q (q (q (w 0x17143004a4d92a2 0x182c19286a0949f 0x18be31787428d43 0x1714528c31f0c09) (w 0x29562bd860094a7 0x1ec2350c2710d41 0x1f8a52bc79f09ae 0x135c3ef4a5985ae)) (q (w 0x9c42da4a5b9062 0x297e2f185ae94bb 0xae2407c80f0025 0x18124d4c34b1352) (w 0x15c45274a618546 0x17143024a638b5e 0x299e09f84ba94cb 0x29a644d84d70fe1))) (q (q (w 0x1a9c396c7450e59 0x181c154860094d7 0x1c6e51d871a94db 0x157a51dc2710611) (w 0x29ac1854a6f83fe 0x1802538c1ff0abe 0x1da43944a738ae2 0x265426a88068e53)) (q (w 0xc2c535855c94eb 0x29de219840c94d7 0x181a53cc4ed0ac1 0x29f618f8a7b8ae2) (w 0x1d3e3a787610e55 0xc1a53fc5af0ab6 0x14ec2d14a818c66 0x291c49e823a9507))))))) (q (q (q (q (q (q (w 0x134c423493d849e 0x134c4464a47908a 0x134c4474a859132 0x135443f4a879136) (w 0x135442b4a899132 0x28d651a89bd05ae 0x13a2369c7650da5 0xf2c2604a8b886e)) (q (w 0x23de30588f6951b 0x1e5a547c5d90c09 0x17ca548c24d0496 0x23442cd88670a4a) (w 0x26964d284bc9527 0x124254ac2db10cd 0x100c2484a9786ee 0x1d8438c4a9989d2))) (q (q (w 0x8e446d85108e33 0x236e1c0840e8ec3 0x268e42b84311345 0x101a54dc0550815) (w 0x2cc2464a9d86ee 0x119c09b84ba953f 0x215c4d1840c9543 0x13544cb88589547)) (q (w 0x7b42a7499789a6 0x5122a7c5a30b4e 0x2162552c3bf02d6 0xf041e2885709b2) (w 0x2aa625a848c954f 0x216a555c05d07a6 0x2ab642c84d31532 0x2a9e5538aab0796)))) (q (q (q (w 0x1f8a555c22b0679 0x2a9442b84dd02d6 0x2a9455483d6954b 0x124a552caa700ba) (w 0x12d44c48aa98706 0x5dc3f149899006 0x216426984db10b6 0x1f8c26e8856955f)) (q (w 0x2626557812b1312 0xf6426e813d0fc5 0x264a1ecc05d10ae 0x12d409f8aaf9552) (w 0xd043f14ab180ba 0xf64558885909b6 0xf665538989154a 0x12441f5839d06d5))) (q (q (w 0x2a9622e898989d2 0x136442d88590976 0x1242553c3d909aa 0x200c22e8467125a) (w 0x2a9c42b83d90976 0xaec34c823887b3 0x215c1ec8aac8d33 0x15bc43043d9954e)) (q (w 0x2a9e0b584bc925b 0x12da556c1ff107d 0xd0c4144ab18176 0x98c0d882609567) (w 0x23143058a9284c3 0x7d40ff892c84c7 0x70c31a86830472 0x20fc46288290e7a))))) (q (q (q (q (w 0x13e41a0834304c6 0x123442f845f0902 0x268c20883d90702 0x10dc43184390922) (w 0x2162131c4e910ae 0xf6413184d9154e 0x268c22e848c84c7 0x1f8c26d84dd10b2)) (q (w 0x2692131c4e904c6 0x200c26b87e30706 0x215c269885907b2 0x98c248885b09aa) (w 0x234243840e84c7 0x1f8c4018a17132e 0x216c26a885709ae 0x265c09d84c104c6))) (q (q (w 0x216c26b87e3142e 0x2182046c2631006 0x1f8a1ecc85f09da 0x215c26e863582da) (w 0x264c01884888d07 0x100c24449978166 0x98c4cb84ba934b 0x2a4c0a384ba9527)) (q (w 0x215c4d184089527 0x4ec02a87e309ba 0x298c2ad49a380ba 0x12f41e68682956b) (w 0x98c243808d1346 0x2a8a341ca9308ba 0x264c3f1802909ba 0x2dc22e8683142e)))) (q (q (q (w 0x200c0468a93090e 0x136c31a408d84c6 0x1c6c15d426384c6 0x2162341c5110c6b) (w 0x17ca046c08d04c6 0x14942fd42638b8a 0xbc24d1c2cf1007 0x7bc2a64a17853a)) (q (w 0x1442549c5f30bee 0x1c56305859b0e2a 0x2682551c72d0abd 0x267411d49a18862) (w 0x1a364d9868c956f 0x16623d1c7a30025 0x287436149b38e7a 0x287a361c363000a))) (q (q (w 0x225250ec26704de 0x4a55cc88709b2 0x110c1b541ab8356 0x20bc26c882c9577) (w 0x1eb426c87ae957b 0x2b0627585be957f 0x226a561c31f0c0d 0x138a562c88109aa)) (q (w 0x1d1a4cdc6191336 0x119424647478e16 0x2b261e284bc958f 0x101a565c4630975) (w 0x7bc2fb4acd8796 0x1c43c14acf8be6 0x189631281a895a3 0x197a28cc51909f1)))))) (q (q (q (q (q (w 0x24442714ad38ed2 0x2b564e7876e9223 0x1b0a56bc60d095a 0x14821dac3ad076a) (w 0xc2a56cc3a3073a 0x8bc300498d931a 0x1741ea4adb8c0a 0x59a56ec4bb096e)) (q (w 0x177a56fc2b91362 0xd2a570c2a30b76 0x11324d3c613134e 0xda41b384e90306) (w 0x158418185b495c7 0x14942e285e895cb 0x2ba629c85a895cf 0x1832377cad30ddd))) (q (q (w 0x2b4e3a287738ee6 0x904575c5250b51 0x2bb6172834f0bde 0x12c255dc43d1575) (w 0x58a577c3b30222 0x1d7c2f74af1821e 0xf4a3afc527093e 0x124a579c36b08ba)) (q (w 0x17454d4af58702 0x183433281649537 0x18a435986d88ccb 0x15a236cc0050776) (w 0x2be61e08af78b02 0x58a384c7470e11 0x26c415c47479212 0x26c620d85949213)))) (q (q (q (w 0x2bee0e4853d0a39 0x74257ec41709cd 0x4843a34aff83ca 0x1dbe3b7860c9603) (w 0x1232365c6cb06c5 0x10442744b038592 0x2c1e2ce85f2960b 0x12223a1cad30e85)) (q (w 0x18cc3bb4b098712 0x1dba585c60d061a 0x1b0434f47698ed2 0x183415c87770d3f) (w 0x2c3e0c2808e961b 0xc624480310919 0x2c46205802d080d 0x2aa41c18029081d))) (q (q (w 0x2c260188b089627 0x166258ac41b09c9 0x4845854b178836 0x2c6e2c0836a9633) (w 0x143258ec3ef09d1 0x79c2fd4b1f8a4e 0x16fa590c5410a3a 0x72428e42bf857e)) (q (w 0x1b1c1b14b238a82 0x2c961c285228d8f 0x249e28d89270a45 0xc2c351c7690d45) (w 0x2c9e29c85f28ed3 0x12da594c5cf0c01 0x4841864b2b878a 0x2cbe1b6848e965b))))) (q (q (q (q (w 0x12c2598c1e90a99 0x1b241b14b338242 0x243e48785ee8d93 0x17a259ac21f0aed) (w 0x1c2c37a4b378e0a 0x1b7656986dc8deb 0xc22063c0c70909 0x17c1e946a38d46)) (q (w 0x1802569c56b0ad2 0x2b542574b398baa 0xe042444ad58c1a 0x2cf629c85a29677) (w 0xd3a59fc07302c9 0x277c0b24b4185aa 0x68427b49df80e6 0xa2e0cf828a89ef))) (q (q (w 0x13ea0e7c19b039d 0x67c14444fb8342 0x8360ce820c8513 0xa1a107c19d041d) (w 0x67c4b64287833e 0x14ce27f853292db 0x23fa2e5c5030b95 0xd441ba48ff8c32)) (q (w 0xef61a983bc86eb 0xee21ddc3530775 0x65410243b986a6 0x14d627f8534840b) (w 0x173229bc4ff0a6d 0x65c13d45cd8a06 0x9e60cb827884f7 0x15e213bc19704ed)))) (q (q (q (w 0xd5422c45798a02 0x116e1aa845a88b3 0xdca0e3c193038d 0x664278437386a2) (w 0x13be0cc84ee89e3 0x25aa279c19909e5 0x38c501496b89ae 0x28060348a009407)) (q (w 0x239a355c6110d55 0x18544a448e789b6 0x258e30789629293 0x257a5a1c4d71299) (w 0xd4c36c495f832e 0x28860ca8a208db3 0x277a1dac3530769 0x18443af49df89ba))) (q (q (w 0x256630989588ebf 0x12313c6270009 0x187c00246298c52 0x188631080048c3f) (w 0x6a2002c6230009 0x19ac0d446238cd2 0x19ae33681a88cd3 0x6a2336c66f0351)) (q (w 0x19ec0f141a98ce2 0xd8e362836283c7 0x78a306c7770c19 0x1c2c32c41e38e8a) (w 0x192e360864a8cb3 0x196a32ac6c10ca9 0x1d94387465b8d82 0x19c63b286cc8cdf)))))))) (q (q (q (q (q (q (q (w 0x193a321c7650c85 0x1d9433a464f8eca 0x19ee3b2867c8ceb 0x19a230fc7670c3d) (w 0x1d9c1b146698ece 0x18e63ad863886c7 0x19aa310c75b0c41 0x1d6c363466b8eb6)) (q (w 0x1639d80048cfb 0x18ea336c73b0cd9 0x1c0436b463b8e02 0x1b1638086e68d83) (w 0x189a363c7010df9 0x1c0436446278e02 0x190635986408d93 0x18a2358c6b30d61))) (q (q (w 0x66c00946298d66 0x6be0d780128337 0x4a0d0c1a10025 0x67400941918322) (w 0x67e0cf8012833b 0x4a0d6c1ad0025 0x1f7400946b39022 0x1b5e40a80128d9b)) (q (w 0x4a373c8210025 0x209400946fd903a 0x1c2e40c80128e03 0x6da009c7810025) (w 0x3c0db400b8016 0x4600881b6801f 0x13ba0dbc35709e1 0xd5c27944ef86ae)))) (q (q (q (w 0x6de27e81b689e3 0x13c2277c4fd09dd 0x120457044f189fa 0x1c3e30788d089e7) (w 0x13a239dc4810c01 0xb044b6474587d6 0x1d961a385ea8eb7 0x1d9e007800b033d)) (q (w 0xd2a3bbc42b09d1 0xecc56b4781864a 0x20462c286008fbb 0x247240ac5850a9d) (w 0x166240cc52d0a5e 0x189c349481d8c5e 0x20961e384bc9043 0x2346192810f0611))) (q (q (w 0x170a56bc5cf0b79 0x592570c5bf0902 0x2d1e2008b4593ba 0x1034203805907ad) (w 0x1814117858c9693 0x5ac25d4b4b8c02 0x2d3e22f8b3a969b 0x16625a8c8c50b31)) (q (w 0x26d41a74b538eea 0x2d5e314871296ab 0xd3236ec6dd07f9 0x23d42f7481d903a) (w 0x2d141fe4b59869e 0x2b025a2c073083e 0x114425d4ac184ca 0xfac25b4b5b8212))))) (q (q (q (q (w 0x2d7e1c3849296bb 0xd2a5b0c4570769 0x26d41a54b6391de 0x2d9e4c0840096cb) (w 0xc7c5b4c4810c09 0xcdc3024b6b891a 0x2dbe067849096db 0x19925b8c5c50b5d)) (q (w 0x1c8c299466580e6 0x2d5c27746698cd2 0x2dd609e84bc96e7 0x17da5bbc16d0921) (w 0x17645a54b79858a 0x2df608484bc96f7 0x17643004b7f8756 0x2e0e1d584b69703))) (q (q (w 0xd3a5c2c4510919 0xaa430346bf8d7e 0x2e2615485de970f 0x124a378ca0f0de1) (w 0x2e243034b8b805a 0x2e361f78b898c02 0x15e25c7c6cf06e9 0xdd25c8c55b0432)) (q (w 0x13b42ad4b93803a 0x2e5e072848c972b 0x31e2ea845f018d 0x12225ccc62b0e71) (w 0x2dc2364b9b88a2 0x146a5cec4910912 0x2e861be8b9f8a76 0x12325d1c07f0c51)))) (q (q (q (w 0xdf428d4ba582da 0xe7c1ce85a2974f 0x169c1d185a49753 0x2eb607284909757) (w 0x2e4e1fe8b9307f5 0x172a5d7c4f50ad1 0x16f214cc5ef0532 0x7242904bb188be)) (q (w 0x2ec62ea8bb08393 0x124214cc2990bd1 0x175c2df45e981d2 0x15ec2c28adc9767) (w 0xf8c1ef83fa976b 0x2ee61f683d4976f 0x13425ddc2b104ed 0x146a37dc67d0df6))) (q (q (w 0x106c4894bbd89d6 0x16bc0568458977f 0xf142b440ad8b62 0x106c2734bc18afa) (w 0x2d7e07a8b5e9787 0x2cd25e2cba106d5 0x149c2ca859b07d2 0x2f1e1b68490966b)) (q (w 0x2f261f483df0ab5 0x14825e5c62b0e4d 0xdf429d848d0596 0x2f3e113820c979b) (w 0x5045e8c3d10979 0x148c1cf851c97a7 0x2f5e189860697ab 0x12424cdc3251335)))))) (q (q (q (q (q (w 0xdfc1b54bd9870e 0x15ec5d4848897b7 0x175c13f85be97bb 0x2f8635a834e97bf) (w 0x2f8e1b3839d1739 0x2f961b3837d1739 0x16ca5f3c0cf1709 0xeac25e4be988a2)) (q (w 0x2fb658e8b8897d7 0x2fbe1b485851711 0x2fc648f8a530695 0x2fce30688ef05ca) (w 0x17d25fac2cf0695 0x3c45ec4bf78b8a 0x2fee0f585fa97f3 0x73a5fec2750b65))) (q (q (w 0xeac55a4bff8066 0x2ad625d84bd08a2 0x2ffe28e8bff0a35 0x2ffa600c37d0921) (w 0x147459085fb0586 0x300e2be85688587 0x146a602c54306d5 0x14fc5d34c078a7e)) (q (w 0x302607a8bd8974f 0x181a605c57d0b45 0x59a504c5831412 0x12ea606c09501f2) (w 0x120456e412f825e 0x304629c82c2981f 0x304e2ed82e70be9 0x181a57bc3c515ed)))) (q (q (q (w 0x305e2c18c15866a 0x30662ed83330c09 0x306e564858117ad 0x30763b88a0f0b5d) (w 0x146a60fc07311e1 0xb9c2fb4c218a4a 0x160c19d86069847 0x309e17485fa984b)) (q (w 0x2fec2d24c298a82 0x30ae2bd8bfb8a8a 0x2e72616cabb12e5 0x114c5b04c2f86da) (w 0x302e55d8c0a96c3 0x169a618ca0f0ee1 0x174c6114c338822 0x30d65908bfe9847))) (q (q (w 0x180a61bc46b0b85 0x35c0b14c398ae2 0x30f61f684b69877 0x2ca261fc5870c05) (w 0x118c620c36b0b0a 0x31162be836a9887 0xdaa623c3810a35 0x8a41064c498782)) (q (w 0xdb4276850c9897 0xe0c4958490989b 0x313e2ec8a929257 0xd9c6274c5186d6) (w 0x314e043840e989f 0x16bc2da82930b99 0x31562ec836a8527 0x30d62fd82eb1869))))) (q (q (q (q (w 0xdaa5bdcb7b06d5 0x16045c44c579702 0x120452a4c5986d6 0xd9c1bb8b9c98b7) (w 0x317e02b840a98bb 0x300a630c3cf0ade 0x117459d4c038782 0x31961b186ce98c7)) (q (w 0x319e12882570c55 0x31a629781bf0a1d 0x102a635c28f12bd 0xf3c2054c6d8756) (w 0x11a4077848c98df 0x23b61e088ec98e3 0x28e2639c3c1080d 0x10cc54e4a39885a))) (q (q (w 0x31d60f585a8953b 0x31de2d3822b0c05 0xa1a63cc3771691 0x2ec41b54c7b853e) (w 0x31fe348827698fb 0x2862640c6c90ead 0x7345924c8386da 0x32160e68520964b)) (q (w 0x2cea097c46b025d 0x11ae1c08491016e 0x2bd2643c4811675 0x139a644c0bb0166) (w 0x17142d94b37966e 0x150417785fa9917 0x301e1bc8c06991b 0x17d2647c3ef06d5)))) (q (q (q (w 0x1632648c54105d2 0x164c1a74c9386d2 0x23cc35a84e70bde 0x241c3b8890d12fa) (w 0x1c26384859a992b 0x166a64bc37b0819 0x26842744c998a4e 0x1a3e347827a9937)) (q (w 0x181264ec5db0bed 0x176c2fe4c9f8bb6 0x328e06b8ade9943 0x1764652c59d0c01) (w 0x1b7c3974ca79576 0x176465385f29953 0x1a7c15d4ca79576 0x32b638484e69957))) (q (q (w 0x66a657c117095d 0x1242658c02f016e 0x19ec1024cb38706 0x2840614cb58c46) (w 0x87407e847b052e 0x5540a984af03b6 0x196c376834b069a 0xc94386870311de)) (q (w 0xf9c23d86728143 0x5540a981db043a 0x3f648689588187 0x20c20aac325136d) (w 0xb9441e421d82fa 0x11ee192834c87cf 0x20ba32dc4f50add 0x238411d46738766))))))) (q (q (q (q (q (q (w 0x46408e86288ddb 0x90c1238622996f 0x46c08f86269973 0x32f61f285789977) (w 0xd2a4cdc4c71335 0x278265fc32105ba 0x91c0d449e18882 0x3c3fd4cc18486)) (q (w 0x181a661c00b0022 0xfbc2b64cc5866e 0x1462664c36b198f 0x2ac425e45198b56) (w 0x332e19c86049563 0xf5a619c5711865 0x320414c4ccd87d6 0x320630c89068533))) (q (q (w 0x2d66126852716b1 0x333e115822d0c0d 0x169a668c3af0abd 0x136c0b24cd38456) (w 0x119c54f4cd58222 0x1fcc0fa893c99af 0x149421683ef0ada 0x14843be836b09f6)) (q (w 0x119422e89650a46 0x2c4c014802b0112 0x103c0358055101e 0x292c644864d0702) (w 0x323a015c4d712a2 0x24f6566856912ca 0x8f40e1833f14b5 0x10b43f9824f12aa)))) (q (q (q (w 0x1ac044836b0efa 0x27cc588840f12ca 0x119427c893d14d2 0xe0c554845d0056) (w 0x2c4e525895109ae 0x32263a98a4f0b5d 0x13e44dd893d13f6 0xfbc0158b1313e6)) (q (w 0x2c444b2836b097a 0x1144232845d0fea 0x254452583831552 0xc7c1854b138fd6) (w 0x322664486070c66 0xdac66cc45d096d 0x292c4d2895119b7 0x10d44a8836b08ba))) (q (q (w 0x203a217ca4b085e 0x12dc4a84cdd8166 0x18145078b7099bf 0x29ac2ae831f0e56) (w 0xfcc3f0857103fe 0x29ae22881090282 0x10bc52580870815 0xe0c044840896e3)) (q (w 0x25442338cde99c3 0x337c5b8880e99bf 0x2dc62178a4b19c2 0x337e1c180890819) (w 0x10bc66f8cd7101d 0x292c4a88b71079a 0x337c40784670976 0x292c5b883cd085e))))) (q (q (q (q (w 0x3d4407442f92a2 0x289455a4b7181de 0x1c5c2d74ce18e52 0x2c4e0148b128e2f) (w 0x203c1b583ef18c1 0x292c2b4838306ee 0x15c4074ce3949a 0x338c49e840f0052)) (q (w 0x119422e84f90ade 0x292c526892508ce 0x253c407493d92a2 0x292c2078b13129f) (w 0x1b52672c95108ce 0x15c42cc46d58cd6 0x16bc50982ba99cf 0x17cc2fd85c5059e))) (q (q (w 0x29ac1f78c889427 0x7fc028810908a2 0x29a425e81410fc2 0x24f423289fb0fea) (w 0x119c1c1880f0a0a 0x292c672837706d6 0x232028c95108ba 0x15c4303831f069a)) (q (w 0x182c213824f0b32 0x1fcc219892a94d7 0x338435b873f14d6 0xf3425a836b101e) (w 0x1fd44fd8051077e 0x292c233846508ba 0x2544217877d0fd6 0x146282893d14d2)))) (q (q (q (w 0x12241c18cdd0919 0x254452589e70976 0x339a028c0510d6f 0x13ec47e856d0e7a) (w 0x1fcc623824f047a 0x2b6454e83a30372 0x2664407836b00ae 0xac589841100d6)) (q (w 0x1fac305864d081e 0x1fbc1c0842f0efa 0x11942338a4b00a2 0xae4a886b708ba) (w 0x13ec1b58cb117a9 0xac52683bf079a 0x1adc232845d0922 0x1443f7838112a2))) (q (q (w 0x32c4248402b9496 0x1c6c28940518912 0x26ec11d442f8576 0x1a36346823c8e37) (w 0x1cfe2038a9d125d 0x12442078029129d 0x254435b8467125f 0x18cc505493d9496)) (q (w 0x171418f85af0ea6 0x227c22886010c0e 0x135c4a886b708ca 0x4240a088470056) (w 0x338c53489fb097a 0xe0c4f984f9101e 0x292c1f7893d0702 0x11741b5846508ce)))))) (q (q (q (q (q (w 0xac26b89510d6e 0x24ac4a7840a927b 0x1adc2338a4b127a 0xddc497493d92a2) (w 0x1adc2338a4b127a 0xb54506492f92a2 0x2dc452d808d00e2 0x14456c89f30922)) (q (w 0x252c52b84350f1e 0xddc23383cd101e 0x135c35b845d06d6 0x2544525892f077e) (w 0xf34407892b0056 0x1adc2338a4b125e 0xfac225402b92a2 0x203e516834c8d6f))) (q (q (w 0xc9430582d51351 0x24f64d5834e925f 0xa1a4a7c0b5033d 0x170c2de89518546) (w 0x26ae666840c9353 0x170a4f9c4650b85 0x27ee23285bd0546 0x170a516c215143d)) (q (w 0x27ee23289fb050e 0x73a49ec2d51279 0x292e28d852303d2 0x92c448843b0f19) (w 0x2dbc15d4a4d849a 0xb541a786b50d2a 0x10345268bad0f5e 0x29340b88490949b)))) (q (q (q (w 0x20bc0e1808d0c16 0x2d5c27841718686 0x7f400c80a504e2 0xaec15b851303fe) (w 0x1a5446a8239047a 0x182c1a786b511fa 0x18741854a4d8386 0xb541258a4c8c3b)) (q (w 0x296e1c3852294af 0x29a60dc81c31132 0x29ae2b78c4b0ad1 0xdaa589c3810a45) (w 0xe045254b5786fa 0x312e1e5856e96e3 0x32260e281bd143d 0x16ca666c4ed0b5d))) (q (q (w 0x93c3c24cdd8d4a 0x338e0b5802a99c3 0x2932672c16d0055 0x246c3d14a4d86da) (w 0x1ebc25d84671966 0xdac1bb8bac99d3 0x12ec22e84bd077e 0x19ee33d862299d7)) (q (w 0x31961a88c6506e5 0x143a676c24d1279 0xf343fd4cef8a4a 0x12ec65984bd08ce) (w 0x134c417816d0686 0xac67183431062 0x33ce51285b299e3 0x1e3267ac9bb0471))))) (q (q (q (q (w 0x1eba67bc78f09a6 0x1ffa67cc7b109a6 0x33ee65984bb08ce 0x1b9a67ec4670975) (w 0x33f465984bb08ca 0x1ad434a82b704e2 0x33ee67d82d5069e 0x33ea67fc271056d)) (q (w 0x128c6758ce91236 0x29340b84ce98682 0x6541a0886b108a 0xd3c35a88fd0472) (w 0x70c015808d0c16 0x14ac01b81e2949b 0x99c3228623010a 0x211c30f861b03ee))) (q (q (w 0x2934269886d112e 0x8f415b81950092 0x1aec47e86950472 0xd3c06980d90d6a) (w 0x57c30582d519da 0x9340e1834107ea 0xaea01bc02b011a 0x6a432882d301be)) (q (w 0x9bc133861f0c4e 0xc240fb81fd00de 0x1a5448a8239047a 0x11ec08b86b511fa) (w 0x203442387cd064a 0x182c269886d112e 0x1c52037c02b02be 0xb5c1b688951006)))) (q (q (q (w 0x29340b88427059e 0x5e467b806f1112 0x33a401b8cf902e6 0x33c430581c3049a) (w 0x338c672808d0682 0x66c5ea40378056 0xf3427d836b0dae 0x117423383cb077e)) (q (w 0x32cc25d84bd08ca 0xdc0158ce302da 0x5c61268b4080df 0x78e41884d3105d) (w 0x2a141c08ce50921 0x124201bc03700de 0x134c448406f8702 0x238411c41fd913a))) (q (q (w 0x227c269889284cf 0x33dc0bc8cf88e2b 0xd341a5824b05aa 0x200e015808d0c16) (w 0xb5c4de84d31129 0xadc138871491c3 0x144429285f311c2 0x200c35a869511aa)) (q (w 0x23422f848114a2 0x70c0158341148e 0x90429287608e2b 0x2a1c2d385a303fe) (w 0x259c20583c107da 0xdb41bb871506d6 0x2a140e1848d0922 0xd046598a4700de))))))))) (q (q (q (q (q (q (q (q (w 0x7f4015834303c6 0x13f450f4037806e 0x5b401b41e386ae 0x2a5c1b540378056) (w 0x266425d845d03fb 0xde671803719ca 0x28d238ac39f0921 0xd0c51982cf0bf6)) (q (w 0x147454447618056 0x16d40dc81c309d6 0x5ac25e8a1a9007 0xada470c02b006e) (w 0x1ad434a874b1006 0x2343058761069e 0x28cc1a0884704e2 0x16ca3b0c02b0686))) (q (q (w 0x262c512830714a6 0x29a40ff82390d0a 0xf1453a84fb158a 0x1d8438a836b078e) (w 0x211c138845d08a2 0x12ec2328a310682 0xd0c5198a1b02d6 0x8c418346858056)) (q (w 0x1ad434a8915056e 0x1d8616a83250696 0x5e40ba87b10f9a 0x9c4342824b0f1e) (w 0x28cc1a0860b108e 0x1194518808d0686 0x286c015816b0976 0x1eb43b087c88d0b)))) (q (q (q (w 0x92c3c5817902ea 0xdac1e388068ec3 0x2a242918ba1070e 0x200e50d81b90386) (w 0xadc16785f71469 0x16cc27585c51006 0x200e34a874b0b6a 0xc943d681730f91)) (q (w 0xd3c1a682d5137b 0x9c43b088030d6a 0x1a1426a88431106 0x28cc1a0860b11c2) (w 0x1174228808d0686 0x5ac25d84651462 0x1d8601b8a1b0056 0x9340b889bd0699))) (q (q (w 0x15c42b58ac49007 0xc1c2cc81f503fe 0x1f243c58325084e 0xac305817302f2) (w 0x201a470c4d5049a 0x2f541c3836b104a 0x6e40e18a890a46 0x23843d682d5056e)) (q (w 0x1d2c3ba85b509d6 0x1ad435d8695122a 0x135442182711006 0xd0c51983410c16) (w 0x1194518845d08a2 0x1d8450d816b0976 0x1d8601b802b011a 0x5ac3b086850979))))) (q (q (q (q (w 0x2a8401b8a1b0056 0x5b401b8a1b0056 0xa9417840378056 0x232342c5f7159e) (w 0x5bc01b47618696 0x259463c402b8056 0x4ac25e403786ca 0x200e1a1883082df)) (q (w 0x2262470ca7b0abd 0xdec53b49bd8386 0x28c6565836a9437 0x1472519cb690975) (w 0x10445754a358a72 0x7fc276855c948f 0x24be138892e949b 0x2682529c4ed111d))) (q (q (w 0x19dc0e34a69989e 0x13b42d84a758c3e 0x2a162a185a294ef 0x180a543c30f0c09) (w 0xa743b38583066a 0x2f42fb8acf12da 0x2a262e785bf0b7a 0x2b162b583ed0add)) (q (w 0x1df2565c41f13bd 0x1e2a575c0750106 0x2bae57587e700e2 0x8fa5a0c41f0b35) (w 0x20c4854c798d12 0x26e60e189b899c7 0x2f0a4dec9bd1061 0x43c3e44bc38c2a)))) (q (q (q (w 0x1f52672c8430fce 0x33a642787f3021e 0xff2675c57f0ad5 0x93442b4ced8836) (w 0x16542cb841b19e3 0x26c630a89b099ef 0x1f8a540ca810c19 0x1b9a67cc8570106)) (q (w 0x1ffa67dc00f0016 0x3406008800f0016 0x44005800f0d99 0x3c00889929a07) (w 0xecc42c4d058016 0x34260b987c69a0f 0x15aa685c4f50a45 0x109c4414d0d8b06))) (q (q (w 0x15fc5034d0f883a 0x225424f87ae9a23 0x3456213875e9a27 0x345e42384c70f89) (w 0xfea68cc57b0b49 0xecc1fe4d1b8766 0x347e1b684009a3b 0x12b41b68b670de5)) (q (w 0x2d9e230836a8de7 0x20d2690c5cf0c05 0xc407b4d2389da 0x11141b54d25891a) (w 0x4cc25e4d27887e 0x5c01c4d2987a2 0x18ec0d440178736 0x24c04a8217002e)))))) (q (q (q (q (q (w 0x18ee1b4844a842f 0x34ae04380890d99 0x934696c5270b2d 0xa3c0528bba9a5f) (w 0x34c633886229777 0x2952643cc871471 0x16925c3c57b170e 0x161c3034d338a72)) (q (w 0x34d41158baa9a6b 0x28243f84d378b0e 0x1adc30c8a2903fe 0xcd43f0831f0fd6) (w 0x1f8c3be824b15d6 0x34e62c38d370c0e 0x169469dc5150911 0x7fc3f88ceb1a22))) (q (q (w 0x12042ec89d11452 0x92c69c8abb0c02 0x89c18f81b115d6 0x1df419a87e10456) (w 0x33ae2c386070fc6 0x1b7626c83b30db9 0x315c3008c87140d 0x2844884c87885a)) (q (w 0x286263811709ca 0x8ac0d88c8719d5 0x321e2c38d370c0e 0x18643f687db0141) (w 0x12ec02e81428143 0x1e7c5018ceb896e 0x16942928b37093e 0x180424085c50fee)))) (q (q (q (w 0x186405087e918ae 0x110401587eb06d6 0x1efc3f18c870892 0xcd419d822b0fc2) (w 0x161c2088d370c0e 0x2cde2a28c748143 0x13a263ac337030d 0x30c42d84c879576)) (q (w 0x2e6c60e4c3193ee 0x1fbc1b589f7073a 0x16942d4851d0b0a 0x321c01587eb0c32) (w 0x7ac3fa84fb0fc6 0x17142e785d903ce 0x15146158acf0bf6 0x30c25cdcc191a06))) (q (q (w 0x14743ef87ef04e2 0x17ec27d81e705d2 0x1fd42e285451856 0x260c5cd87e10b9e) (w 0x79e56784df0056 0x321c4c1c5d9159d 0x18120f3c1e70fd6 0x180a5cdc5db054a)) (q (w 0x2e6c2fb4c318af6 0x79c6818d118bb6 0x34de2ed860083cf 0x12c269cc3b30fd1) (w 0x111c1b54d3d8766 0x1c5e38b850c9a7f 0x11b45ce80090711 0x13d415f8a889a83))))) (q (q (q (q (w 0x350e0ff855c857f 0x181a6a2c05f0419 0x351e2b38d45044e 0x159c6a383150c0d) (w 0xe1c23486cc862b 0x13d402f83150b86 0x2b141be8c7c862b 0x2ec218ac4f5062a)) (q (w 0xc545d78b1b09ea 0x2c6e13e8bb2862b 0x273218ac37d0629 0x2c8c681858312de) (w 0x173c54485bf04fa 0x2c6c681496f89ea 0x7a400382091496 0xc5447d84f50a46))) (q (q (w 0x16fc13f820c8413 0x8a4681827f8bae 0x23ec27a852303d2 0x9fa63ec209062a) (w 0x82610484f5036a 0x340c1138c7d0c0d 0x13d429181e90412 0x172a104c31511f6)) (q (w 0x18ac24c827f8eb2 0x258c2f785eb048a 0x1a543ba875d0b2e 0x1e7c16d82b70d36) (w 0x1f6c525802f020e 0x183c29181b90fda 0x9f414e82a10fbe 0xa342eb85bf04ca)))) (q (q (q (w 0x1fcc2a88d03074e 0x25bc2bd85830fee 0x148c0f485250b56 0x15ac2b8831511f6) (w 0x1242104c4f50412 0xf2c205427d8596 0xb2e2fd87f68543 0xc5630c82d516a9)) (q (w 0x126627689230ee5 0x1e7a47dc3a30aa1 0x2f41454923893e 0x1132151c2a30b76) (w 0x170a2ddc36706d2 0xe7c584496388a2 0x2684205496f8912 0x10dc2248aea98fb))) (q (q (w 0x2d416489509a8f 0x2b8422f848d0b7a 0x352610487f492a3 0x352e1b283d71199) (w 0x12246a6c39f0bf5 0x3546284823c9a9f 0x354e19f83430fc1 0x181a6aaca7b0b31)) (q (w 0x106c4164d578b02 0x20c4164d599072 0x1b2c03b86289ab7 0x357e2ee836a9abb) (w 0x34aa00bc1d9002d 0x136c59941d98116 0x1d9e00887669667 0x2bba219c4331509))))))) (q (q (q (q (q (q (w 0x137459f4a8589b2 0x253626d894c95df 0x78a59fc4d71901 0x185458a41e38332) (w 0x32063078d2e962b 0x2402695c6190695 0x13745a249018c1e 0x33de30a8cf6968b)) (q (w 0x2062644c1931911 0x13545e1481989fe 0x2bb63098aec9787 0x2c52676c4d519d9) (w 0x134c4cd4b1589aa 0x5c630b81709337 0x2d623eec4d90fb9 0x183c59a4b598c2e))) (q (q (w 0x2e2e0148b8a966b 0x34be00380090285 0x143a6b0c2211239 0xf2c25e4d6389da) (w 0x359e1c484909acb 0x1e1a6b4c1770f8d 0x2f542a84d6b82fa 0x106c1ff45518a3a)) (q (w 0x35be22684e89adb 0x35162b58d450ad1 0x21ea6b8cbcb0a69 0x22fa6b9c78f083e) (w 0x22e26bac8b10a4e 0x18126bbc8ad0a4e 0x443804d79867a 0x339a6bdc00b001e)))) (q (q (q (w 0xecc2594ce78eea 0x35fe1d985609afb 0x10a6c0c4810919 0x3a43cf4043874e) (w 0x24de49b80949b07 0x2c00780110341 0x361e008819a9b0b 0x36263cc841f1109)) (q (w 0x1532356c66d0d59 0x149c2f54d8b8746 0x363e23280309b1b 0x3646086810b0c51) (w 0x12f26c9c0d50c51 0x1840ab4135826a 0x55e63386ca80c3 0x177a279c4f30c09))) (q (q (w 0x319e30286071926 0x1df2649c3a30bf5 0xeac2604d95849e 0x1fd410487f08983) (w 0x365e13882b88413 0x366617382e91b09 0x366e48386df0801 0x2c00780110f45)) (q (w 0x114466e830c9b3b 0x337625e84b70212 0x44007800b0e15 0x24d603989349b3f) (w 0x3686008800b0339 0x44007800b100d 0x21fc0e1882c9b47 0x369e2c286069b4b))))) (q (q (q (q (w 0x43c3e54da986d6 0x36b60b2894d1b57 0x13b46a1874f0b61 0x14e45ff474f84e2) (w 0x36be2928bf697ff 0x36c643d83b31111 0x22126d5c1211b55 0x70c3414db380ea)) (q (w 0x209c0ff88368d07 0x36de067848c9b6b 0x26526dcc6111389 0x36ee00780110016) (w 0x1efa6dec6111225 0x1f9a6dfc1170242 0x1f126e0c4d909b6 0x35c3da4dc38222))) (q (q (w 0x34744164dc58386 0x250c4a64d1d906e 0x2c36b4dc78476 0x33ea6e4c00f0022) (w 0x70c4bb4cfb8022 0x212c3f080d700e2 0x371a6e5c7a70f0a 0x33d43064dcd80e2)) (q (w 0x20f40e188b299eb 0x3746038894c9b9f 0x16a26e6c1ff1b99 0x119425d4dd38876) (w 0x375e1ce88c09bab 0x13a25a3c4dd168d 0x1245164dd9873a 0x165a6edc23d0472)))) (q (q (q (w 0x17145604ddd9186 0x1c642f589610a1e 0x3432560c8f30c5a 0x9341a64d0d840e) (w 0x378616a834a9bbf 0x378e07180e70339 0x21ea6f2c5db13c5 0x20c4bb4de78106)) (q (w 0x37ae04181669bd3 0x37b6125807111e1 0x37be54888c510c5 0x37c630b86131179) (w 0x368a5aac2d716a9 0x12326f9c2ed05de 0x1c40b24df5816a 0xb946954df78242))) (q (q (w 0x8f402482049bf3 0x126c57e4dfb8472 0x8ec00d81c695fb 0x19d631186750472) (w 0x31b26fec06b0819 0xfa42bb4c6d80d6 0x37fe396855c8aef 0x3192700c3cb1561)) (q (w 0x32c2701c4950936 0xf2c5884e05879a 0x21c1e6840a9623 0x382608e861a9c0f) (w 0x169a2fac5390be9 0x135c5b24e0b8892 0x1db6292876c9c1b 0x15f4707c3c10ad9)))))) (q (q (q (q (q (w 0x384e22c85b49c23 0xaa70ac2591681 0x37430d4e1782f6 0x386e29e8d189c33) (w 0x55a70ec5cf0c09 0x1bbc54241578842 0x14e452a84f69c3f 0x388e2638cae9c43)) (q (w 0x2982712c4750b99 0x17145f4429f853e 0x2fa62e28a5494c3 0x188a713c2710d45) (w 0x183c6c64e298652 0x38b626389c49c57 0x14da717c4111679 0x38c628785130722))) (q (q (w 0xb6616c81bb056d 0x38ce11f81610579 0x188c704c1191c11 0x386606d8e189c6b) (w 0x2a0271bc4f10a1d 0x19bc2774a8183fe 0x16141b54e398c46 0x38f62ec8a389c77)) (q (w 0x38962d88e250b69 0x18ac337875909de 0x13d45444e3f8c46 0x13bc2e485b09c83) (w 0x2dea721c7110352 0x189a722c36706d2 0x8e2723c07d00ee 0x175430241f783ee)))) (q (q (q (w 0x165c1ca85349c93 0x392e10d82210b32 0x9fa726c57b0b4d 0x16a213fc62b08f2) (w 0x250c11d4e4f886e 0x383630c8e0c9287 0x39462b7805b0979 0x12861b186eb0941)) (q (w 0x1bae112822d0ad9 0x169c2d485891809 0x30162208d3e8b13 0x7fc18345898b12) (w 0xc1c0548c6a9a7f 0xa943014c6b8616 0x2f0462b4e53854e 0x395e17189389cab))) (q (q (w 0x34d24dac9b5127d 0x111c5414e59844e 0x396e635834a9507 0x17ac2f784790b95) (w 0x172e5cc857888f3 0x16a25ccc3e10af1 0x26da72ec53b088e 0xeac2044e5f849a)) (q (w 0x11062208c569cc3 0x18ac1f087390af1 0x3892731cd430ac2 0x3822732c2750eb2) (w 0x8fc0b2890b003e 0x267448386310106 0x1c9c7184e678ee6 0x31142d34e698c56))))) (q (q (q (q (w 0x39ae041894c988b 0xdaa736ce471981 0xa0c61b45478a8e 0x149c3b28d2c986f) (w 0xecc53747658c26 0x39be636855e94df 0x254a738cc4f1935 0x8ea30ec1ff0c3a)) (q (w 0xb5c3e14e7380ea 0x9ee410827a9ceb 0x374a410c24b1485 0x189c6604e778a7a) (w 0x330c2a288389cf3 0x39f63188b3e9cf7 0x9ee0cb80a904f5 0xd3a38dc71b0c19))) (q (q (w 0x1ab4197425584aa 0x188a73fc2910d5b 0x15242fd4e8185a2 0x8ac699454986d6) (w 0x33e44854e83845e 0xe9c0204e858fc6 0x1e2c20d8796874f 0x1f465d4d0f9a1e)) (q (w 0x3a2612089b69d0f 0xbda745c17f0f1d 0x16a2746c90d0d6a 0x3a3e21d854504ba) (w 0x1e926adcd5b0fbd 0x1ea21f3ca2b07ce 0x368254aca2b152a 0xbb42fb4da1801e)))) (q (q (q (w 0x16047074e918bb6 0x3a4e62485689c1f 0x11c41ee807d1ab9 0x12bc2588cd508ae) (w 0x24444e783930cce 0x131c3b789c50c1a 0x1d45144d5d8222 0xb5c3c14e958496)) (q (w 0xd2c1258e978f36 0x2d4c3314e99869a 0x3a6e16b8b6496a7 0x2ee602f85671771) (w 0x1e1a58bc24d162d 0x386a74ec85700ea 0x93467c4e9f84ba 0x2bc24180ca9d43))) (q (q (w 0x1f540888890815f 0x3a9630d87329d47 0x17ea753c88b0df5 0x387c66a4ea984be) (w 0x13343654e1f898e 0x3a6c3fb44cd899e 0x33943a344cf8fbe 0x45c3e44ce599c6)) (q (w 0xc0438d4e9b90f2 0x6a238dce7d02ca 0x1b2416f82e30646 0x109621282f7136e) (w 0x18fa73ecbab0d6d 0xc0411d46398c72 0xd34119830a8c7f 0x12ba354c6bd0d52)))))))) (q (q (q (q (q (q (q (w 0x14e42fd4eab89c2 0x3abe08d86c29d5b 0x12c2758c63119a9 0x1dbc4e289cf07ba) (w 0x240a54eb3898a 0x4844134eb5800e 0x37361258dcc9d6f 0x22e275cc4c51239)) (q (w 0x186438d4ebb945e 0x229c4398e788e37 0x19bc71b4e79849a 0x3af632880e09c6f) (w 0x32e40b283011ccd 0x186459f871b0c62 0x2d1a180c3210106 0x2d5238dc35106a6))) (q (q (w 0x39da733c613049a 0x185c72f4e7784ba 0x3afe27585129cbf 0x2d862588b61095d) (w 0x3b0617685d30bed 0x221a73ace750fb1 0x3402761c82d05ae 0x1bf2762c33b0672)) (q (w 0x3b1e007800b0022 0x1b2a764c61902a9 0x4943134ecb8986 0x30844d84ecd8246) (w 0x25ec3e34c2186da 0xdac2c08e9292f7 0x152662785489d27 0x1b2a25fc451097d)))) (q (q (q (w 0x1f40b086291d66 0x7fc58c4ecf80ee 0xa061328281107e 0x1f1a58cc1ff1659) (w 0x131c5424b2d898e 0x47c1db84b2950b 0x7b41128da09da3 0x213454287c49da7)) (q (w 0x3b560e18d62950b 0x21343f88df70f29 0x1f9c6fb878a9daf 0x213c6c688529bef) (w 0x240c66a4ed99096 0x36543f94903898e 0x213c0ff88b49b2b 0x210c04187e09db7))) (q (q (w 0x3386670884e9dbb 0x223a76fc3d10355 0x29343e84ed79dae 0x1e9c735879e9dc3) (w 0x202a771c7ad0f5e 0x3b96008800f0016 0x3b9e3d6849f110d 0x8f4298819314e9)) (q (w 0x2242298c24f0b36 0x214a53ac84f1cd6 0x192c6064ee9893e 0xb9c64e4c0d8cce) (w 0x3bae1b68520993b 0x34f2774cee90f4d 0x29aa776c1650dde 0x1d9c4e54a6b8796))))) (q (q (q (q (w 0x23cc23e82989ddf 0x149c480842307c6 0xa666de89110ee2 0x148a778c57b1a89) (w 0x1940ae4ef3890e 0x1e34090878480cb 0x3bd60b3816300e2 0x3bde07780f50341)) (q (w 0x37de4218df710f1 0x3be6427894d1121 0x1932629c3cf18a5 0x23ec59d8be51c0a) (w 0x15441c08c47124e 0x241620d8904924f 0xe0459d84811739 0x3bee105856e9c0b))) (q (q (w 0x361e007800b1b0d 0x3bf62a783671711 0x20c76e812110f1 0x243a77fc16702c6) (w 0x162c6074f018a4e 0x303e30286070bbe 0xdaa68bcd171089 0x36042ef4f038752)) (q (w 0x169c1f68b489b03 0x2112782c3810c9a 0x3c263e28f078222 0x2d02298c01f0a61) (w 0x29123a1c24f0e86 0xcc0e84a458a4e 0x212c54088ac9e17 0x214c54088b89e1b)))) (q (q (q (w 0x47408c85309e1f 0x109c4858165047a 0x241c3188071049e 0x183439e89bb148a) (w 0x322467a4531921a 0x2bc447387ca9e23 0x2ad62768ab49e27 0x15ba78ac1ff14f1)) (q (w 0x25a411d4f17833a 0x1f4c53787c892d3 0x4ec6ea4f198f96 0x36ce6d987989e37) (w 0x2ba021c1f10085 0xcdc76240af8556 0x346e26c8d1a9d8b 0x388a70ac6171c29))) (q (q (w 0x135c5784e2389a6 0x3b4626d8ed089af 0x24fa6f4c4dd1bd1 0x135457e493f8c2e) (w 0x2bf63078d2c89ab 0x35c2522c60f1489 0x14042bb4d2d89fe 0x35c64358ea68aef)) (q (w 0x392a2e5c5010b95 0x65c50e41a5834a 0x338e26e8ce2943b 0x366a481c4d31205) (w 0x13743324d9b89b2 0x85e0ca82168ccb 0x1352269c4d31ab9 0x136469e44d58c22)))))) (q (q (q (q (q (w 0x35762ea8b4a9a7b 0x208258bc617162d 0x184c5aa48218c26 0x162612d858896ab) (w 0x2d82725c33b1a69 0x136449a4b6189b2 0xa0626d8280926b 0x18ea753c41d07f9)) (q (w 0x8a46d0463b86ce 0x1f5c77087d29e3b 0x18145f78d5e9dc3 0x3c862b88a4c9e3f) (w 0x3352791c5ad0ac1 0x45c4464f2580e2 0x1463f4f278fa2 0x3ca61b68b6e98ff))) (q (q (w 0x2472795c6d106e5 0x249a48ec52b0a52 0x311c589806f03d2 0x249e4b2844c83d3) (w 0x22524aac9550fe1 0x36ac3f44f2d898e 0x1d44a94f2f9b7e 0x3cce07789c69e63)) (q (w 0x3a8611c8ea1047d 0x215a79ac2cf0599 0x1f47574f37977e 0x1d1c2e384c50846) (w 0x24044888dbd1216 0x3ce60bf87c69d5f 0x20c4ac865d02cd 0x1eea79dc24d0836)))) (q (q (q (w 0x1eac3d087b31d5e 0x30e46404eaf8f5e 0x26dc39e85c5063e 0x2406126890d1202) (w 0x3cf61bb899906d5 0xa62133c2670699 0x2d6417287b30f56 0x3d064f48e5e9e7f)) (q (w 0x246c42b8cf91209 0x1f8c24f8b0110b2 0x2416067883f0f52 0xb942d58eaf0f3d) (w 0x2232757cb591e7e 0x3cfe42587ef1602 0x3ba46898b010f3d 0x3abe79f8eaf093e))) (q (q (w 0x1e7c48d8f3b0f59 0x2d660678b5905ca 0x1e7c79d891b1dcd 0x21fa7a1c0cf093e) (w 0x2d643f7891b1e76 0x3cc4828eaf1e86 0x3a40678045067e 0x18a42118eca920b)) (q (w 0x127c06884e709c6 0x138c2638f3896b3 0x29411b8b0a9d97 0x126c6328ecf13de) (w 0x2d643d48ecb092a 0x1e1c4a68e6b00fa 0x3acc38186310e32 0x243448387710a62))))) (q (q (q (q (w 0x1f8c42c81211602 0x2174400885f107e 0x3aaa765c04510aa 0x241c22889590dea) (w 0x1e7c2468121121a 0x240424f8ee91a26 0x10845ac4eab849a 0x24fc35e897d11fe)) (q (w 0x1fbc44682e501aa 0x21bc45188df0f6a 0x137c7578eab1026 0x21c6374eab808a) (w 0xb7c2808d609d5f 0x108446488cb05c6 0x256438c893f1902 0x1dc472f86b50e7a))) (q (q (w 0x126c293824d121a 0x1e4a480c901092a 0x14c6437853102fe 0x1f426b0c17f122d) (w 0x14c6126899b0a62 0x22b437a86a90c39 0x358475784af13d2 0x212c20884e1122e)) (q (w 0x1aa612680fc8c3b 0x1aa420d861d10fd 0x484298848d08a2 0x240442587ef111a) (w 0xab4765824d1d56 0x14c619f89050686 0x33e442b86df1ad9 0x11741b68f3d120e)))) (q (q (q (w 0x1aa230ec48d0922 0x117479e887f0836 0x1874480848d0922 0x14c648283430a62) (w 0x2d64002865301c1 0x18c44a6807d00ee 0x24344838eb30e06 0x218230ec1211602)) (q (w 0x12f41d583cb1e2a 0x1ca442e88550532 0x3a44e346538ede 0x266e24f87a9120b) (w 0x21644cd86531e6d 0xab41a187e30c3a 0x20fc400885d10aa 0xcfc42f8993013a))) (q (q (w 0x245c07e46538a62 0x1fba07ec24d02ea 0x204c15680fd0c3a 0x27442588a310de) (w 0x1ed207ecf41111a 0x245c49f82e502fe 0x397c6de86b513d2 0x241446f461d921a)) (q (w 0x1b5c26f80fd0c3a 0x194c298833f1202 0x1024626886081fb 0x2efc20888571d5e) (w 0x217442a8dbd0532 0x14c63b887190a4e 0x13842ca85551669 0x125429384b3095e))))))) (q (q (q (q (q (q (w 0x13b4496461d8936 0x187442c846510ca 0xdb4228850d09d6 0x1ea40748491091a) (w 0x29143c38531093e 0x1dc439e86f50e32 0x217442a890d120e 0x15402d885f0a4e)) (q (w 0x1232298c10900ba 0x264c30ec0b30176 0x2a6c43f45318a62 0x240435484110836) (w 0x1b5a329c0fd0a62 0x3f429889010c3a 0x2a4421240fd8ca6 0x250426181750f2e))) (q (q (w 0x206c6de891107c6 0x243435a88a710e6 0x39e478844259122 0xc2c14880a50646) (w 0x206c45a8edb1632 0x183431988a710e6 0x2502298c84f0242 0x23fc6dc88e502fe)) (q (w 0x1e5c2988eaf0822 0x2d0c6e8888300fa 0x137c4488a751602 0x1c0c022884f10c6) (w 0x194e4838631121a 0x20c11f850b0801 0x22d476d88830ac2 0x1aa61d583d1079a)))) (q (q (q (w 0xc9476482330ed1 0x12f2480c7d502ca 0xd0c3f986530d52 0x1dbc36f89bb0e52) (w 0x22bc19f89070c1a 0xa5c660465381fa 0x3b240a986c90696 0x250424a849b064a)) (q (w 0x206c09484250faa 0x195c35a88a710e6 0x4244488eb3121a 0xa5e22f848c82a7) (w 0x15bc21a84f906d6 0x1e5c2988eaf11da 0x3744067807d1106 0x1fcc3a3816514ea))) (q (q (w 0x213c431889102a6 0x15402e8109008a 0x22bc483863100b6 0x4cc48087f282a7) (w 0x241c31881530276 0x194c084884f10c6 0xbda0a9c33f01fa 0x5cc3cb87b905ca)) (q (w 0x2e14711442582ea 0x218c07584250faa 0x1bd448686b5109e 0x12ca075c891120e) (w 0x14c42a986d9170a 0x33c03e80771d66 0x29d45808b430242 0x218c44880eb0fe6))))) (q (q (q (q (w 0x18c404e884f1036 0x1bf467e89070dea 0xcfc0a986fd0c3a 0x344a075c0fd115e) (w 0x3a43cf8ee911ce 0x13b457240fd819e 0x114423287b70f76 0x12f425d83ab07a2)) (q (w 0x3a43cf8ee90e8e 0x1dbc5128729019e 0x33c3a38d8282a7 0x10d622f85c0884b) (w 0xe22298cb2d10b1 0x35f442b465392ca 0x206232bc86110b2 0x37e465f890f0646))) (q (q (w 0x1aa648686b505ca 0x186a36cc17f0f2d 0x31c462e4901814a 0x2fd2482ca0306d6) (w 0x14a475c4917863e 0x166c4e284770a56 0x1cf438184271292 0x32246ed492d921a)) (q (w 0x5fc3de80d105c2 0x1fdc474894d00fa 0x93445588771046 0xc841918045117a) (w 0x5d444a885310ce 0x208c44a892d0f36 0x241c31888ab10ee 0xc84191860d1376)))) (q (q (q (w 0x214c76487d91cbe 0x243435a893f049a 0x33d24cdc867117a 0x3aec46385610a16) (w 0xf341e888871172 0x1ca44cd84bd0756 0x934483876f0dbe 0xcfc4598867117a)) (q (w 0x28bc6ee450b81d6 0x1cdc0d482390a56 0x3acc03b8e471912 0x5d43fb8121129a) (w 0x21dc411892d0f36 0x243439e809d1156 0x18344dd89070c62 0x1f6472f83210646))) (q (q (w 0x219c12688531d92 0x24b467e8894925b 0x22f419f850b0e02 0x2472285c0eb1166) (w 0xd342cd83230642 0x197435a86630eea 0x24b60bf879a923b 0x241c37a8b85095d)) (q (w 0x266e3a380cf095f 0x1fdc3ec8895098e 0x3ac09c81310282 0x1fda09cc50b0212) (w 0x4244cd84af01e6 0x266e07588950a16 0xc8c19080a51911 0x93472f8b1919ea)))))) (q (q (q (q (q (w 0x2c0445588771d76 0x22e4429860d0c66 0x13e42b78867138f 0x16c02e80451166) (w 0x4a43fb88bd0272 0x22544cd84c70fb2 0x22ca517c0eb0a16 0x219c09c8045138e)) (q (w 0x1f6409487f7117a 0x22544cd850b098e 0x36dc47449c781d6 0x10441b5891d08be) (w 0x15b454d88cd0b02 0x17445588771046 0x29d6429805b00aa 0x221c20d891d1cd5))) (q (q (w 0x21dc411824d14ea 0x1fdc44a88531156 0x1f640948a2f138e 0x266c26184c7098a) (w 0x142c09c88b3112a 0x4a607588bd10ce 0x1f641928e5f1179 0x4e442981290266)) (q (w 0x4a628580eb10ce 0x1c0209ccecf1299 0x142c07581290c3a 0x11b41b38d6681d7) (w 0x65c0cc85b48253 0x17e02f8c5e8a17 0x217c432849910c1 0x20fc58087e2923b)))) (q (q (q (w 0x1e9c090879e9337 0x3a44cd8aed084a 0x1dc447980cf01e6 0x36f4208890d0d6a) (w 0x15846368856938f 0x7fc2768e6b129a 0x28be41f88610fc6 0x12342b8873b08d9)) (q (w 0x1fc43f089f71a86 0x17945b2473b801a 0x3074302850d063e 0x1144236848106da) (w 0x2134276848d0922 0x27de3b88719001a 0xd9c1d5840b0711 0x1244228846d0966))) (q (q (w 0x4844a6806b091a 0xd0c517873b13ee 0x1bd4318800d138e 0x10443b78729120e) (w 0x3cfa4fbc0eb1b7a 0x11b253ac0cf01e6 0xc2c246831f16d2 0xd0c3f78b2d8242)) (q (w 0x212c45681ff14ea 0x2cb43fa4b59801a 0x214445b834303fe 0x3ac5ac89c713ee) (w 0x27de3068633001a 0x1e1a596c0f301f9 0x1f8c5178dd10876 0x5925acc83f10ca))))) (q (q (q (q (w 0x13f411a8c890236 0x179c464850d0a22 0x26dc1a5824305be 0x18c40228b590e76) (w 0x1ad43b88719120e 0xdb43b78729121a 0x9d409c45e78922 0x212c4588f3f0fde)) (q (w 0x3c34409886f1146 0xe24302831f0bce 0x11b4240834306ce 0x126c596848d0922) (w 0x18c44fb849f092a 0xcfc075800d120e 0x4a6094848c8273 0x36f42088c61138e))) (q (q (w 0x11b22f3c4f9001a 0x127c596848d18b6 0x3ac48386310bce 0x4e619f8139001a) (w 0x1f6c3f286a90f3d 0x2bb43d345e78fc2 0x29d44cd85e71602 0x1dc447980cf01d2)) (q (w 0x1314261890d0d6a 0x179e6de84111222 0x100212ac2e304a9 0x2382354c3b31dba) (w 0x2a04585831f0952 0xdaa39dc26503fe 0xecc68f48e1902a 0xdc4218edd0922)))) (q (q (q (w 0x3b5a4cdc84d11c2 0x7ac12e82cd0e76 0x16a42c38aff001e 0x2c6c47087150b46) (w 0x36f42f384111336 0x18c427b80eb1222 0x1dbc39489070dbe 0xdc35488428e77)) (q (w 0x1b7c426896711c2 0x2382354c36d120e 0x4843f389c7806e 0x271425787dd0822) (w 0x161c12e800e895f 0xdc5d485a91bee 0x346c4b388e10e2a 0x1b7c31884af09c2))) (q (q (w 0x12be248836d120e 0x1edc4fbc17f1dad 0x388c58d84af0fa6 0x123424884510d52) (w 0x254439d849f165a 0x241c31886f50686 0x3ac19f813909ee 0x2954573897294eb)) (q (w 0x1dc46de88f30822 0x15b44b3805e95cf 0x117c5d48389079e 0x127c596848d0922) (w 0x15ec4838ae70c62 0xcfc09c8a7501d6 0x3bc501899a8273 0x139c2088aed0f4e)))))))))) (q (q (q (q (q (w 0x24343ae87030d6a 0x266e41f89070dbe 0x3f450186a90921 0xd0c4cd849f1dd2) (w 0x241c31880eb0ffe 0x266e0b987ba81fb 0x7643cf8a0311c1 0x1ac0478aed129a)) (q (w 0x76601b840b16b2 0xb3c1a78a2f10c9 0x16a41208aff059a 0x2f423088e10e2a) (w 0x7660ec8129091a 0x39ac3da890510fd 0x217c36b87ef15da 0x2fbc1eb85e703b2))) (q (q (w 0x3ac27384110686 0x24343ae87030d6a 0x1dbc39489070c62 0x76619f813901fa) (w 0x1c2c3738f210c01 0x2fbc1b584610902 0x97a230c76f0e52 0x2c4770810702fe)) (q (w 0x3b8c2b885870b52 0x2ea438a83a108da 0x12441b38be318ba 0x1b5c5f78b66920b) (w 0x388c1a1890508c2 0x127c596848d08a2 0x1bd439480fd03b2 0x3ac483876f0c62)))) (q (q (q (w 0x170a07ec33f0272 0x13dc3ff828308d2 0x1b34735880683b3 0xdc246846908c3) (w 0xd0c4a885e711c2 0x3ac273841103b2 0x1c0c07e84f70272 0xcfc4838631121a)) (q (w 0x118451c89c683b3 0x2cb463889510ffe 0x18c40ec849f0686 0x13dc09c80eb120e) (w 0x292207ec0fd067e 0x118677881d99cb2 0x3ac07e833f09f2 0x6840ce8a488bcf))) (q (q (w 0x3f42f38c71120b 0x153a07ec13901d6 0x2d24203836507da 0xda421688e08273) (w 0x244c2088efc8bcf 0x1ca40ff855d0ae2 0x118444784ed0ede 0x223407584f9108a)) (q (w 0xfd41dc49519126 0x2cb44e081290da6 0x254424f84950936 0x241c318880b008a) (w 0x1ca42b0855d07c2 0x223c0ff84ed0ede 0x222c446889308c2 0x211407584f910d6))))) (q (q (q (q (w 0x29b46c0860092a3 0x15742b8895101de 0x118444781ff09da 0x2234075876f0e52) (w 0x3f444984f9108a 0x5fc3c64951867e 0x243435a8bf0938f 0x16a41808e88945f)) (q (w 0x1fa401b871510f2 0x1ebc074834311c2 0x13dc5d88a2f05ca 0x2164489841115ce) (w 0x29d6404888b10d6 0x223c120808312a5 0xddc4b985a910f2 0xd0c47087e90e2a))) (q (q (w 0x1234248845f12ce 0x26ec53a849f165a 0x2114483860d0c62 0x3f44a88a7581d6) (w 0x89c77840fd867e 0x2ad44304aff9492 0x1dbc5738a0f0e52 0x2b9e42f88650ee2)) (q (w 0x1ed43dd8ab50f6d 0x74650281d0956b 0xb3405e829f0515 0xb9455a80e903a2) (w 0x104425d8a2f059e 0x283c07e8ae71226 0x11843b787290ee2 0x2b9e19f80eb09f2)))) (q (q (w 0x3cf41c485711751 0x12342488d4308ba 0x21844c9815309da 0x1ca442f883f10ca) (w 0x3ac27c84610ede 0x2b9c24f83431e66 0x36020a9c0fd067e 0xb3c30281070556)) (q (w 0x9041a6834f063e 0x1c5424889ff0742 0x2fbc55a836b01d2 0x127c0a984bb08ba) (w 0x1ad4507872915ce 0x118448687710ede 0x3f419f84f901d6 0x7ec0fd1baa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,1188999232510689289),(21,1835103),(24,1720455),(27,1053962173465305238),(33,128103306305670),(40,13288923274),(47,114363102224523),(48,47193029763942231168648880212066566154),(50,6936754980772325261451),(55,15503843478),(70,778304),(80,1085482420772519966),(86,111838108835827811588194388),(87,134700644655253),(97,25942769225122153660684405521167855167062856146970),(99,133604958249113),(117,614090803521052000414520320094),(126,5030607089437723988162086133571678),(148,73148498570856949995421830),(151,133605360902291),(154,120410080764061),(156,614091105900292572028834799814),(162,981886983952629915),(163,120410617372811),(170,4722789856972705759261),(171,153824247165813226898073070772647151149090),(183,120410080534685),(184,1441214007528054809),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(210,911232676960712175905661231149),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(227,10847144912192706764806),(228,1044962120432017577),(231,100066833784966),(232,1085493967993495686),(236,132506923581613),(241,29922832695026112912244742),(243,1121528809910419486),(244,9150675063626660593871),(251,1360119526280503334),(254,116562125750422),(258,10994736881380184383498),(260,1040418382992457758),(262,102266125508746),(263,128654404575370),(267,3033037474736217297269997036726999103628779534),(270,819742553087410230),(298,11806492734451232350225),(303,101716705247376),(304,16107577488),(305,16712007797),(307,4722659249833994698790),(315,11289668611578937106450),(316,11289920813158069854226),(317,282270278373146871828672757766),(318,13289054375),(319,289712427268387664956875931682),(320,601694174053453080856019599391),(323,837769598330101906),(324,1089971177462849682),(325,1089973376486105234),(329,112443752355270242096283730),(331,16309198998),(332,21270102386405180730532719012604477506),(335,1482931),(336,1058466322915647630),(337,134704335896755),(351,9187577560622870356153),(353,136904768807138),(357,1044936279223894046),(364,1396182408629731369),(377,136351858475181),(378,136351858475160),(379,1441222253865271313),(384,16617317573799608729180576988619096095),(394,3579091724402445123609),(433,14499591248083033849922),(441,1468216364308684806),(442,1468229558448218118),(467,1049431081818857606),(474,2028466290842674116885172300431366),(476,12175256455500821782538),(477,12175328513094859710474),(478,12175328519691929477130),(492,1053968764360220736),(499,1116992773347090489),(530,55314186098610495746687000),(535,31133455732197912253612054),(537,1121528814205788361),(538,134156727787698),(544,9187564045973952462993),(551,1080987070167130256),(556,1522266157712302098),(557,1522279351851835410),(560,132506923581626),(565,15503843475),(572,931043344366741608341088698420),(573,11806492703664504176669),(588,38689869460746878073749542),(592,297135835857880420980431011864),(599,56093447296476405736550588240861650003372255232068791800962085524019788529723),(607,120410080493651),(608,120410617364555),(614,123314123386407213708361757),(615,614073271440088721703345553438),(617,2596433185703174020308356240236573),(618,1585333595798102089),(619,10551974491763392094230),(631,194620672491619),(632,194621209395299),(633,136353603354803),(635,15705358563),(636,16242229475),(637,16242262243),(645,203417369329699),(652,124807925784691),(664,981870487184056384),(665,13282160193960348811304),(666,13282196222757367775272),(667,13282196226605859799080),(675,1085495617529675945),(676,9187559539075454533801),(679,9150670557827942711496),(680,9150666051479267508390),(699,32947139713123221101887532),(700,1639371844329504812),(708,1121528812594897041),(733,1080981022584717456),(741,33853944681719847509622818),(742,1675405039931916340),(755,9150670554527864299720),(756,13289054361),(762,1121530463808970936),(774,28992077918),(781,14351864145614343323654),(782,1269907),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3449143),(791,3023169),(792,3514655),(793,3547451),(794,1616823056242884630),(796,2203913),(797,1008923428546789520),(799,11142108172536653242382),(800,3350797),(801,3186959),(804,3514641),(805,3547409),(806,127007553347786),(807,3186967),(809,8486443639491567730822),(810,3547417),(811,856725237389638815380067057690),(812,3514653),(813,1094503917571096746),(814,3383583),(818,576504185093308433),(819,3547423),(820,2271889873848535090615370251567138),(821,14647165183078376472610),(822,14794739135668052885538),(823,3187043),(824,3187015),(825,8043600130098720235574),(826,50180425894264476946820392258879422498),(829,11031603344631304355874),(830,14647165200672710262850),(833,3837386676579871416342),(834,1121530460318908568),(836,20335034462),(838,38689795660247136882442254),(839,14352080331592878678034),(842,3383607),(844,2066283060626073108502),(847,3547447),(848,284754923422195783419971215386),(849,4722789854223926706202),(850,3039547),(852,1520415935526021610688101974008865513916830266130854273082),(853,13872496542762679066649),(854,247606446115881701997610811420),(856,3350845),(857,80273610948709),(859,8265082710607321956496),(863,38689795660247138023440432),(864,3318091),(865,2028448957264014187361744988487686),(866,3318099),(867,3318109),(868,14942313105852063088706),(869,15052993570294320398402),(870,711649014735487006),(873,3187019),(874,12212194965348715659298),(875,1035908187906162790),(876,1080950232500273168),(877,3383631),(878,4722848418062922276878),(879,3514703),(883,1089951383434608754),(885,129206173704365),(886,176474837827598),(887,2842911),(888,3039579),(889,492728548786953075409384194062),(890,3514715),(893,247616118703174372530829410332),(894,1080944184179867760),(896,1116972981198831736),(898,3088737),(900,13023977838920633810992),(901,1053922586415644778),(903,13577452223124608966736),(906,15638012054),(907,35063091988392191936053318),(908,3449191),(909,355821206282387470),(916,3416427),(918,3481963),(925,102033486674276318919620985469341721475943202866571137384188698712),(927,1085484072322023622),(929,4722875446808451604497),(930,15101173963),(931,576512431430516758),(933,3383667),(934,1117021357562339383),(935,35063092006408789804146743),(941,837771247530205330),(943,299615645461932319830211756057),(944,1441222255878570040),(946,7627097171416228316220263823319101),(947,98968060395688),(948,4722789854223926640666),(949,38690090848697360352673840),(950,132502963200105),(951,27918336094),(952,28186771550),(953,28455207006),(954,3481969),(955,15101190349),(960,11806492703664504242205),(977,684627416971264024),(1006,4722848418613416312911),(1021,819735405792378934),(1023,837749804301860922),(1025,123155973406774),(1027,927821796849270862),(1029,981864992377716826),(1031,38688024574646132289126426),(1032,16376537293),(1034,9150670554527931408584),(1036,2454431560583041301546289728946210),(1038,38689795678261536532955184),(1040,1441218405574565905),(1042,120410281820299),(1120,16309248198),(1121,1639370194860736556),(1122,9664602161),(1123,12322934001327489499206),(1124,196819561537603),(1125,196819561537571),(1126,113813011112078),(1127,1720391),(1128,11584848044704326213661),(1129,1360113478563782673),(1130,3383655),(1131,2629919),(1132,7674777888648294695046),(1133,127007486197902),(1134,9150621011627119288416),(1135,9150621011629736509529),(1136,9150670554528199868616),(1137,1292603466162077744),(1138,9150666047626010296409),(1139,1288079525166702614),(1140,708176663915671796788658708502),(1141,770202407363797126),(1142,1058459725644046478),(1143,3547457),(1144,316941062212147251711515475982),(1145,3449209),(1146,3088705),(1147,11806425166163170754577),(1148,8264979067335235330075),(1149,1117024664621293736),(1150,3383599),(1151,12986944725439260139551),(1152,117570471157442691138142214),(1153,38689205305889981880049678),(1154,1085496712611577990),(1155,28723642462),(1156,1292563883072307222),(1157,576512431430483982),(1158,27717009502),(1159,4722911475605470642232),(1160,576514084926357592),(1161,576514084926324816),(1162,3383611),(1163,1441255797023572033),(1164,8855148803293056737310),(1165,120410416038027),(1166,599233709660650295198338252838),(1167,4722911482202540408888),(1168,3481959),(1169,5829855740962542395422),(1170,129207314825423),(1171,8855378520966094307472),(1172,16309248202),(1173,13960339591),(1174,1116979029519302672),(1175,284754923422195782868470538262),(1176,116562259992721),(1177,954876934080757899),(1178,4722776353870404902929),(1179,13614057440757258764296),(1180,269902968788123804504984715298),(1181,1360143716006101034),(1182,38688024552122086167093270),(1183,175929444278328),(1184,8855419025868775497821),(1185,157783140155406),(1186,8855139778499468304443),(1187,792347517355773034457530327096),(1188,12987016787982040104977),(1189,13288808583),(1190,1288079525166702606),(1191,98416425255046),(1192,41210976781974787044816421551749210206),(1193,1360145915297792014),(1194,91282533294887394091450382),(1195,911162559004888571988586995760),(1196,1020099166546597750554042572848),(1197,1094477525801844870),(1198,981898531575742554),(1199,282280554095039643588122443794),(1200,11437526296992653131814),(1201,133605830836307),(1202,14027399318),(1203,8892366588004559020166),(1204,3468204081731334258702),(1205,10551974489564368805902),(1206,837771247731761298),(1207,128108541395150),(1208,2629947),(1209,132506923630800),(1210,176474837794830),(1211,3468204079532310970382),(1212,132506923581642),(1213,103908144267292),(1214,3514721),(1215,2892097),(1216,3481935),(1217,16711852201),(1218,123155906568222),(1219,123155503915032),(1220,123709286867094),(1221,3416379),(1222,1292566082363932698),(1223,123157785616442),(1224,123159933100122),(1225,80273610948672),(1226,1008886590141939808),(1227,945841144033525824),(1228,120410416455834),(1229,1089958531535093784),(1230,3481903),(1231,1396217593001721878),(1232,123709286916303),(1233,16710967353),(1234,115462748365003),(1235,4464634531777360658488),(1236,8966135548799832473746),(1237,70730204160228680669446282),(1238,1292563332980850710),(1239,1292563883072208918),(1240,13577312604388730871887),(1241,15200693639618629337136),(1242,576522881019158584),(1243,576512433712496688),(1244,4722830405312002261006),(1245,3547439),(1246,1035951071812124711),(1247,1117015865104793657),(1248,14315123807345938333762),(1249,16712097976),(1250,576514084926357584),(1251,981871040697942032),(1252,132506722107597),(1253,136905506963634),(1254,1094504467595583658),(1255,3416411),(1256,136350046101534),(1257,1121531013564801249),(1258,136905372737720),(1259,114363102470286),(1260,16712098024),(1261,16644055153),(1262,2744607),(1263,2951834874649078087697),(1264,132504909906065),(1265,16644833409),(1266,828746454009012360),(1267,120410617798795),(1268,8486340029205837258813),(1269,8929061886975671803965),(1270,1117012564959494239),(1271,13208413754460270542886),(1272,1117005967889727583),(1273,133605831172274),(1274,8633787858466026315806),(1275,5801348568476083368665339688468574),(1276,8634085096041432768608),(1277,8966135553747634798738),(1278,8265123215508995563547),(1280,923333041904107668),(1281,14295441555),(1282,132505111175335),(1283,9150670557827942449320),(1284,15772237997),(1285,1414189110893436954),(1286,31133345029215471859277838),(1287,3449203),(1288,1035947773277192231),(1289,616564261504849560192244039702),(1290,113813010628743),(1291,833265998635532440),(1292,113812742193233),(1293,1085481323139809415),(1294,2028404386284037923462673126735878),(1295,2028404384168011861222355525255174),(1296,264949393987766173110248816646),(1297,1612345298024710199),(1298,3416435),(1299,1360145915297710094),(1300,4722659249833994698766),(1301,1116976274834137143),(1302,16616688737389691836617105506075492358),(1303,4722911470107509661752),(1304,1094495119666118810),(1305,120410818969754),(1306,1121528813870399654),(1307,120410617634975),(1308,132505379938511),(1309,11585073225236054728730),(1310,129207784136843),(1311,1058466322848465038),(1312,1400683263504826418),(1313,11806492734451232464944),(1314,13577348635934461796369),(1315,132502963167313),(1316,132506923581610),(1317,1040455772025569414),(1318,13355960682703672369211),(1319,1933429),(1320,1998909),(1321,8634058074443668545626),(1322,16376537323),(1323,17115737447974693946646142956349890577),(1324,711635265403674654),(1325,127008760971399),(1326,13651108582383788974135),(1327,111830102944390724457275474),(1328,1666466566462398514),(1329,1666395091361349714),(1330,1540213),(1331,120410617634963),(1332,9187559539076864024783),(1333,8670987648569691291786),(1334,1933493),(1335,13355929156955451023419),(1336,3984978645767349035034),(1337,1998957),(1338,2765623197298171326415850790776464569927450714),(1339,13651113095330943262770),(1340,13355960682153647882282),(1341,1540205),(1342,892989),(1343,35063092006408789468790858),(1344,4722848419710847377458),(1345,1085497268072161425),(1346,7018293135022669957784852675117087),(1347,16376094899),(1348,1121529913650462902),(1349,16175079631),(1350,1058466323049865370),(1351,16711852220),(1352,131951059542065),(1353,1121530463741853896),(1354,136349642858551),(1355,13893181590),(1356,123708951322774),(1357,114363102093451),(1358,132505044336841),(1359,14094131347),(1360,14698143891),(1361,1914089222441615402),(1362,1013430326843236502),(1363,14698496159),(1364,115462613680263),(1365,851282596235452572),(1366,102261762555947),(1367,7748564838554048479296),(1368,14698496147),(1369,10670833718),(1371,233649442471950),(1372,1117012568180719711),(1373,132506252378321),(1374,981897980679020598),(1375,981897978665754648),(1376,69955552220664109067963232467118645286),(1377,1933373),(1378,129207784546474),(1379,16309248150),(1380,129207314784410),(1381,4169319983513908494353),(1382,1058466322915647686),(1383,16712106153),(1384,819734300642762767),(1385,8707921672962785788108),(1386,4722789871818260496410),(1387,136905506963666),(1388,127007620407462),(1389,1999021),(1390,1053962723422486732),(1391,28411823044005510452002830),(1392,133605831123122),(1393,1080987619922919581),(1394,7505387856700126030729720984199195),(1396,1121528813870252208),(1397,113260302041103),(1398,931027632500442595834974445593),(1399,1288072926217846801),(1400,10551960980964509982742),(1401,7785453852792479875210),(1402,127007687565462),(1403,129207784661197),(1404,129207784562893),(1405,1085494518957400233),(1406,13577348635934797389872),(1407,1085496717980704954),(1408,4722789871266356781078),(1409,14094360755),(1410,1843281),(1411,1121530463809020113),(1412,126457931743432),(1413,4722789853673566847002),(1414,4722789852024635015190),(1415,8301746486032659988614),(1416,1058466322915647623),(1417,127008761307302),(1418,1585329197751697487),(1419,13577312604388260962369),(1420,11585037213481465954335),(1421,133605830877365),(1422,15906644173),(1423,13208413754460270772294),(1424,136904701657257),(1425,1121523315976364201),(1426,1040455772629557383),(1427,136905574195431),(1428,16712098028),(1429,129207314825421),(1430,5801383230797183471899725255090200),(1431,14094090311),(1432,1080992019110232231),(1433,12765561280205473407007),(1434,500915750973232424705161973518060919259202),(1435,1121528812326559913),(1436,16309387477),(1437,15503868111),(1438,1121528814205984976),(1439,235301998436383),(1440,111225898279992691517685777),(1441,10551974509357457203214),(1442,4169319985712931749905),(1443,2914918868503522131982),(1444,8634058125577939419334),(1445,134156526633164),(1446,14698561695),(1447,133606166667471),(1448,13577452226972899704912),(1449,10589007621191241433136),(1450,544987236320862256),(1451,127007821758663),(1453,14697521179),(1454,120410617815245),(1455,127007687368839),(1456,57491443542417847953778846112267059206),(1457,1950129011758170168),(1458,576512433712496696),(1459,116012168577171),(1461,14295416893),(1462,16376094877),(1463,1622039),(1464,1040455772629549190),(1465,262474119589653374185372729350),(1466,120410080764063),(1467,1622175),(1468,136905573720215),(1469,1121528264315732168),(1470,14698496027),(1471,14697455643),(1472,16712040661),(1473,14698561611),(1474,1228883),(1475,16175161525),(1476,136355684122836),(1477,14094033031),(1478,1117025762723635405),(1479,1765467133854670854),(1480,901329760518984575619112189995),(1481,827042477460491789297842208840),(1482,13355960682703672369226),(1483,14094164121),(1484,1639371844329496620),(1485,16711622837),(1486,133055538430150),(1487,1085494518957547718),(1488,132506655146185),(1489,1012658830855501810954313785354),(1490,1720479),(1491,136904701657289),(1492,132506990485703),(1493,132506990485680),(1494,13288857753),(1495,1094504467595583690),(1496,16309305557),(1497,133605830860978),(1498,1085497817022742734),(1499,12322848430735546228806),(1500,130305953980587),(1501,1378133375638200343),(1502,127558852591715),(1503,4722875442960160981071),(1504,1085496717980950733),(1505,1585329197751664719),(1506,1085494518957637836),(1507,1228871),(1508,1630361895557636173),(1509,13318999609771288756258),(1510,1085494517883805879),(1511,103916332474506),(1512,129207314366603),(1513,129207314636939),(1514,127008761258150),(1515,15839223963),(1516,15503376519),(1517,116561924382855),(1518,132506923450569),(1519,133605830910133),(1520,1855553419583356976),(1521,133055538405577),(1522,133056410894537),(1523,679959),(1524,16175161461),(1525,14698102859),(1526,1117025763596075213),(1527,136355684163789),(1529,4722911470107509661721),(1531,136904768422005),(1532,15503450247),(1533,136905372827817),(1534,13651113095329265180691),(1535,9187564043226314096808),(1536,15503794326),(1537,1085496717980852429),(1538,132505379938449),(1539,1121523315976560841),(1540,15503646855),(1541,8892389116998885998797),(1542,8782516118010110126727959729545230),(1543,614091408131697929491815235757),(1544,136905372786914),(1545,136904768413877),(1546,15839223981),(1547,15772115117),(1548,16711639221),(1549,129207314784443),(1550,4722888963654916227154),(1551,2596381185873482732103407134490641),(1552,911193692718559914615343013959),(1553,136905506611381),(1554,15772000413),(1555,136904768413865),(1556,136904701305001),(1557,136905372819625),(1558,1085496718383653076),(1559,133055538430023),(1560,134156593750204),(1561,132502963200081),(1562,1121523866068074649),(1563,1094498968963309715),(1564,16376103021),(1565,10551960978765486702617),(1566,130306826453197),(1567,134156593365165),(1568,1121529914053001416),(1569,9187573055922657452232),(1570,8892389106002628772016),(1571,127558852821199),(1572,1058462474557808840),(1573,1058470171944542378),(1575,136905305669845),(1576,1121528264047296712),(1577,1058459725174284427),(1578,136905641001160),(1579,136905037021384),(1580,1117025764267163848),(1582,133055538389193),(1584,1058470171206344843),(1585,127008291594447),(1586,30226244894692669781499910),(1587,74962330121231250302075052),(1588,13208413748962376736809),(1589,52174511276858908223245567086349860904),(1591,1058460275534053515),(1592,16308953235),(1593,1058460275534569670),(1594,851283144514666640),(1595,1099010816068944045),(1596,576512432168812558),(1597,851282596369686674),(1598,1013426478284095630),(1599,1338782651207984607975840436797446),(1600,13577348635934797389889),(1601,113808983597127),(1602,1044962120432017543),(1603,16175079636),(1604,255045873673483131460744527882),(1605,1666466560019677234),(1606,136904701190297),(1607,130306356682952),(1608,1121530463137489065),(1609,136903225057464),(1610,316949224232501754411876884536),(1611,936862535436583047),(1612,111225898316026437949849648),(1613,15101231311),(1614,16711606453),(1615,16711647413),(1616,136904768422069),(1617,28411823044005510452027406),(1618,134156593733841),(1619,136905372737745),(1620,2974031),(1621,1950089428668301334),(1622,316946806048821131826755665968),(1623,104575551798932480008347677),(1624,116009685147786),(1625,13892763783),(1626,2150183023526277184971203076702218),(1627,123615100291544634567647238),(1628,14315123796898967068706),(1629,122407096840658888262115334),(1630,1639371844329545772),(1631,11806492703664504217625),(1632,14905419607257672720418),(1633,819754099772031030),(1634,15839223965),(1635,1058460825156141226),(1636,8670924592677014536362),(1637,16376045725),(1638,13651113095330943262802),(1639,1450157),(1640,13355929156954645700650),(1641,1085497266528559277),(1642,1288079523287638030),(1643,14698111123),(1644,14698586314),(1645,120410215104712),(1646,66196141630987508627423274),(1647,114363102011527),(1648,1080966174814453809),(1649,70374046031894),(1650,510087517066062512724203790358),(1651,15680799886141133815856),(1652,8855274911783164182555),(1653,8080619762471717273746),(1654,12322934001327489499150),(1655,1612416766616289318),(1656,113257281601585),(1657,1878064824006098994),(1658,576512432571498534),(1659,13577731441903123890273),(1660,113260301385743),(1661,1089970077414260850),(1662,14698102931),(1663,11437499272096421175334),(1664,837768498281513018),(1665,810742502202261534),(1666,98967590600768),(1667,981843547941068864),(1668,87421442588700),(1669,1094503917571063974),(1670,129207784399021),(1671,1080977169931051089),(1672,2039989),(1673,9150566928848098377817),(1674,299615645461932319828600889361),(1675,8265123232005697019962),(1676,132506923630768),(1677,12322906976431257542726),(1678,6774904225824438227951665614864398),(1680,136905507045564),(1681,8486321992267675230262),(1682,945855987910377618),(1683,123709286916241),(1684,129207314391179),(1685,1441205211435073592),(1686,297137347494716228791800496162),(1687,837756402579759239),(1688,12064621012759039246370),(1689,1121528814205984944),(1690,16174776493),(1691,16712040629),(1692,8043492043707663343646),(1693,128108608643282),(1694,12765628834750780792858),(1695,1414189110893436978),(1696,73148498570860252624437448),(1697,1630362445917470779),(1698,1062978719843827884),(1699,1085491219281461263),(1700,1058472916629209118),(1701,8634058125027780444298),(1702,136902688170168),(1703,136903292166328),(1704,11142306355111057031182),(1705,12281397278),(1706,13577650385356503777328),(1707,15772262588),(1708,8855364996965891448886),(1709,927841589400092687),(1710,1094506666551582924),(1711,134703866249397),(1713,13208386729564038815782),(1714,129207314800794),(1716,123705728958492),(1717,123705728958480),(1719,8855450578560132645008),(1720,65889888668765151050661916),(1721,8265069165717538734161),(1722,9150675058121249792105),(1723,9150639029324163661929),(1724,1098980575740788892),(1725,1116991675178483832),(1727,13355924648408021327914),(1728,1117027414004105366),(1729,824245603361079320),(1730,124806650757288),(1731,98967590600871),(1732,8929151952371149840465),(1733,1080992019110305960),(1734,113643749955257346237980728),(1735,16309248135),(1736,123615100178952994481725446),(1737,1012654900665982928595003260938),(1738,1080950781651591198),(1739,11437499272096421175318),(1740,1121521114201645228),(1741,4722776353871411855374),(1742,810742502202212376),(1743,1053941280395296874),(1744,98967590625448),(1745,927840490828922958),(1746,1035941176207327271),(1747,16174915772),(1748,132505379864764),(1749,981870484633411611),(1750,86446239585475346231975950),(1751,136901546647657),(1752,8265123242997524987979),(1753,1089984369185931279),(1754,1053944579600334891),(1755,1720343),(1756,544988887534764112),(1757,1008905284121591904),(1758,544988887534731344),(1759,711654509138894875),(1760,113260301639771),(1761,6862891406993494630427),(1762,8486186851288941322263),(1763,3357573160184251146254),(1764,1035926881885814886),(1765,4665414770292676692516417655201840),(1766,3948013095078022340625),(1767,1117019163639873575),(1768,1288079525166702609),(1769,1085495067438088337),(1770,16309248154),(1771,133605361328329),(1772,15101141191),(1773,411077715929231053555777610326019267510278),(1775,1441222257086570556),(1776,11806492703664571342873),(1777,94018513068170),(1778,134705208270977),(1779,1008919572671356943),(1780,355810761391726614),(1781,1288081175776321558),(1782,38689094508318755171516433),(1783,16107307057),(1784,136355549028417),(1785,9187406391946964574286),(1786,14094327955),(1788,11806461196059701379097),(1789,91284894117785883143143462),(1790,114363102445583),(1791,1914089222441812010),(1792,129207314800787),(1793,299611716231621605807499042822),(1794,1103514965116666063),(1795,986402681496150155),(1796,117570471193471488694116358),(1797,1085497267669303441),(1798,436884902009831455),(1799,129206509478058),(1800,1085496716705767594),(1801,916177787546131378790954582034),(1802,13577312602188029632529),(1803,10671562847),(1804,117570471175457090184601610),(1805,1085496718316142761),(1806,16712097980),(1807,32342344752912628957028366),(1808,1121530463808987363),(1809,12765583798204147130397),(1810,112443752355270242096021554),(1811,38689869402176441069002778),(1812,960671695881713977011655163933),(1813,13872496542763753201720),(1814,4722803383716654219293),(1815,1121528814205984849),(1816,891425031574052344718489354278),(1817,767614100285683726121861111835),(1818,16616688732437931716369072554770653190),(1819,117581244339748101895807014),(1820,262474119626695491017844785186),(1821,132507057684680),(1822,1121531013564604623),(1823,503637843795665278203456558679590902759458),(1824,1121529913650503862),(1825,549957784193497929607120731413282958934050),(1826,136905305702613),(1827,14942159955973921456143),(1828,16309199036),(1829,16174653597),(1830,132506923434160),(1831,1085495068646301872),(1832,1058470171944501387),(1833,15839207605),(1834,75264524664632913973436616),(1835,20106784481367164887935140564314718242),(1837,3568546647687712776216950294539738709804531752),(1838,1085494517279621265),(1839,62128715735100),(1840,936862535235256395),(1841,492747478663925329136632426847865212829730),(1842,1010270902122921203043815292947),(1843,544997683627565111),(1844,487304290122605574901487157182466651111458),(1845,1288079526509109279),(1846,2028404388097315963407477214691343),(1847,109415461452963107158966287),(1848,1121528264047468751),(1849,1360130521396756497),(1850,9150404801458388541468),(1851,1085494517682217105),(1853,75264229273503114548084790),(1854,596758433823993266230007300240),(1855,247606446115877198397983440924),(1856,960671696029278924051612762146),(1857,1121528813870096557),(1858,7600770197484512739350),(1859,122407096840658888262115343),(1861,1008892638462214160),(1862,576512433712463889),(1863,1121528812259319953),(1864,16711590041),(1865,1058470171474780360),(1866,4722722302978362261521),(1867,9150404794861318774800),(1868,96723215973965199523192892),(1869,8043708243427744768027),(1870,113259361861647),(1871,1085496718316085393),(1872,11142761248912809738278),(1873,8855419025868774957083),(1874,13466420430076284846086),(1875,100948885029553636389298190),(1876,1121523862443753616),(1878,136905372786872),(1879,1058460275534078091),(1880,1932094270001618958),(1881,4722803383716654194714),(1882,981886983952621703),(1883,6863008500583537827867),(1885,1117021362931564587),(1886,14462490561363849658374),(1887,1612413468081176614),(1888,136905506594969),(1889,9150512902143969075257),(1890,103915124400186),(1891,1080962878159519856),(1892,3579091724402713559069),(1894,122407096840672632358789126),(1896,12765628834200420605963),(1897,128105185681579),(1898,13208386729564038815799),(1900,7626800101776549144912080545464376),(1901,1080992565912535083),(1902,927843788423381007),(1903,8670956114573656211590),(1905,86446239810705911780147224),(1906,981883686357368922),(1907,9150512885652569923662),(1908,9150422813660022513722),(1909,127558852329543),(1910,264947581558443103175456276494),(1911,9187573047673702678696),(1913,1040455772897853591),(1914,86446239720610825192595478),(1915,124806851911818),(1916,86447051521488347440865294),(1917,1058470170803527819),(1919,708167596529302829299073802262),(1920,38690090848697360352739384),(1921,8560244127685135614088),(1922,72846414748459278496555184),(1923,8043618117555973234715),(1924,8043618171433854951451),(1925,126457193234599),(1927,614088988508761394305948942386),(1929,86446239585475346231975958),(1931,8670987639219748421766),(1932,896339318646771018263444283420),(1933,133605360918667),(1934,130304208887976),(1935,9150675064174335721653),(1937,109412029908191688335450154),(1938,1288079523287638033),(1939,8486484144393913065499),(1940,581655),(1941,1837511533753065478),(1942,9150566911255912357917),(1943,981871590654828571),(1944,11142315349115366932497),(1945,14698340499),(1946,824256599484973113),(1950,986404880519848090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e24f8b2d0919 0x3cd2155c2cf1c19 0x66c5178aed084a 0x2a6c4c98343033e) (w 0x24343ae86b50212 0x10945f98e848743 0x293443249ff819e 0xb32526c85f107e)) (q (w 0x13ce167831f09e6 0x218255aca2f136e 0x90455a8a4d949a 0x27fc38a81d10b52) (w 0x15c43b787290212 0x2b7422e8b8906d6 0xe865f783430742 0xe824ffc2a50679))) (q (q (w 0x3f448984111e66 0xe860758951067e 0x29344db84f3069d 0x74438a85a90482) (w 0x2e244b3836b0ae2 0x1ad4394845d17de 0x24343b7848d0922 0xe8424f8343084a)) (q (w 0xcfc07580fd0212 0x13e419f846112a2 0x2ec2e141d181d6 0x1cec0a540b98172) (w 0xcfc53a8bb10686 0xe8627b81d101fa 0x1aa425789f71dc5 0x52c58d89671536)))) (q (q (q (w 0x117c2488343028a 0x199c0a98b2d08a2 0x13dc07e80eb0c1a 0x127c19f81d114ea) (w 0x74407e80b90742 0x51c0cf414b89ee 0x52c05c846513e6 0x51e07e81d109ee)) (q (w 0x17402d857b0ad9 0x51c07580fd120a 0x3aba07ec0fd0c3a 0x13b46bf41478876) (w 0x8ec2308eba8297 0xeac53c41538496 0x10ec20588b91d76 0x1ac3cd888708c2))) (q (q (w 0x214c5a18dd11cd6 0x1dbc3188729067e 0x1fdc0758895120e 0x22fc27c88b30686) (w 0x10ec70341d181fa 0x54e03881528743 0x8fc212c26b1911 0x22ac43b8ebb1e1e)) (q (w 0x1184429860d1376 0x5944db81190486 0xe8444380830602 0xcfc42981530f36) (w 0x241c30686311376 0x22ac43b882301d6 0x11443383430fee 0x22fc27c88b30e02))))) (q (q (q (q (w 0x258a0e8c1d101fa 0xeac58c84b304ca 0x51c20584f71172 0x1ac3cd88870876) (w 0x4845a18dd11cd6 0x1bd4319833f10a6 0x3ac483860d0c62 0x22540e883430fee)) (q (w 0x7446ea80fd0e02 0x102c2f383d6828f 0x221c2308d4b0876 0x2d0c735879b00d6) (w 0x26ec19f885302a6 0x2254483860d0c62 0x219c1a187f701d6 0x3f427c8147001a))) (q (q (w 0x54c67e814682a7 0x35e20a3c14718e2 0x39c4015415395b6 0xdac58e860683a3) (w 0x34ba257c02b0603 0x12bc0ac833f0686 0x1234248845d06fe 0x5dc75a44f381ea)) (q (w 0x24003802b0292 0x2dea0a4c4f3067e 0x1d1425e44f39332 0x124422e837f06d6) (w 0x52401580f5091a 0x1fa426e88788293 0x1cee1a186a99b82 0x52407a84910706)))) (q (q (q (w 0x10ac6ae89a08293 0x258e07a8cb292a3 0xc4248845d17b5 0x1fbc26e887e93ef) (w 0x1fcc26e8882949b 0x29e60ff88b694eb 0x2ad63cf84dd0f59 0x2b9e44684db0fdd)) (q (w 0x2bb644684d910fd 0x2cb644884d91105 0x201a5a1c4d90f19 0x170a5acc6cd09ba) (w 0x12da5b4c4651606 0x31c40d08bdb87a2 0x5242328b6909ee 0x1b3426d880a96d3))) (q (q (w 0x224426d87f297e3 0x10d62ea843497e7 0xac35482c91936 0x10325facb6901e6) (w 0x136c3cf4c4d80b2 0xb9435f4c5b8f5e 0x2a4a62fc60b0a4e 0x13a40154c6d8ba2)) (q (w 0x347e14b89a099fb 0x1cec0158bf519fa 0x2c1462f473b96d2 0xac07487a3049a) (w 0x52438086fd0dae 0x60419e4b69811a 0x360419f82f90c0a 0x66c39d8b69059a)))))) (q (q (q (q (q (w 0x6ac0d6819f035e 0x2d6473881490056 0xbe6799802b0292 0x1ddc54b8b670919) (w 0x2fc401586a901de 0x12da17cc14905f2 0x268422e8777934a 0x223c26d87f0934b)) (q (w 0x2da626d878c96cf 0x12f422e805518f9 0x2fc601583cd13ce 0x16340da822f181d) (w 0x163656e845d1712 0x13a42c683691719 0xcec0324b8d8056 0x61c064800f0266))) (q (q (w 0x1960068c13184e 0xf1c25e8133030d 0x349c03283a316f6 0x3a45c68c4f09d2) (w 0x1cec17c8bf10056 0xac5f6858c8193 0x13a432984908b1b 0x5240158bf10192)) (q (w 0xf1c25b40c985f2 0x2e3626e88848ca7 0x2fb63f884dd1101 0x33325c6cb8d0fe9) (w 0x11745844bf188a2 0x1cec27c8e5097eb 0x32617c80c907a2 0x23bc0748b6b0699)))) (q (q (q (w 0x1c3c62f874918b6 0x10e44d0808d118a 0x2b9c30584e90822 0x27b401586a917e6) (w 0x136c3fa42f98192 0x74417c470f9126 0x3652064c0c90d52 0xbe65f9824f16d2)) (q (w 0x32239dcce70ad9 0x2a2c01540c98686 0x4ec4124b698192 0xf1c0a084bc96d7) (w 0x210c26c8844878f 0x1aa45fa8aba981f 0x32467e844316d2 0x3cc2484c5b8056))) (q (q (w 0x33f4221838918b6 0x52401580c916d2 0x24fc12689748193 0x1440d08b1292eb) (w 0x1645b4c38108d6 0x119c5334c5b881a 0x1f8263ec3c716b2 0x2b72673c84309ba)) (q (w 0x7e40d446538ca6 0x352e43488810d92 0x1f2a5a1cb430f15 0x14826b0c7c909b2) (w 0x14ec1be8d6784fa 0x1e2c26e877c9adb 0x2f6e5ed8adc9af3 0xdac22e8f3316b2))))) (q (q (q (q (w 0x10dc221843d0d52 0x110e67e81490056 0x23f418f873d1aa9 0x349c57589531452) (w 0x2fb432981ff08ba 0x1aa4208802b0c16 0x3a44934d55849a 0x349c2b68187163a)) (q (w 0x12f422e805b0266 0x2d646aa83d1096e 0x1aa467e802b1e66 0x2342218a750292) (w 0x359a02dc33f19ce 0x26820a4c37d0746 0x318c4d0492788ba 0x16c064802b19fa))) (q (q (w 0xc7c40e808c98c7 0x180430288c50ae2 0x182c6318bf31c0a 0x10e422184110192) (w 0x110e0158cfd00b6 0x16c0648b4f1341 0xd0c221802b19fa 0x1f7c26e882c80b7)) (q (w 0x2d7456e40c980b6 0x16cc3528a3a8887 0x181c08485c5063e 0xfac58e84bd0c02) (w 0x9c40158ba706d6 0xc7c0848a3a89bb 0xd941f584af097a 0x33c1678d968d4b)))) (q (q (q (w 0x1a941b589651926 0x16d43a9869f0c66 0x163426e8a4d09da 0x2fb40648b8d04e2) (w 0x117455d845109f6 0x137667e802b0886 0xfac58e8bd70979 0x1a960158ba706d6)) (q (w 0x39c177803d020d 0xcd405781870016 0x12bc54984bd066e 0x2aec1b283eb18fa) (w 0x30640158cfd1a4e 0x23bc47b808c807b 0xb3c2e28ccd0ea6 0xdac1d18c930be6))) (q (q (w 0x16343528a4d007a 0x2fb45c684dd19ce 0x2aec53a845109f6 0x110c22e8d271af2) (w 0x2d6201ec02b19fa 0x12be25d8bdb0166 0x2aec22e8031091a 0x12ba26ec02b087a)) (q (w 0x12be018848d1656 0x3374352c1f50ad9 0x2cae01583eb163a 0x3245a7c2d70119) (w 0x17240cc8e3896bb 0x77412984ff0a4e 0x16642ca85b30b6a 0x1a6c34b8775144a))))))) (q (q (q (q (q (q (w 0x15c44b280cf1b2e 0x27c45c48c5916ba 0x35e42a984110c16 0x324138802b1a4e) (w 0x293c5954253971a 0x290234bc02b163a 0x17cc1678d970b8a 0x25941d18c93019e)) (q (w 0x9c4129869706d6 0x137453a80c9171a 0x33f4257845d08a2 0x24f40464253807a) (w 0x2ad4526824f0386 0x33c65880e70a42 0xdac4fb83a3073a 0x339c5e98c1b16b2))) (q (q (w 0x11746938d7904a6 0x13742578a7508ce 0xac3058cfd007a 0x2aec2c6403d8192) (w 0x181418f87608193 0x23bc47985eb0b8a 0x94e30587490e82 0xac01e89a519f9)) (q (w 0x1f7c26d882e807b 0x290c04644db80b6 0x137626d860b118a 0x3da2c6cb4f09b5) (w 0x12442fb802f020a 0xe04702846b1626 0x1afa235c6a900b6 0xb3c292808d1522)))) (q (q (q (w 0x182c70285f70be6 0x1cea34bc6a917e6 0xaec34c869b03ea 0x136c30581c305f2) (w 0x2c7a17ccae717e6 0x17ac3ae88d5119e 0x182c5a585c50902 0x13b4215858d1342)) (q (w 0x2b9c293870f16ce 0x2fcc4f684fb03d2 0x1aa40158cfd086e 0x11ac0e844db807a) (w 0x13ec67e843709b6 0x11ae01e802b0d52 0x137435d877516a1 0x182c70286010ae2))) (q (q (w 0x10dc5f984390822 0x27b4354802b19fa 0x94c2ca44db807a 0x104430585690ae2) (w 0x2b9c29384f90b1a 0x10dc5f989ed09b6 0x1aa4015846b19fa 0x2d8c3a44253807a)) (q (w 0x15c418f8595011a 0x122424086010c0a 0x149c12984030c16 0x27b42c684db15ce) (w 0x10dc5f989a10822 0xf4354802b19fa 0x94c34b81d084a7 0x33f420884370872))))) (q (q (q (q (w 0xf6015803d0d52 0x13a20e8c1830f7d 0xf4232802b0886 0x94c3bb84e884a7) (w 0x94e015803d08ca 0x12ba235c43712a1 0x94c01e8465124a 0xac2358cfc84a7)) (q (w 0xf412986a908d7 0x31b42c689ec895f 0x10c44d0845f1676 0xf43548cfd086e) (w 0x100c17c82530056 0x117c06784891676 0x10dc21c89a11a3e 0x1aa42578cfd0822))) (q (q (w 0xf6015803d04a6 0xea45028027039d 0x270a013c53b0a42 0x5a425c41cf820a) (w 0x1f44350884a84a7 0xf404681771162 0x70c4b042f98056 0x220426c888e895f)) (q (w 0x136e13489608973 0x2b7226ecb4d0079 0x22ba2c6c36908c6 0x154234bc839095e) (w 0x210a34cc19b0356 0x1d4434880514ae 0x5b42488a0d06da 0x2d0c02d8abd0682)))) (q (q (q (w 0x1a6e015803d02fa 0x136644284d91125 0x7fc74a8e9b0615 0x96462f46a9864a) (w 0x1cee09d8bd08e1f 0xf23a0cb571181 0x285c2df47618682 0x101a3bbc5f7159e)) (q (w 0x385441c48c18ac6 0x1c3a46ac82d0f06 0x303a387ccfd0822 0x1ad448a86a90682) (w 0x358404688210d53 0x182c2248b4302ee 0x2af467e803d0056 0xf249ecab900b6))) (q (q (w 0x1aa447b49a597f2 0x5dc0be8d611686 0xb6c0158b2d0c16 0xf4046805b157a) (w 0x1aa625c8ab9127a 0xac354817b157d 0x385c01e46a9807a 0x1ba43a58e12927b)) (q (w 0x21ac40486290d6a 0x36408b81150696 0x24bc350832501a6 0x38724f6c60b04e2) (w 0x18224f8c5cf0d0a 0x2aec2ec8685160e 0x18260158cfd00b6 0xbc44f884fb1641)))))) (q (q (q (q (q (w 0x17ec22683ef1a6e 0x2d0c12c86bf0a4a 0xb5467e841102fa 0x2cb455e8abf011a) (w 0x1aa449e860b0c12 0x27de02d802b007a 0x27dc5768bf11611 0x14943a585f30b8a)) (q (w 0x96447b86bf0d6a 0x27c426c8609165a 0x5f45a1808d05aa 0x182c354893d157e) (w 0x33f4208803d0056 0x12e602d8abd0972 0x1aa449e89f117c5 0x12e667e805b0972))) (q (q (w 0x213c354c4ed13d9 0x20e445a88af0faa 0x12e421b805b1176 0xac01e817719fa) (w 0x212c08b82f891ef 0xf40bb888d0fa2 0x1aa442942f98056 0x35d429388b90fb2)) (q (w 0x23dc015803d02ee 0x1aa43c249ed85f2 0x9643ca87990ef6 0x182c17c89ed0d7e) (w 0x33f425c84390822 0x23dc015803d02ee 0x20d438787828d53 0x16c47b86a9107a)))) (q (q (q (w 0x33f401584b90872 0x1e7408b86a08d53 0x1e9c3d787a50f76 0x7a423787610d52) (w 0x12e421b846b09f6 0x5dc02d893d07ce 0x26840158cfd007a 0x23401584b919fa)) (q (w 0x10ac21b843116f6 0x11ae67e802b0972 0x32225cc39d0911 0xac221846508ba) (w 0x94a064c46b19fa 0x117424684890806 0x10c4215803d06d6 0x11ac129ccfd0056))) (q (q (w 0x5b401e40c98192 0x26942a685fa8857 0xcf40d881ad05e2 0x4f430386010552) (w 0x2dec25e83ef16d6 0x119c21589651312 0x5f430484430b76 0x324129893d02ee)) (q (w 0x33f401e805b0056 0x93435f40c988d6 0xaa60e182f884a7 0x2b4a133c1f504cd) (w 0xfbc2b442f98af6 0x13d422f836b1312 0x259424680c90056 0xd5c5b9442b99fa))))) (q (q (q (q (w 0x34c06c81150326 0x9c43508cff0b6a 0x1d2c21584d9125e 0xbdc22886b50d2a) (w 0x1a6c607848d15da 0x23416a834102da 0x5dc0be8d611686 0xac2a9803d0c16)) (q (w 0x2afc02d8abd0192 0x2a9425e40d9927a 0xf40b5816d09ba 0x347a06cc0d90056) (w 0x33f406c803d02da 0x1c3c3d2442b8056 0x20f43c18839106a 0x36421c843700b6))) (q (q (w 0x99a221ccfd0056 0x15bc1f382a9063e 0x13e462784430c0a 0x2a64246806f0902) (w 0x2344d08a9102da 0x16c305893d0682 0x10e421b80c9007a 0x10ac67e802b01b2)) (q (w 0xac1e58aa68057 0xae01e80c901b2 0x133a01eca951051 0xa4248405b8056) (w 0xb5460f402d805a 0x1e9c3c2825901ae 0xac0c08183107e 0x3260158906811b)))) (q (q (q (w 0x2944af40d992fa 0xaa6015891084cf 0x31e2215c1750f09 0x3b92221c02b0386) (w 0x309a235c25d04b6 0x2d43ad44cf8a8a 0x13760bf87ac89b3 0x2242304c02b1389)) (q (w 0x1faa305c8790836 0x221a34dc8891cd6 0x2162350c8570c26 0x218a354c8950c26) (w 0x252a387c9db1be2 0xac486474b86fe 0x26a405a85c28eb7 0x26bc0b14761891a))) (q (q (w 0x15ec5d548f78056 0x1f9c20d87f2920f 0xd261268348921b 0x218a15fc5cf057d) (w 0x218a488c6150c32 0xf9c1a7492f928a 0x138e01584e2927b 0x2d924a2c02b136d)) (q (w 0xac72f495f8056 0x20f40888c3a934b 0xac3de87d90fee 0x1e4c0e18782936f) (w 0x217c2218828938b 0x37d469249db99f2 0x1a26015868893db 0x3bb24fbc0d719c5)))))))) (q (q (q (q (q (q (q (w 0x9746804a058056 0x11445974a0d84b6 0x124422886f2942f 0x682379c02b091a) (w 0x106c45a4a41825a 0x29060988a40949b 0x10041ff83b31499 0x35c6f54a4d8056)) (q (w 0xac41c87f30f72 0x1e0c06b877894af 0x2a9616b8ac094eb 0x2ad60e18dc50fdd) (w 0x8ea4dac02b1369 0x70c41c4ab995d6 0xac6dc4abd915e 0x1dc60158770957f))) (q (q (w 0x26be01589af1bd5 0x2b52560c02b16a9 0x34e43f84ad58056 0x2bb62bd860695cf) (w 0x58a595cd851ddd 0xac0b341638056 0x139e01584e682cf 0x25220b2c02b02c9)) (q (w 0xac25849498056 0x12b601584ac8963 0x12ca272c02b09c9 0xac4ac44b38056) (w 0xff601583fc92b3 0xfea1ffc02b07fd 0xac20043fb8056 0x242e015890a8803)))) (q (q (q (w 0x23c24bbc02b12ed 0xac56f48f18056 0x2bc60158af095bf 0x2c323afc02b0ebd) (w 0xac48f4b0d8056 0x1836015860c923f 0x1dca3b7c02b0edd 0xac5c947738056)) (q (w 0x2c2e0158b0a965b 0x2eda3a3c02b0e8d 0xac4894b2f8056 0x2d0e0158cae9227) (w 0x307224cc02b0931 0xac68a4b4f8056 0xc56015831496a3 0x30ea0aac02b02a9))) (q (q (w 0xac68e4b558056 0x2d760158dac96b3 0x1a8a5b1c02b1b95 0xac6de46a38056) (w 0x2a060158a8096cb 0x33d25b3c02b1c59 0xac4dc4b738056 0x2e360158e849373)) (q (w 0x1da25c9c02b1d65 0xac6f647698056 0x2f460158ec8976f 0x399a5e9c02b1819) (w 0xac6514bd78056 0x2fc60158e2697db 0x25a214cc02b0531 0xac78049698056))))) (q (q (q (q (w 0x1d0e015874297e7 0x3c4a606c02b1d4d 0xac77a4c0f8056 0x243e015890e983b) (w 0x3bfa60fc02b19c9 0xac6564c3b8056 0x3f601580fc98bf 0x2472631c02b1d19)) (q (w 0xac32b491d8056 0x3ae01580ea8caf 0x32525dfc02b177d 0xac3b54c6d8056) (w 0x2c060158b008ed7 0x28ba63cc02b1bd5 0xac0a34a2f8056 0x51e75880c88057))) (q (q (w 0x13a263ec1eb19f5 0x2d8c4134c95994e 0x15fc37585a696c7 0x1bae08489de8aff) (w 0x328e0b188e71b85 0x59a653c07302cd 0xb45b44cad80e2 0x32be3338ca6805b)) (q (w 0x12ca66ecf2907fd 0x12743654ce597ce 0xa9c1784ce7892e 0x33f64bf84e699eb) (w 0x34563038b1d0899 0x43c23d88d702c9 0x34e6043840c9a3b 0x6226aac1830fad)))) (q (q (q (w 0x1f5a033c09b00ce 0x227c2638d6182fe 0x35e60888d609aeb 0x1cf427283e90b31) (w 0xffa6bec4210e06 0xcfc1514dad8106 0x1392151c5f7059a 0xffa6dcc413098a)) (q (w 0x43c0b24dbd93ba 0x370e06886289b83 0x59a112c22518f9 0x1c0c27349439286) (w 0x2ac3614c7d8cba 0x75c11c4dcb88e6 0x11fc04f86c29ba3 0x7c0eb8a2c813f))) (q (q (w 0x8f411d80a3009a 0x199c4dd816702ca 0x119c57a447f852a 0x37762c38cfa945b) (w 0x2c9a669c58719a5 0x8b45744deb8bb2 0x33f417b422d967a 0x37b60ff88c299fb)) (q (w 0x19d2696c1df1a59 0x11fc1a64df19ba2 0x58a23fc8ef069e 0x2cc41514df58c62) (w 0x124424685fb073e 0x199c306439f85d6 0x26ce3ad89b29663 0x2c2a6fbc2411289)))))) (q (q (q (q (q (w 0x184c5174e0583fe 0x381e19f8850945f 0x1e1a469c24f11a5 0x26ac2074e13883e) (w 0x16d437884b29c2f 0x110622384408de3 0x2382223c1830f0d 0xda421e8c0b0a7a)) (q (w 0x151c6164c0b86ca 0x484088897a8a8f 0x389e0f387f692f7 0x12ca716c4ed1171) (w 0x6143cb46ef8dde 0x396675285789c73 0x397e370866702c9 0x36f60398dbd194d))) (q (q (w 0x39408380b10195 0x1232065c18f172e 0x440768a010162 0xefc0b74127824e) (w 0x63c2368ba4831f 0x36ea065c0cb024e 0x2792093cd050c32 0xfcc1e181ad018a)) (q (w 0x32c0c5818d00d2 0x1046f281271256 0x15142cf892b06d6 0x17ec2fb8a390a86) (w 0x278a034c9d51386 0x379409340c59516 0x10cc2a185870be6 0x161472981268197)))) (q (q (q (w 0x2a2c0f580cb06d6 0x17c463b80c500d2 0x32c1b585850b46 0x1a451c8a8b03d6) (w 0x8ac0934069818a 0x169c2a18e3a8197 0x31451c80690b52 0x227430b885a80d3)) (q (w 0x1a464d818f9222 0xb14342860480d3 0x176403785f7020a 0x1802162c70f189e) (w 0xa9409383f38b0e 0x17642fb8acf1516 0x181403482c5018a 0x1a416280c50bb2))) (q (q (w 0x214c309883e80d3 0x22fc5ca88b2818b 0x184c45f42c59172 0x186442f459f90ca) (w 0x185c43246859132 0x32c30349119176 0x226c30c88608197 0x334c152812693cb)) (q (w 0x20c430c88289403 0x29b46698126972b 0x185c6824c778c0e 0x9c44274e3b9d8e) (w 0x18141528e3a9ccf 0xbb42fe4e719412 0x186443242ed9bca 0x184c4304e79913e))))) (q (q (q (q (w 0x2cdc5004e859172 0x5944c24a0193c6 0x1ef430987a89d13 0x1f6430987c69d1b) (w 0x45c09089d102ee 0x213c30b883e9d2b 0x1f5430b87c69d37 0x216430b88909d4b)) (q (w 0x1fcc30b87e29d4f 0x181450085f69d57 0x31dc2c381271bca 0x13a44f1818f1d1e) (w 0x10e40c74a0180d2 0x1a650080690876 0x1a442b861910f5 0x115c13a86f09403))) (q (q (w 0x3ac639985788de3 0x396610181fb1cb1 0x3ace44b861910b9 0x1f1a378c1230de1) (w 0xba44b64eb58c32 0x16f414e80bd024e 0x1e3a14ec9e31396 0x1a403a8e9d0c32)) (q (w 0x282c4c7496d9402 0x199c3198e8916ea 0x171427685af0ea6 0x27942288109063e) (w 0x12dc25e86070c02 0x112c1f786b71782 0x1a431d8c411cf2 0x279231dc9e3031e)))) (q (q (q (w 0xc7c57f830b03fe 0x167a505c98f031e 0x3a54538459f992a 0x8641854a71818a) (w 0xf9c01e4c418442 0x20f43098828807b 0x5f4125879a9d13 0x3ae61a188389d2b)) (q (w 0x1a442b86171105 0x3b2e0c287a89d93 0x39c62fb8acf1ce1 0x592767c8610756) (w 0x1bde37b86670106 0x346c1fd85d91d9d 0x198c3c389811a4e 0x33c1b681631596))) (q (q (w 0x1c3c431848d0912 0x4440c784e90822 0x39c6738870e9d9f 0x34146938c8d030d) (w 0x282473885db0bb2 0x39c60c784e90e1e 0xdb45ce81cf0921 0x1e1c0c38acb039f)) (q (w 0x128c0af88631a4e 0x5340c784e90e1e 0xeac7384acb8222 0x128c03486570966) (w 0x11445658c4f0dee 0x57c0a681111d9e 0x7bc6c546f78e1e 0x2e744e189d9057e))))))) (q (q (q (q (q (q (w 0x277c1d9836d10c2 0x1c3c2518863168a 0x1a457184e90822 0x1bdc75281830f0e) (w 0x2f8c18041ef831e 0x2b8c0f7897b1c3a 0x128c27486f71d4a 0x7be0c7870f00d2)) (q (w 0x1cc65389dd07f9 0x349c4c48787019e 0x12ec274841108ba 0x3a9c0c784bd0756) (w 0x4cc4c942bf83de 0xc0607480f5030e 0x3a6c30282711915 0x12dc228813502b2))) (q (q (w 0x16cc1388e9a8def 0x264c2e2836b078e 0x41407385f71926 0xc0441486f7030e) (w 0x197c1b68a250922 0x349c3c38aef13be 0x24a4228845d1222 0x57c38784b71562)) (q (w 0x7bc27484111d4e 0xc0615f8109031e 0x17425a89970919 0x7bc75382bf0602) (w 0x11341ce8b7683df 0x5f4274806907d6 0x2a9c0f78eab031e 0x218215fc1ef1d56)))) (q (q (q (w 0x1a9c2b689811a36 0xc7c19e8309044e 0x45c1388a6d0c0e 0x3a9420888591d36) (w 0x2e741b6891102ee 0xafc5f1836b163a 0x7bc755817d0b76 0xd040c784e900d2)) (q (w 0x3aac0c7817b13e2 0xd0c414870f03de 0x3aaa180c1ef1d56 0xafc5f146a78686) (w 0xfac1b583a313b2 0x5f403485bb0602 0x63c27481ef1d56 0x73c4ef41ef8e1e))) (q (q (w 0x3aac3cb85bb1d46 0x1a40bd81850302 0x10440f786170e1e 0xffa0e7c18f09d2) (w 0x28ec75c42bf80ea 0xd0474d8325022e 0xafc75286e10c66 0x63c274841102ee)) (q (w 0xafe0f786171d4e 0x57409083371d35 0xafc755818713be 0x244423680b10176) (w 0x113458e83f11652 0x10443878965091a 0x185c3cb81cf1d4e 0x13a403485bb03de))))) (q (q (q (q (w 0x5b475542bf831e 0x1e5c15f80cf1b7a 0x185c0c784e90822 0xcd471d42bf83de) (w 0xc063878c190c0a 0x2dec15285831c75 0x2b3c38786050c02 0x10fc69385d90bee)) (q (w 0x63c274870f088a 0xba41178e3a87e3 0x2ca470e89f11846 0xafc1b68b9d1386) (w 0x1a40e783f10b76 0x73e0c784e90e1e 0x1bf456d85f100c9 0x3cc17380f51c76))) (q (q (w 0x4142748d270e1e 0x277c3534065831e 0x26241b684bd0212 0x104479980650922) (w 0x185c2748d270f2e 0x1960e7818f03de 0x26241b686eb0979 0x5ec0828eab0922)) (q (w 0x1e5c208806505e2 0x7bc30b84e91a4e 0x1c3c0c781cf1736 0x2dac5fc86fc80cb) (w 0x3a451d8838857f 0x10432f81071316 0x3aac0c38d2f15de 0x4240578e9b057e)))) (q (q (q (w 0x2ac418f833b066a 0x2c741f58607097a 0x176c226854d1c76 0x17dc2fd8c931222) (w 0x1c3c03480651386 0x13a46938797039e 0x1060f78617031e 0xf1c08380e70355)) (q (w 0x12f4558833d015e 0x113458e83eb0c0e 0xbbc2fd8c9303e2 0x63c27480690302) (w 0x1c3c56781b10366 0xcf44b28d1480cb 0x1a425e8b7502d2 0x2622057c18f09d2))) (q (q (w 0x6cc0c380af02da 0x13a469380650362 0x32bc3704065831e 0xeac4c483fd019e) (w 0x1bdc41c40af80e6 0x197c2488a2501ea 0x277c57781ab06da 0x12f455881090266)) (q (w 0x1940bb8eab015e 0x349c3cb81cf0822 0x7bc30b818f09d2 0x10456785cf1222) (w 0xc044ff40418e1e 0x181456d85f7159e 0x1a40208ae30bb2 0x10ba020c18f0e1e)))))) (q (q (q (q (q (w 0x1a1416a84ed0386 0x18643d88b9513ca 0x2be2288ba480cb 0x353c28982cf0c69) (w 0x217c58481c309da 0x1a443084fb1822 0x33c244836d0b56 0x25bc2f94169891a)) (q (w 0x1764643418f964e 0x2f940328168839f 0x12241b685ab17ba 0x73c5ca848d019e) (w 0x97a032c069031e 0x3ab46998e83180a 0x181c0328b09167a 0x1a40c785d9172e))) (q (q (w 0x16f2032c48d01e6 0x39e44ec85cf1c42 0x2d343544169992a 0x8ac2c48e7c839f) (w 0x181c2ec833d19a6 0x2ed4034860114da 0x12dc25d8a370256 0x394c2fe412b80d2)) (q (w 0x4ac02041ef9bca 0x13b453f412b93c6 0x2e842f986850b8a 0x13ec73c89e50ae2) (w 0x15ec1d589e313b2 0xbc62ec85f2857f 0x278c2c282bf06d6 0x18144ff85fc8603)))) (q (q (q (w 0x278c1b585d916ea 0x17cc4f143c782de 0x1a143a78b9487e3 0x2dd45d084cf131e) (w 0xfc42e285db024e 0x39e427d8301078e 0x161c2b889e313b2 0xc062bd89e50b0a)) (q (w 0x150c1e3c45d06d5 0x2bc02085850602 0x1092180c12b13c6 0x143c2b080a9009e) (w 0x24843968a0b060e 0xd443a987510c66 0x263c38b85af03fe 0xc7c19a84ed0422))) (q (q (w 0x39e42e289e5024e 0x20445e08a6d0c0e 0x315c62184f90d0a 0x14942a185450a72) (w 0x16921f8ceb313c6 0xff2212c6070456 0x168c2088c0512da 0x5bc3a883ab1302)) (q (w 0x17142ec833d0b66 0x2e5413886010c0e 0x263c2128127099e 0xfc44ec8e7903de) (w 0x104057812b0602 0x3aa2095c34113c6 0x181c2ec822b180a 0x1042d185a50c02))))) (q (q (q (q (w 0x17646a041ef93c6 0x1a459483018c02 0x7bc29c85430256 0x270a0f7c9e30082) (w 0x3b3214ec9e3053a 0x232c46484b306e2 0x1c6437a87570a1a 0x29fc395872f0b9a)) (q (w 0xa7473c84ed0ab6 0x17641468c19131e 0x49c34284f708de 0x150c2a2853906d6) (w 0x278c2f080410a4a 0x29fa1f8c9e50766 0x39e41d984ed04c6 0x146a131c9e313b2))) (q (q (w 0x98c3428deb16ae 0x27941f889d909f6 0x15c42c385850af6 0x278c057804103de) (w 0x30420f7c12b1322 0x181a131c57b09f6 0x7ac06543f18456 0x176c2fd82631a66)) (q (w 0x5a42d58b270a72 0x32e02089e303de 0x278c0f7806502d1 0x63a032c0410256) (w 0xecc2768a7f0b8a 0x1942b8857b13ca 0x7bc0b480cb0d0a 0x1a44f1812b1322)))) (q (q (q (w 0x13a2032c0af0082 0x321c02040af8b3a 0x2bc065c2f100ca 0x321a057c04100ca) (w 0x2aec59e412b9702 0x32c4e9860082d3 0x2be0208065015e 0x194057834114e1)) (q (w 0x3a142b8831f0766 0x10452a86010c0a 0x2e92065c0af0d52 0x1940208abb0902) (w 0x32e03284e90196 0x73c0f5c45d190d 0x10405780cb0946 0xecc354406580ca))) (q (q (w 0x1ca456e82c5015f 0x12042b8859d0a3e 0x1814303836d0cbe 0x1e6c19b8dbd194e) (w 0x321c2088449030e 0x1944e8806909d2 0x3a1402089e317de 0x31415d81b909f6)) (q (w 0x278c020859f1b2e 0x3a2474680d7007a 0x31d2065c06513a2 0x15ec27486070892) (w 0x167c6cb80c50196 0x274474680d713c6 0x104744803d00ca 0x73e21a8c868197))))))))) (q (q (q (q (q (q (q (q (w 0x2b7474280af07f9 0x198c240857b1302 0x1cc65386050c0e 0x11240c38787066e) (w 0x3142748c870822 0x2fbc0658d970c26 0xae413281cf0b3e 0xf402089e300d2)) (q (w 0x27447448e8d01ae 0x112427440af80ca 0x278c02087870197 0x329c065879a839f) (w 0x3a3406b804113c6 0x32e03289d11d12 0x329c0658613039d 0x35c057869d0c62))) (q (q (w 0x3a2403289d11d1a 0x29542408488815f 0xecc0e7ce850197 0x198c1b6898107fa) (w 0x1aa40888cd513be 0x321c03289d100e6 0x278c02084e90822 0xff44ee8aee83df)) (q (w 0x12ec1d58109058b 0x10440f7845d096e 0x1cc0f7c4e9190e 0x1944e887870f8e) (w 0x278c02081850302 0x6040f787d885e3 0xbc4309879b00e6 0x27444f18041030a)))) (q (q (q (w 0xdb40e741ef80ca 0x26041fe83ff0766 0x321c4e8894d0cc6 0x19419f80c50822) (w 0x278c0f780af09d2 0x184c3c340af8082 0x56430340c58f36 0x1aa422e84bb176a)) (q (w 0x61c0628073015e 0x7bc2748c870892 0x278c03289d100d2 0x397c1fe40af8082) (w 0x12ec1d58109018b 0x20c4c241cf896e 0x2bc0208c9500ca 0x1042a185a483df))) (q (q (w 0x161c21242f1815e 0x2bc2678c13024e 0x15ec72a44258082 0x10fe0848164885f) (w 0x8ac4f0863b18ed 0x16143038a6d024e 0x1174621836b09f2 0x109429c896f0d0a)) (q (w 0x10426781ef00d2 0x8ac1784425815e 0x304c09385870c0e 0x10426784250a86) (w 0xeac20042f1815e 0x42424884bd06da 0x26040b38165019e 0x10963a987510cce))))) (q (q (q (q (w 0x111656d8acf024d 0x1a14276897913c9 0x1042d784eb1822 0xa94222451f815e) (w 0x2792222c6050bee 0x49c3428c2b09da 0x2bc02083351822 0x2f9c2d9454d89d6)) (q (w 0x34922cecadf0b13 0x16bc177845114ce 0x263c19a854d024e 0x2e54167859d04e2) (w 0x1944c2842505e2 0x39e42ed85c503de 0xbc605784450b9e 0x10bc2288ccd13c9))) (q (q (w 0x150c4b7868509f2 0x10403485fb1d5a 0x7bc0328985084a 0x11142e78e790b8a) (w 0xafc28f442f815e 0x16145da836b08a2 0x10bc2f882f10c0e 0x17142ec85cf1cf2)) (q (w 0x1040348425088a 0x1944c281ef015e 0xafe0578041192a 0x27645908c2b09f5) (w 0x277420042f18a8a 0x279406b83b302ce 0x261c1b68991172a 0x17641778b9d190e)))) (q (q (q (w 0x7bc6158acf0bf6 0x6c40f384cf057e 0x1042a289d900ca 0x392c0934425815e) (w 0x10bc6f28cca885f 0x3962217c4250082 0x156c2b08bc91196 0x1ca438c83710de2)) (q (w 0x1c6c5028b4709da 0x48473c865f0cc2 0x263c1d9829d16ba 0x2e1c60c89e509ee) (w 0x7bc2c781b51bca 0xafc4c88065130a 0x14e43428525085e 0x2c2214ec0af0082))) (q (q (w 0x49c2c38b290602 0x1a42a18539053a 0xafc21280af0082 0x44475a89fc853b) (w 0x30bc5a343019322 0xc04057829d13b2 0x26140f782bf085e 0x28244f2430180ca)) (q (w 0x176418083ab0766 0x2bc02085870c02 0x2fb215fc2bf1322 0x2e544c782cf04e2) (w 0x304c60c85fd130e 0xafc0938de505da 0x2bc14e89d91cf2 0x1944c2842503de)))))) (q (q (q (q (q (w 0x49e6f5816880cb 0x1040578c9500c9 0x19620883fc8083 0x594331898109d2) (w 0x4ac50040af8766 0x10476480690d42 0x13a464385d9160e 0x3b2450080690d42)) (q (w 0x3a0c30340418082 0x176c1788da30b0e 0x301c1b54069964e 0x8b459e8d850b0a) (w 0xbc42ed80691472 0x2f82034cb271bd6 0x5a6020812b8eb6 0x176c68282cf0482))) (q (q (w 0x17ec2f98587166e 0xd3a0f7c5a90b46 0x1ca4287855d0462 0x1dc43b786b50e32) (w 0x17dc27682cf0eb6 0xdac4e585d919f6 0x1d9c6cf8d051b92 0x161c2c2857b1b0a)) (q (w 0x150c29280410ae2 0x254a14ec1ef0a8a 0xcfc2068d0100d6 0x14340e1836d1cf6) (w 0x1dc44dd87190a1e 0x13b429280410c1a 0x36143b389cb19f6 0x3614524800b0e16)))) (q (q (q (w 0x151400780111b42 0x7bc2a28dc90b1e 0x4614e85a70482 0x181a0f7c07102c9) (w 0x344414e801119a6 0xa762198c568023 0x1f32008c0690021 0x10442d88470f02)) (q (w 0x303c6518844857f 0x10b4583829c85db 0x2b4a008c0111c7a 0x257a14ec56907d6) (w 0x17dc1678c3f063e 0xc062678c9d1b46 0x172c12381bd16e5 0x7fc6a1856107c2))) (q (q (w 0x16c4135876f0e52 0x20144218771141e 0x1dc2212c88509da 0x1092217c5b1141e) (w 0x163c0ec8881067e 0x32746d1821110fe 0x173c27c85c5099e 0x10403488570602)) (q (w 0x33c24743018022 0xb3c2868b0d06da 0x1c642f985f70a4a 0x16d42e284510ee2) (w 0x283c43f82710b62 0x1a4180882d0ee2 0x368a212c0410022 0x10ce303833517f6))))) (q (q (q (q (w 0x176c2128843176a 0x1042e28b4f08a2 0x352a222c011110a 0xdac1d881d30716) (w 0x16142ad855d1b46 0x114c21985710b0e 0x201443e844510f2 0x210c2a9876f0e52)) (q (w 0x2d3c2ec85db084a 0x283c2e285b104d2 0x20b444280410ee2 0x143a1d8c0110602) (w 0xec42f985251b4a 0xc043b8871910fe 0xec6020801100d2 0x2f461f8335050d))) (q (q (w 0x16f42df8e911be6 0xc044e185cf0eee 0x13b41d844258022 0x154c27b8425110a) (w 0xec6034801110fe 0x441d88a551101 0x15146fb8d18884b 0x181c18f82271b46)) (q (w 0x215c52484250bb6 0xec4440857b0082 0x245c69044258022 0x15ec21284f91386) (w 0x1d6c35a83b11102 0x104034801110ae 0x1dc70c816280d3 0x10963ba87728763)))) (q (q (q (w 0x1662219cec310ad 0x1dd44ab444584b2 0x1a72247c7730256 0x18c40b2451f9bea) (w 0x1676041854d8192 0x2d522cfccf30edd 0x1044a245bb8222 0x17c64c087728b9b)) (q (w 0x1dca31ac43b0b4d 0x11fc306463b9546 0x198629e85a88cbf 0x17ea342c5150be5) (w 0x1dca34ec5f319ea 0x8d415d46a18e5a 0x24fc04186ec8d4f 0x2f414446a9849a))) (q (q (w 0x1bae21384e4817b 0x1892376c6171369 0x16b425946f18522 0x17142b887648b5b) (w 0x19a60ee86688def 0x13ea387c2af1c61 0xb6c48f471795da 0xd601d80348e37)) (q (w 0x181201dc347056d 0x22c206472b8bba 0x18ee1d9863a8117 0x20a2397c3351a69) (w 0xecc259474f91aa 0x1044a388588ea3 0x11c402586c28ea7 0x2e4c5a18b33014e))))))) (q (q (q (q (q (q (w 0x18c40b280190dea 0xe4c08787470192 0x217a238c6090552 0x7ec50f46c3963e) (w 0x59418580490032 0x262c06486310e8e 0x1cc16247778ede 0x106420a86ca858b)) (q (w 0x45c19287688833 0x235612c89449023 0xb12488c3250b99 0x22d44418d0f0766) (w 0xcd476349178f2e 0x1043b749478666 0x1a86350856092af 0x25b642982d7107d))) (q (q (w 0x2616020812b0fc5 0x213a3a9c7531089 0x281a4c3c8910242 0x2c2a4c7c1b10b0e) (w 0x93411c499184e2 0xd5c2ad8870932f 0x48467249d186a6 0x5e41a249d391ce)) (q (w 0x26e6e9809b0086 0x9044efc04116e5 0x26e41d81c30136 0x18344e7866713a5) (w 0xd0c3fa804112ae 0xe8402988930136 0x21441c1840b0756 0x26e20683811162)))) (q (q (q (w 0x1dc14a832303c5 0x4ac4a281c5037a 0x149412085110476 0x157c2b885a30b4e) (w 0x1dc438c81ff0d42 0x224a4f1c773133a 0x278c45b8a6b13a6 0x18344e787290cce)) (q (w 0x1fd4020886512ae 0xdb420583ab0686 0xe04458885109f2 0x10341c186e7013a) (w 0xb3c65088be93a7 0x96c0958ac119f6 0x14942d4824104ba 0x21943b887190a22))) (q (q (w 0x274c41d81c30082 0x10341c088b106da 0x318453c809a93a7 0x10341c084f913a6) (w 0x2a3c45f409b90a2 0xfb43b2836b13a7 0x181430385c50ae2 0x26944798775063e)) (q (w 0x10443287710ee6 0xddc04d88bb07db 0x10341c088b10816 0xddc1f6840a8137) (w 0xfb620683811162 0x22ea3b2cc051889 0x21941a1883b17ae 0x127c5cb87ba93c7))))) (q (q (q (q (w 0x171418f8481134e 0x178452a86071712 0x21941a1883b05ae 0x13424d3c9e30af6) (w 0x1394237863b075e 0x104460288850abe 0x16942d48dd30ae2 0x1b1c3aa84790a4a)) (q (w 0xd2c1908cc10cda 0x23cc3cc87030f02 0x91c3ad88ef0e52 0x1dc463182410486) (w 0x2b040ff860d0ede 0x207c45489a7116e 0xb5c020834110a2 0x278c43283431076))) (q (q (w 0x92c48887d68d8f 0x21440be879902ee 0x227c4d3c8650682 0xec54046c78d8e) (w 0x91c03d8081143a 0x2dcc221869f0486 0x21d445b81ff0c1a 0x11840e188511152)) (q (w 0x20ec1a084f91162 0x1a443280410686 0x303201dc6c7117e 0x36cc35a83ab0db6) (w 0x30141a7856d0f32 0xa9c27d8241044a 0x98c2d285a3059e 0x14e47568c11164e)))) (q (q (q (w 0x1a41fa803b1bd6 0x219402089a7113e 0x2c5a01dc6c7117e 0x89c2b542258c5e) (w 0xb544cd42638c0e 0x20ec0aa812b0fae 0x22ec12680410686 0x21941a088510076)) (q (w 0x22dc0ff8b728077 0x10432f415590a2 0x36240c1889e8c5f 0x181c2b885990836) (w 0x251439e831f13d6 0x197e02088850eb6 0x18ba363ce191075 0x166420883ed00d6))) (q (q (w 0x1cf418f86070ae2 0x22a443a875b128a 0x10401d87f5103e 0x359444943ed8cbe) (w 0xec3fa81090242 0xfb612683ec8c5f 0xfb445d843b0135 0x197e598894c8137)) (q (w 0xec3fa809b00d6 0x25ca04dc04110a2 0x29ac56684f90a2a 0x396a458c3a10876) (w 0x7c7048cb90642 0x8fc0b28243048e 0x1ad40ff89531216 0x18cc33389bb0eb6)))))) (q (q (q (q (q (w 0x33ea4cdc0410c1a 0x18d412e825b14da 0x102c1d5855f0ae2 0x1dbc394899b00d6) (w 0x224c45888b703fe 0x10ec1a282ad0136 0x1fd440f88a910ea 0x22ec02088510076)) (q (w 0xab44cd409b87da 0x266e1a280711163 0xb4c1918e3502c9 0x251433380dd05a2) (w 0x104306890b0256 0x278e067806e934f 0x386418483210c45 0x382474049e582c2))) (q (q (w 0x28744f28747161a 0x2796020860d0c66 0x22a443a899b116d 0x214401d87f5103e) (w 0x1fd24cdc09b0f32 0x18bc2a6803b00e2 0x266c020803b0fea 0x26e428809b0f32)) (q (w 0x12ea2a6c31f15d9 0x12f41b48d2915e6 0x1e643eb89070eca 0x92c4498109021e) (w 0x11fc73581650482 0x21d4041860d0cce 0xec3fa881f1152 0x18be44288bb0082)))) (q (q (q (w 0x1d9604188b10689 0xb4c03c807f13c9 0xd341a789a70646 0x22c6020875b0d6a) (w 0x76c15b82fd0695 0x1fd24cdc04103aa 0x22a440f803b0eca 0xfb431788b710ea)) (q (w 0x26e428809b110a 0x21921f6c1850f31 0x2d4c0b2409b8136 0x3942317c071084e) (w 0x35c58047658796 0x8961128dde934f 0x7b672681ed12e5 0x386a04bc097020d))) (q (q (w 0x106c3af49eb8482 0x1a0e29386828ebf 0x25da4f8c0830801 0xb5415d49fd80e2) (w 0x10be276842e9403 0x1df2502cdef1571 0x2262503c7f31682 0xc7c4d249f993f2)) (q (w 0x28761f58cc69417 0x223a212c4250b35 0x1040644a1f94ee 0x29c65488944946f) (w 0x220a53bc48108d9 0x29dc2fb4a7999e2 0x2a8e4d287f294ff 0x277663c89dd13e1))))) (q (q (q (q (w 0x2272553c0830fdd 0x13ea55ccd0f1ae6 0x2b2e58988db079e 0x21ec44d83b30189) (w 0x2c1e20f83fe95a7 0x17d258ec3951a59 0x1032173c2e70ba6 0x22ea2e9c40f07d6)) (q (w 0x10bc43245f5936a 0x10be020886110be 0x4259bc45d0975 0x118c2e04b4387ea) (w 0x34e446c44638baa 0x2d1e1268eda968b 0x377a5a6c3691ab9 0x18543754b538c2e))) (q (q (w 0x3f630880fc8dd7 0x2f6a329c9e70ca5 0x18546be4b6b93ce 0x956309825496eb) (w 0x317a5bbc15f1875 0x13fc3344b818c2a 0x89630c82248cd3 0x1afa5a2c0071689)) (q (w 0x183c3b546bf8c2e 0x2e561aa8dca8ed7 0x396230cc61918d9 0x8646f64b97832a) (w 0x94e30b82529737 0x2a9230bc24f0c5d 0x1041a646138c26 0x3f62f080fc869b)))) (q (q (q (w 0x2472307c60f17e5 0x18545df462f8082 0x2a960208b8c923b 0xe7a4edc04113b5) (w 0x104140439f81d2 0x185630a86168503 0x592269c61109a5 0x1846038824b11c6)) (q (w 0x1e121d8c3b102c9 0xccc6c2461782f2 0x29643ef48e3866a 0x2a2c4a884e894b3) (w 0x2e361c381a092a3 0x2e325d2c4ff0a1d 0x3c6c6ea8493026e 0x24c466f449388ca))) (q (q (w 0xc4e18984ba971b 0x2c4c1c0800700a1 0x323c205405196e2 0x132436448cd919a) (w 0x36ac78344c98996 0x36c409082c4976b 0xb163c783f51112 0x16602a80590979)) (q (w 0x168a26cc4d90b81 0x15f414e85a71da6 0x35c4174bbf958a 0xb944294bc98f5e) (w 0x4844214bdb8f4e 0x1d425f0c7e710f2 0x269c42347518242 0x1fac44488310f62)))))))) (q (q (q (q (q (q (q (w 0x2d74784816497c7 0x11a414285c296bb 0x226c1628846850b 0x9ea162c7eb10f6) (w 0x2fb615e82bb051e 0x1fda5f9c0e90319 0x25b44134bfb94b2 0x218c16b88bc92db)) (q (w 0x36343fb4c0f9072 0x131c2384c238fde 0x30ae5df82f888e3 0x219c3d4875f10c5) (w 0x1d7e42d885710be 0x1fcc3be82db16a1 0x1fbc3ef87f70f3e 0x2b4c4444b518fd6))) (q (q (w 0xe742254ad38fd6 0x16942d48585180a 0x21ec354889c8897 0x2b0445e46a98fd6) (w 0x22f2617c83910c6 0x8bc5944c3b923a 0x32a41fe422f9c3a 0x9643be4c3f8ab6)) (q (w 0x31f40b24c438fe6 0x1e1c49a883e988b 0x1f8c020885910ae 0x317e6f387ea926b) (w 0x31863f980831105 0x332a06cc04101b1 0x20643344c6d8bae 0xdac2ea8a868cd3)))) (q (q (q (w 0x20662748489073a 0x15ba543c24b0f19 0x15b263ac5691e3a 0x106c42b4bcf979e) (w 0x106c4274c7790c6 0x2cc0d085c298fb 0xf4424684bb129e 0x322e49484650062)) (q (w 0x323e3cf82e50fed 0x30a64ac0f31b05 0x313454e40c38726 0xa8a626c3771472) (w 0xbac248848d0a2e 0x290c45c451781d2 0x219a521c861106e 0x104431885f1932))) (q (q (w 0x32861d983fc9933 0x21140888dbf0f89 0x173c5674ca39b56 0x1f241928856959f) (w 0x32be0ff87689953 0x1e32663c3251349 0x2ce42a34ccd8306 0x149c3c945478af6)) (q (w 0x3adc4174ce58f36 0x33ce5678b2a99e3 0x21cc0208def08fd 0x33d6431881b114e) (w 0x1041a58b53181d 0x111620f84449a1f 0x193268ac24d0b31 0x1f1a326c92b18b6))))) (q (q (q (q (w 0xddc6244c5b85ca 0x221c61d88a09893 0x34960ba879a9877 0x316c3ce4d4b8fb2) (w 0x32e40fb862298b7 0x156a0fbc2d105a6 0x143a1eec3dd07ca 0x98a6a7c1df03ae)) (q (w 0xfbc57442638b06 0x24dc2cd4ae99a66 0x211a1cdc3990736 0x1f343f5885b1a3a) (w 0x2b3c1528b2a926f 0x34aa152ce1d1386 0x2efa54ac867152a 0x13b44254bbf9782))) (q (q (w 0x348c41b4d1d909a 0x34ae0ff893a9a47 0x27a6aec0410c19 0xaec00d8077072e) (w 0x25ac0b1810101fe 0x357433386550d3e 0x10427384e307c6 0x127c400885510ba)) (q (w 0x219c3d480d901ae 0x264a04fc03d1052 0x17c207fc0e301ce 0xf415d41018082) (w 0x19563408204872f 0x37ba152c22f0549 0x3b524b5c439086e 0x7c41d34d738a4e)))) (q (q (q (w 0xe9e0c0877883e3 0x375c23286b7096d 0x360e24f8b649afb 0x2d2a6c4cecb10b5) (w 0x12ca6c5c43b0902 0x10fc25e4d8d8242 0x88436a83b8887f 0x11fa1dcc50107c2)) (q (w 0x1fd43cc86d580e2 0x92c36a4dab90ea 0x1e5c03887f28dab 0x36f6548812a9b67) (w 0x24426dfc6d50c19 0x28e409c4dcb84b2 0x1e1c4a488628273 0x9345c04dd390b6))) (q (q (w 0x3d607a8aa89703 0x17e1e7805f0ad9 0x2d926ebcf0b0921 0x1dea6efc24d091e) (w 0x25fc5e14de5830a 0x4f44fd4de7927e 0x4de6ea8493026e 0x4f652584871351)) (q (w 0x2182249c0751941 0x27624d4c79504b2 0x361451a4ded8a72 0x174c1b54df39b0e) (w 0x123426c85f69beb 0x83226cc45f0ba2 0x10b470883c10afe 0x12e625c8b08841b)))))) (q (q (q (q (q (w 0x2b5c2df846918f5 0x4ec0d0457f8b9e 0x4dc25d80f101da 0x15fc70e413788ca) (w 0x17461c08df48aff 0x174256bce230fa5 0x122263dcb3b08be 0x35fc40b46858d0a)) (q (w 0x13926fac1950332 0x32fc71a47098e12 0x2d5416d89089bef 0x27dc3fa490981ae) (w 0x18de30f863693ef 0x39ba535c76514d5 0x2d563b9890b0e5a 0x384643282e50dd9))) (q (q (w 0x86c23e83950cd1 0x4ac48f890f0536 0x138c27383e312be 0x10443a881f01b2) (w 0x384424f886505ca 0xec3fa44e78f76 0x247e17d809a8cd3 0x37767478ddd0c69)) (q (w 0x309c41d834113ed 0x22143978cfb0a8a 0x22fc1208c191bba 0x22fe020891f10a2) (w 0xc544fbc33f1075 0x219448f8851117e 0x26a273c4e70f76 0xc5404dc83b067e)))) (q (q (q (w 0x1eec27388bb049a 0xc8c70344e790ca 0x105c36548bf90ca 0x339c15489130986) (w 0x247e064897d1b72 0x219412188bf1289 0xb8409548bf8082 0xec6d54c19848e)) (q (w 0x104454881f0c1a 0x309e43287990496 0x33ee172849f19f9 0x318a273c4e7184d) (w 0x1e644328c278082 0x33f616a809a98c7 0x318e43287bb18c6 0x39326eec16910c9))) (q (q (w 0x227c2248ddd0482 0x1042fa8c6309ce 0x21943dd8cfd10ca 0xb74195895e8beb) (w 0x1f5c086861b1972 0x59406880d50306 0x199c0418ce308fe 0xec3fa86d50f32)) (q (w 0x183440f88751152 0x1eec273889f0082 0x378404d4c6390ca 0x1eec020860d11de) (w 0x42c6aa4cfd90ca 0x188c30d80d10e8e 0x11fc45f807700fa 0xb5416e83471076))))) (q (q (q (q (w 0x1fd436a87991832 0x207c43a88a90076 0x21943dd80410c1a 0x22fe67e84e7113e) (w 0x2d56485823316a9 0x15c45aa80d70135 0x4ac45d82410c6a 0x221421c88bf136a)) (q (w 0x1fd436a879918c6 0x17d445b860d0076 0x207c3dd84e7113e 0x219402088a910ea) (w 0x219412583ec8077 0x5ec6d5409b8076 0x104454881f030a 0x183404d803b10ca))) (q (q (w 0x5fc01d409b8082 0xec4085861a8257 0x274a1d8c2d30c46 0xfb620889311bbe) (w 0x1f5c19683b113ed 0x324318803b02fe 0x1dc4da89a5052a 0x21d4306847f00fa)) (q (w 0x104454881f049a 0x1041f643b190ca 0x26c4d2831f113e 0x240470243ed90ca) (w 0x75c3118e090e8e 0xfb415088b702aa 0xa541d888510646 0x1dc03589b5134a)))) (q (q (q (w 0x11fc041888500fa 0x207c12688750c1a 0xec643280411152 0x2c640eb82b304cd) (w 0x2c0445488b702aa 0x34520aac04110a2 0x1cdc4e088c30846 0x130c0538e470c36)) (q (w 0x102c1d58b330966 0x2c0409081550aa6 0x32437a88510646 0x1dbc4c587730eea) (w 0xa5444f875b16ea 0x1dc03589b5134a 0x11fc041888500fa 0x26c12688750c1a))) (q (q (w 0x219402088a9103e 0x6a40eb8dfa82ab 0x29c25943ed8d02 0x32ec31384e78e8e) (w 0x154c20583ab07da 0x1dcc4ce80c90dea 0x1bc1cf80ea87db 0x33c06d883b1966)) (q (w 0x227c020811b0e8e 0x17d6449803b0136 0x8e42cb85570961 0x75c0ef84c70222) (w 0xfb445b81a9065e 0x1dd406486f5113e 0x269414a8773133a 0x1f403b806b136a))))))) (w 0x183423f8083110a 0x207c04d824d10ea 0x1abc43280411152 0xaac15505f6))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,136905372590158),(9,657604719695413264),(11,1188999232510689289),(19,8892371089404626256054),(21,74961887142624318423302241),(22,127007485714570),(24,1720455),(26,59847953079089831810809991),(27,1053962173465305238),(29,16241590386),(30,136351656902713),(32,129),(33,128103306305670),(40,127008761307318),(44,14698012811),(45,74960116142588953339854878),(47,1062978718636040331),(48,47193029763942231168648880212066566154),(50,1504317179809054734),(51,4543774787473436241304043255873672),(52,16712081486),(55,15503843478),(69,936862535235395729),(70,4564002721971301302157651260923935),(75,6789090952341408063631),(77,16242188402),(79,9150404799261512826911),(80,1085482420772519966),(86,111838108835827811588194388),(87,68006025366425663801868302),(92,133605830647955),(94,1089987120515678387),(97,3166841946426044148030950735741819418986127386),(98,2951834876848101343246),(99,133604958249113),(100,3506304),(101,132506923475142),(108,353),(117,74962256289190918019350625),(122,115462613950599),(126,1035928528602734689),(127,84122774093888),(128,335),(147,1121528814205984993),(148,73148498570856949995421830),(149,133051444240498),(151,133605360902291),(154,120410080764061),(155,8966158076146032754847),(156,614091105900292572029103235270),(158,601708682897543649348914659462),(162,981886983952629915),(163,576510782163099662),(164,127007620407479),(165,109412029908202684592807978),(169,134152902312092),(170,1000328699429032954332770041887),(171,153824247165813226898073070772647151149090),(177,157232243359766),(178,157232243359758),(179,157232243326990),(180,4362534960),(183,120410080534685),(184,1441214007528054809),(199,1121530463808798926),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(210,911232676960712175905661231149),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(227,10847144912192706764806),(228,1044962120432017577),(231,8080619704192298377230),(232,1013396787307986972),(236,132506923581613),(241,29922832695026112912244742),(243,1121528809910419486),(244,9150675063626660593871),(245,132506252435667),(246,132506923434153),(247,157232243359761),(248,128102769434758),(251,7870322672226120327016601966919714),(254,116562125750422),(258,10994736881380184383498),(260,1040418382992457758),(262,8892389103253648261258),(263,128654404575370),(267,3033037474736217297269997036726999103628779534),(270,819742553087410230),(274,4169450602749730758716),(278,1121528813870252205),(279,16712097965),(297,508963937866752056),(298,1441218405574451217),(303,101716705247376),(304,16107577488),(305,15772434605),(307,282280554095039643588122443799),(315,11289668611578937106450),(316,11289920813158069854226),(317,282270278373146871828672757766),(318,13289054375),(319,289712427268387664956875931682),(320,73448995856122863338127391),(322,133605830910099),(323,837769598330101906),(324,1089971177462849682),(325,1089973376486105234),(329,112443752355270242096283730),(331,16309198998),(332,2596448045215476163395107301294146),(334,8707921672962785812686),(335,1482931),(336,1058466322915647630),(337,9187428909396083916950),(338,2040051),(340,70375254491224),(341,833219261740056607),(351,11806925115755695177784),(353,136904768807138),(354,4746638510286148794878871739301968),(357,1044936279223894046),(364,1396182408629731369),(371,9187573055923462529205),(374,10552519497145680912406),(376,136905372786857),(377,136351858475181),(378,136351858475160),(379,1441222253865271313),(380,8892389113699881304268),(384,136905372393550),(393,120410617651387),(394,436884901674221593),(420,11806492730053185994808),(422,175926223011888),(433,14499591248083033849922),(441,1468216364308684806),(442,1468229558448218118),(459,93700901424933019733770262),(461,316946805495342236874246856718),(463,1121528264047124633),(464,1085487920612253835),(467,1013396237485015056),(472,8929210499716061470751),(474,2028466290842674116885172300431366),(476,2211005499581924213504224828604426),(477,12175328513094859710474),(478,12175328519691929477130),(483,120410684883144),(492,1053968764360220736),(494,1630361895557537869),(499,1116992773347090489),(504,15839142061),(505,16376537261),(509,1504246261309063238),(510,1504246261309063182),(511,1504246261309030414),(512,1504245711217672206),(524,123314603015258981840576578),(530,576522881690370096),(533,837756952401887248),(535,8929278100439850025010),(537,1117005969499996217),(538,16309199026),(543,1288149903507447822),(544,1121528814205804689),(545,576517380843585550),(546,111225898279994890541080593),(547,123705594740752),(549,72846340929954487597588656),(551,1080987070167130256),(556,1522266157712302098),(557,1522279351851835410),(560,132506923581626),(561,133605361361074),(565,8892312527214696603738),(568,2596396046595079620666413895901213),(572,931043344366741608341088698420),(573,11806492703664504176669),(575,8782600301256811104263359351218190),(583,38690090848689662831632432),(585,12322906976431257542673),(588,4722884455657577693222),(592,297135835857880420980431011864),(598,1558296054712647754),(599,11437526317884045189170),(600,1558296054712582170),(601,1558295504352788506),(604,126457931768014),(607,120410080493651),(608,120410617364555),(612,122407429003680743806222365),(614,123314123386407213708361757),(615,136905372393641),(617,2454456318477612327340725481234461),(618,1585333595798102089),(619,10551974491763392094230),(620,136905506857146),(621,93696215650149293718151206),(622,927827844632526872),(625,1585337444088905816),(626,1585337444088905808),(627,104576806173016543358828563),(631,194620672491619),(632,194621209395299),(633,75264487762128769931346074),(635,15705358563),(636,16242229475),(637,16242262243),(645,203417369329699),(651,1121524415823536281),(652,124807925784691),(655,170976138706966),(664,981870487184056384),(665,13282160193960348811304),(666,13282196222757367775272),(667,13282196226605859799080),(675,8966203116540755804329),(676,9187559539075454533801),(678,16175161405),(679,9150670557827942711496),(680,9150666051479267508390),(699,32947139713123221101887532),(700,1639371844329504812),(703,1121529913046155446),(708,1666395641519423511),(710,1094503367010066638),(718,70374046031898),(719,576524531696025650),(726,104576326593708772664172570),(733,10551947467966604615705),(741,33853944681719847509622818),(742,4362567728),(744,1040448076048302222),(745,113813212414094),(755,9150670554527864299720),(756,13289054361),(760,2744448),(762,73148867505738971525406739),(772,70375254491216),(773,8855419053355559501905),(774,3539072),(775,544997684231733304),(776,4722659249832853717009),(777,1042418959786412277015595376678),(778,4169450602746509213713),(779,837756952133451792),(780,4464621025927824416824),(781,14351864145614343323654),(782,1269907),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,14942159955973048975366),(788,15089733908562725388294),(789,15089887040847405711394),(790,3449143),(791,8929278100436763017254),(792,3514655),(793,3547451),(794,1085497266461343889),(795,9777071615334374522886),(796,2203913),(797,4722852930459380867114),(799,11142108172536653242382),(800,3350797),(801,3186959),(804,3514641),(805,3547409),(806,127007553347782),(807,3186967),(809,128657559011467),(810,14905446625006609326090),(811,104580717454789893650120730),(812,3514653),(813,1094503917571096746),(814,3383583),(815,576510784042164238),(816,1085494517749383337),(818,576504185093308433),(819,3547423),(820,16241279006),(821,14647165183078376472610),(822,14794739135668052885538),(823,3187043),(824,3187015),(825,8043600130098720235574),(826,50180425894264476946820392258879422498),(829,11031603344631304355874),(830,14647165200672710262850),(833,36574175471412439178207254),(834,1121530463137849554),(836,2482304),(838,38689795660247136882442254),(839,14352080331592878678034),(842,3383607),(843,767595368392434643754484768818),(844,74962256293718157952106630),(845,86446461225662594499076155),(846,1121523862779265176),(847,3547447),(848,576519582752784426),(849,576493741612089370),(850,129758144315435),(851,11437233557518913028111),(852,594278926303651131075743645738),(853,13872496542762679066649),(854,247606446115881701997610811420),(856,3350845),(857,80273610948709),(859,8265082710607321956496),(863,4169432579004432842800),(864,3318091),(865,108207346902780901425987648),(866,3318099),(867,7890456553809844866339234337972234),(868,14942313105852063088706),(869,15052993570294320398402),(870,711649014735487006),(873,3187019),(874,1072094763337013074249958809617),(875,1035908187906162790),(876,1080950232500273168),(877,3383631),(878,4722848418062922276878),(879,3514703),(883,1089951383434608754),(885,1585329197751697425),(886,7583834168),(887,1292583126337929242),(888,2312442301262406305528384630046738),(889,5534437603311664840718),(890,3514715),(891,7627097208897392872371151748735037),(893,247616118703174372530829410332),(894,1080944184179867760),(896,1116972981198831736),(898,3088737),(900,38689795660256485684412464),(901,1053922586415644778),(903,59822521210098784730594229708680224808),(906,15638012054),(907,133057082056892),(908,3449191),(909,4722911482202137485337),(916,3416427),(917,14295728309),(918,3481963),(919,16174768301),(925,129207314407563),(927,1085484072322023622),(928,1094501717742616780),(929,576522881690361873),(930,15101173963),(931,70370824765462),(933,13490135175),(934,1117021357562339383),(935,111230030769542853118722102),(936,104576031409769848825667615),(937,11806898094157930905656),(941,3383424),(943,614090803521236687583271452728),(944,1094498968359354550),(946,1058470171944542347),(947,98968060395688),(948,576493741612023834),(949,544997684231667760),(950,132502963200105),(951,3408000),(952,3440768),(953,3473536),(954,3481969),(955,1427393350175690777636576004053539818154704914),(960,11806492703664504242205),(977,684627416971264024),(1006,4722848418613416312911),(1021,819735405792378934),(1023,837749804301860922),(1025,123155973406774),(1027,927821796849270862),(1029,981864992377716826),(1031,38688024574646132289126426),(1032,4722776346173823598621),(1034,9150670554527931408584),(1036,8966131045201413103795),(1038,38689795678261536532955184),(1040,1441218405574565905),(1042,120410281820299),(1112,2028436574841048498591740620718111),(1120,8744815161659289624774),(1121,1639370194860736556),(1122,9664602161),(1123,12322934001327489499206),(1124,196819561537603),(1125,196819561537571),(1126,1067469673812541582),(1127,1720391),(1128,11584848044704326213661),(1129,1360149212691685393),(1130,576522879072960529),(1131,2629919),(1132,7674777888648294695046),(1133,127007486197902),(1134,9150621011627119288416),(1135,9150621011629736509529),(1136,9150670554528199868616),(1137,124807254859944),(1138,9150666047626010296409),(1139,1288079525166702614),(1140,708176663915671796788658708502),(1141,770202407363797126),(1142,1058459725644046478),(1143,3547457),(1144,38688024556625685324677134),(1145,3449209),(1146,3088705),(1147,2066283055127776673814),(1148,8264979067335235330075),(1149,1117024664621293736),(1150,3383599),(1151,12986944725439260139551),(1153,38689205305889981880049678),(1154,1085496712611577990),(1155,132506923376816),(1156,4464359791307088150553),(1157,70370824732686),(1158,8855364983771751915550),(1159,576527279736946744),(1160,35738087718941),(1161,70375254458448),(1162,3383611),(1163,4868357723079779336619114633617434),(1164,8855148803293056737310),(1165,120410416038027),(1166,62128917250127),(1167,1010197761372883686390122430489),(1168,3481959),(1169,5829855740962542395422),(1170,129207314825423),(1171,1013430326843285711),(1172,16309248202),(1173,13960339591),(1174,1116979029519302672),(1175,1080949679992578107),(1176,116562259992721),(1177,954876934080757899),(1178,8043708259925788590144),(1179,554653358480336202620706619406),(1180,269902968788123804504984715298),(1181,1360143716006101034),(1182,96723215973969597569703984),(1183,175929444278328),(1184,8855419025868775497821),(1185,216195873938522126),(1186,70373106745392),(1187,1080967826968477808),(1188,1585329197751664657),(1189,13288808583),(1190,1288079525166702606),(1191,98416425255046),(1192,133606368092367),(1193,1360145915297792014),(1194,91282533294887394091450382),(1195,416),(1196,124523824041332732282282032),(1197,1094477525801844870),(1198,981898531575742554),(1199,70373106745400),(1200,11437526296992653131814),(1201,13893034119),(1202,14027399318),(1203,8892366588004559020166),(1204,216195873938554894),(1205,123709085573169),(1206,1116994974383554617),(1207,128108541395150),(1208,2629947),(1209,132506923630800),(1210,508942495779176462),(1211,216193674915266574),(1212,132506923581642),(1213,851230361647308827),(1214,3514721),(1215,2892097),(1216,3481935),(1217,16711852201),(1218,86865177083934),(1219,8855419042361449373723),(1220,123709286867094),(1221,3416379),(1222,1292566082363932698),(1223,1117025214175510701),(1224,4722884429266077171738),(1225,80273610948672),(1226,1008886590141939808),(1227,1360149214235279398),(1228,120410416455834),(1229,792375319292005981896594251817),(1230,3481903),(1231,1396217593001721878),(1232,123709286916303),(1233,16710967353),(1234,7583834172),(1235,4722776342875020189721),(1236,1053921485226065969),(1237,70730204160228680669446282),(1238,1292563332980850710),(1239,2914837795464362057750),(1240,13577312604388730871887),(1241,576522881958805552),(1243,708176662587380121594640662619),(1244,576517380843634702),(1245,3547439),(1246,1035951071812124711),(1247,1117015865104793657),(1248,14315123807345938333762),(1249,16712097976),(1250,1035927979517337616),(1251,981871040697942032),(1252,132506722107597),(1253,136905506963634),(1254,1094504467595583658),(1255,3416411),(1256,199027308986435),(1258,136905372737720),(1259,114363102470286),(1260,16712098024),(1261,8486430115495793917994),(1262,355825057190371350),(1263,3221569574),(1264,132504909906065),(1265,15503843351),(1266,1115127105272572548936901141727481802067623942),(1267,120410617798795),(1268,8486340029205837258813),(1269,1085496718316085297),(1270,945855989319712920),(1271,13208413754460270542886),(1272,1504245711217672223),(1273,133605831172274),(1274,8633787858466026315806),(1276,8634112177563386011744),(1277,8966135553747634798738),(1278,216193674915266577),(1279,851282596570955932),(1280,11437274089914821189654),(1281,14295441555),(1282,11142914397691440136234),(1283,7464520993120554812133553014702110),(1284,15772237997),(1285,12684501057),(1286,8892168412026620747834),(1287,3449203),(1288,1035947773277192231),(1289,616564261504849560192244039702),(1290,113813010628743),(1291,10067009607),(1292,113812742193233),(1293,1085481323139809415),(1294,129206643695786),(1295,916146359274931756155043266610),(1296,264949393987766173110248816646),(1297,1612345298024710199),(1298,3416435),(1299,1360145915297710094),(1300,4722659249833994698766),(1301,1116976274834137143),(1302,1040451924338589843),(1303,66526359593016),(1304,1094495119666118810),(1305,120410818969754),(1306,1121528813870399654),(1307,428),(1308,132505379938511),(1309,11585073225236054728730),(1310,129207784136843),(1311,1058466322848465038),(1312,1022419930287661190),(1313,96723216208173270867722288),(1314,13577348635934461796369),(1315,132502963167313),(1316,132506923581610),(1317,1040455772025569414),(1318,827016490425324027076103684110),(1319,1933429),(1320,1998909),(1321,8634058074443668545626),(1322,16376537323),(1323,86447051359343370377756751),(1324,819742001720664094),(1325,127008760971399),(1326,13651108582383788974135),(1327,111830102944390724457275474),(1328,1666466566462398514),(1329,1666395091361349714),(1330,1540213),(1331,120410617634963),(1332,9187559539076864024783),(1333,1058470171944542394),(1334,1933493),(1335,13355929156955451023419),(1336,1080943083996586044),(1337,1998957),(1338,6715299469140554866704),(1339,1103514964244193426),(1340,131955220398129),(1341,1540205),(1342,892989),(1343,9187568539678109270162),(1344,576519580202524722),(1345,1085497268072161425),(1346,7018293135022669957784852675117087),(1347,981863889644298289),(1348,1121529913650462902),(1349,16175079631),(1350,1058466323049865370),(1351,16711852220),(1352,131951059542065),(1353,1121530463741853896),(1354,96723215838844014482128951),(1355,13893181590),(1356,123708951322774),(1357,114363102093451),(1358,132505044336841),(1359,14094131347),(1360,14698143891),(1361,1080950776350081054),(1362,113260301385750),(1363,1035914782559559695),(1364,115462613680263),(1365,851282596235452572),(1366,102261762555947),(1367,7748564838554048479296),(1368,14698496147),(1369,10670833718),(1370,8486213926214093299735),(1371,233649442471950),(1372,1080987069696835665),(1373,132506252378321),(1374,1080990366620844071),(1375,66526963794000),(1376,66524816007216),(1377,1933373),(1378,129207784546474),(1379,16309248150),(1380,129207314784410),(1381,8929264576999940276363),(1382,1058466322915647686),(1383,16712097961),(1384,819734300642762767),(1385,4746638510286148668743993016926222),(1386,576511335945879578),(1387,856725235101792191927217176635),(1388,127007620407462),(1389,1999021),(1390,1053962723422486732),(1391,2066283061724846407694),(1392,133605831123122),(1393,1080987619922919581),(1394,7505387856700126030729720984199195),(1395,8634058098081557733406),(1396,1121528813870227632),(1397,113260302041103),(1398,16175161532),(1399,1288072926217846801),(1400,1288061931101593622),(1401,7785453852792479875210),(1402,127007687565462),(1403,129207784661197),(1404,129207784562893),(1405,1085494518957400233),(1406,13577348635934797389872),(1407,1085496717980704954),(1408,576510784042164246),(1409,14094360755),(1410,1843281),(1411,12322933991431280402446),(1412,126457931743432),(1413,576493191252230170),(1414,576491542320398358),(1415,8301746486032659988614),(1416,1058466322915647623),(1417,127008761307302),(1418,1585329197751697487),(1419,13577312604388260962369),(1420,11585037213481465954335),(1421,133605830877365),(1422,297137347494756763937762803746),(1423,13208413754460270772294),(1424,136904701657257),(1425,1121523315976364201),(1426,1040455772629557383),(1427,136905574195431),(1428,16712098028),(1429,1121529909959033000),(1430,100957333674368742474727496),(1431,1504253408134668358),(1432,2351232),(1433,12765561280205473407007),(1434,500915750973232424705161973518060919259202),(1435,14698586266),(1436,16309387477),(1437,15503868111),(1438,1121528814205984976),(1439,235301998436383),(1440,111225898279992691517685777),(1441,16712081615),(1442,936862535235387531),(1443,8855491099952333332523),(1444,8634058125577939419334),(1445,134156526633164),(1446,133606770819285),(1447,576524531696156754),(1448,5030631862445970836599073125040158),(1449,175929444278332),(1451,127007821758663),(1452,827014676003959742973000204302),(1453,14697521179),(1454,10552519497145680912398),(1455,127007687368839),(1456,57491443542417847953778846112267059206),(1457,569508639837213501854170169392),(1458,66526963761232),(1459,576514084724932637),(1460,127007485673606),(1461,120410617774219),(1462,16376094877),(1463,1622039),(1464,1040455772629549190),(1465,70371965747238),(1466,1855545175393804336),(1467,10552519508142810456086),(1468,136905573720215),(1469,1121528264315732168),(1470,14698496027),(1471,14697455643),(1472,4169432588351825379393),(1473,14698561611),(1474,1228883),(1475,16175161525),(1476,136355684122836),(1477,14094033031),(1478,116562125267079),(1479,1765467133854670854),(1480,901329760518984575619112189995),(1481,576514084724908058),(1482,2028471242300489109506482273075206),(1483,2271899778879121177442568313651206),(1484,1639371844329496620),(1485,1639370192847331371),(1486,133055538430150),(1487,1085494518957547718),(1488,132506655146185),(1489,1012658830855501810954313785354),(1490,1612345298226266150),(1491,136904701657289),(1492,132506990485703),(1493,132506990485680),(1494,13288857753),(1495,1094504467595583690),(1496,16309305557),(1497,133605830860978),(1498,8043618171432042995739),(1499,4722659247633830428689),(1500,130305953980587),(1501,1378133375638200343),(1502,127558852591715),(1503,8892389113699075989684),(1504,1085496717980950733),(1505,1585329197751664719),(1506,1085494518957637836),(1507,1228871),(1508,8043600154838469697559),(1509,13318999609771288756258),(1510,1085494517883805879),(1511,8707921659766699933834),(1512,436884901942657053),(1513,1072082975572320985181528924174),(1514,127008761258150),(1515,66528037314615),(1516,15503376519),(1517,9150422813657874776121),(1518,132506923450569),(1519,133605830910133),(1520,8043708259925788049435),(1521,554663030920027897868583960672),(1522,133056410894537),(1523,679959),(1524,16175161461),(1525,14698102859),(1526,51509897194785923004818461721001803782),(1527,136355684163789),(1528,4722884429816101527578),(1529,1008906932449370256),(1530,1035948325114331336),(1531,136904768422005),(1532,15503450247),(1533,1116992773749678110),(1534,13651113095329265180691),(1535,9187564043226314096808),(1536,15503794326),(1537,1085496717980852429),(1538,132505379938449),(1539,1121523315976560841),(1540,15503646855),(1541,9150670557277851328681),(1542,12322861933837510909966),(1543,1117024661197946937),(1544,136905372786914),(1545,136904768413877),(1546,15839223981),(1547,15772115117),(1548,70373106589721),(1549,129207314784443),(1550,10552519497144875606038),(1551,62266542610603334072262678),(1552,911193692718559914615343013959),(1553,7626800098751578003513517774667806),(1554,15772000413),(1555,4362534929),(1556,136904701305001),(1557,8892389113699881304244),(1558,1085496718383653076),(1559,1117024661197946928),(1560,134156593750204),(1561,132502963200081),(1562,1121523866068074649),(1563,1094498968963309715),(1564,16376103021),(1565,9150666047629634240600),(1566,130306826453197),(1567,32644945174223510810738702),(1568,1414190210337841178),(1569,8855148803290908991518),(1570,38689205292379182997913614),(1571,127558852821199),(1572,1058462474557808839),(1573,1058470171944542378),(1574,1085484072322015371),(1575,136905305669845),(1576,1121528264047296712),(1577,1058459725174284427),(1578,136905641001160),(1579,136905037021384),(1580,1117025764267163848),(1581,702645112874147868),(1582,133055538389193),(1583,1008919576832638991),(1584,1080977170870697999),(1586,30226244894692669781499910),(1587,74962330121231250302075052),(1588,13208413748962376736809),(1589,52174511276858908223245567086349860904),(1590,16308936861),(1591,1058460275534053515),(1592,16308953235),(1593,1058460275534569670),(1594,1058470170803470504),(1595,1080977166776803392),(1596,157235464626198),(1597,1094501716937212046),(1598,8855274878243026100282),(1599,1338782651207984607975840436797446),(1600,13577348635934797389889),(1601,113808983597127),(1602,1044962120432017543),(1603,16175079636),(1604,255045873673483131460744527882),(1605,16309379291),(1606,136904701190297),(1607,9150296712868308394014),(1608,1121530463137489065),(1609,136903225057464),(1610,100615447625752),(1611,936862535436583047),(1612,111230326070596803785916464),(1613,15101231311),(1614,16711606453),(1615,16711647413),(1616,12322906976431257542670),(1617,8043618172539943247899),(1618,134156593733841),(1619,1288072926217814033),(1620,927827290380279867),(1621,1950089428668301334),(1622,157232243326993),(1623,576519580202524698),(1624,116009685147786),(1625,13892763783),(1626,2150183023526277184971203076702218),(1627,123615100291544634567647238),(1628,14315123796898967068706),(1629,122407096840658888262115334),(1630,1639371844329545772),(1631,11806492703664504217625),(1632,14905419607257672720418),(1633,819754099772031030),(1634,15839223965),(1635,62126769528861),(1636,8670924592677014536362),(1637,16376045725),(1638,1013429773462618128),(1639,1450157),(1640,13355929156954645700650),(1641,132505111339181),(1642,1288079523287638030),(1643,14698111123),(1644,14698586314),(1645,120410215104712),(1646,1504246261308645390),(1647,114363102011527),(1648,1080966174814453809),(1649,70374046031894),(1650,9150620967646654177296),(1651,123314123386405014953541657),(1652,8855274911783164182555),(1653,8080619762471717273746),(1654,12322934001327489499150),(1655,1612416766616289318),(1656,8043618185727237677083),(1657,136905506586796),(1658,15975961310915394265102),(1659,13577731441903123890273),(1660,113260301385743),(1661,38690090776627119984418833),(1663,11437499272096421175334),(1664,837768498281513018),(1665,810742502202261534),(1666,98967590600768),(1667,981843547941068864),(1668,87421442588700),(1669,1094503917571063974),(1670,129207784399021),(1671,11807033231835310596156),(1672,2039989),(1673,9150566928848098377817),(1674,13577380161132188794945),(1675,8265123232005697019962),(1676,132506923630768),(1677,12322906976431257542726),(1678,8634112156672665083962),(1679,1094498418536603798),(1680,136905507045564),(1681,8634112154473641828406),(1682,1116980129299365904),(1683,123709286916241),(1684,129207314391179),(1685,11142315362309506523184),(1686,297137347494716231541116469282),(1687,837756402579759239),(1688,12064621012759039246370),(1689,1121528814205984944),(1690,16174776493),(1691,16712040629),(1692,936862535235281035),(1693,128108608643282),(1694,12765628834750780792858),(1695,1414189110893436978),(1696,73148498570860252624437448),(1697,1630362445917470779),(1698,1062978719843827884),(1699,1085491219281461263),(1700,1058472916629209118),(1701,1116980126815584272),(1702,136902688170168),(1703,1612345298024603689),(1704,11142306355111057031182),(1705,12281397278),(1707,15772262588),(1708,8855364996965891448886),(1709,927841589400092687),(1710,432),(1711,134703866249397),(1712,1089955232194904092),(1713,13208386729564038815782),(1714,129207314800794),(1715,127558852591799),(1716,123705728958492),(1717,123705728958480),(1718,132506654941367),(1719,8855450578560132645008),(1720,65889888668765151050661916),(1721,108203325485551235583762487),(1722,73148276917160552180719707),(1723,9150639029324163661929),(1724,73145657443456244431183899),(1725,1116991675178483832),(1726,8966126546549923758224),(1727,13355924648408021327914),(1728,1117027414004105366),(1729,66526963695641),(1730,124806650757288),(1731,98967590600871),(1732,79721035989016),(1733,70730019710805641222783121),(1734,12765556771658043711519),(1735,16309248135),(1736,123615100178952994481725446),(1737,1012654900665982928595003260938),(1738,1080950781651591198),(1739,11437499272096421175318),(1740,1121521114201645228),(1741,4722776353871411855374),(1742,810742502202212376),(1743,1053941280395296874),(1744,98967590625448),(1745,927840490828922958),(1746,1035941176207327271),(1747,16174915772),(1748,132505379864764),(1750,1504246261309030431),(1751,136901546647657),(1752,8265123242997524987979),(1753,1080950781652107279),(1754,1053944579600334891),(1755,1720343),(1756,12987084341976249262157),(1757,1008905284121591904),(1758,1080943083996586040),(1759,38689315873756187317231633),(1760,1288061931101593614),(1761,1012654900665982928595003195398),(1762,8486186851288941322263),(1763,3357573160184251146254),(1764,1035926881885814886),(1765,508942495980429329),(1766,3948013095078022340625),(1767,1117019163639873575),(1768,1360118426768850985),(1769,12987588814957059964992),(1770,16309248154),(1771,126455112851606),(1772,15101141191),(1773,411077715929231053555777610326019267510278),(1775,4722911480553474228289),(1777,94018513068170),(1778,1013395688333213712),(1779,4169401058206027358264),(1780,355810761391726614),(1781,136905372786901),(1782,136905507086567),(1783,16107307057),(1784,50180425894265383714990096123265630242),(1785,9187564043223227007144),(1786,1630431714076123171),(1787,29231460130434678541798080343250570124468320149510),(1788,11806461196059701379097),(1789,91284894117785883143143462),(1790,114363102445583),(1791,1914089222441812010),(1792,129207314800787),(1793,299611716231621605807499042822),(1794,576519580135342106),(1796,117570471193471488694116358),(1797,1085497267669303441),(1798,436884902009831455),(1799,129206509478058),(1801,648580474184785984),(1802,13577312602188029632529),(1803,8634058125027579117706),(1804,117570471175457090184601610),(1805,1085496718316142761),(1806,16712097980),(1807,32342344752912628957028366),(1810,112443752355270242096021554),(1811,1085462078800461854),(1812,960671695881713977011655163933),(1813,13872496542763753201720),(1814,9150638968851158327395),(1815,1121528814205984849),(1816,891425031574052344718489354278),(1817,767614100285683726121861111835),(1819,117581244339748101895807014),(1820,1080987615895617552),(1823,503637843795665278203456558679590902759458),(1824,1121529913650503862),(1825,549957784193497929607120731413282958934050),(1826,136905305702613),(1827,14942159955973921456143),(1828,16309199036),(1829,16174653597),(1830,132506923434160),(1831,1085495068646301872),(1835,20106784481367164887935140564314718242),(1838,1085494517279621265),(1840,936862535235256395),(1841,492747478663925329136632426847865212829730),(1842,1010270902122921203043815292947),(1843,8855274888140710928435),(1844,487304290122605574901487157182466651111458),(1845,1288079526509109279),(1846,2028404388097315963407477214691343),(1849,1360130521396756497),(1850,9150404801458388541468),(1851,1085494517682217105),(1855,247606446115877198397983440924),(1857,1121528813870096557),(1859,122407096840658888262115343),(1861,1008892638462214160),(1863,1121528812259319953),(1864,16711590041),(1865,1058470171474780360),(1866,9150598457895323967537),(1867,9150404794861318774800),(1868,96723215973965199523192892),(1870,113259361861647),(1871,1085496718316085393),(1872,11142761248912809738278),(1878,136905372786872),(1879,1058460275534078091),(1880,1747458235386396716),(1884,131952066560054),(1885,1117021362931564587),(1886,14462490561363849658374),(1887,1612413468081176614),(1888,136905506594969),(1890,103915124400186),(1891,1080962878159519856),(1894,122407096840672632358789126),(1896,12765628834200420605963),(1898,13208386729564038815799),(1900,7626800101776549144912080545464376),(1901,1080992565912535083),(1902,927843788423381007),(1903,8670956114573656211590),(1906,981883686357368922),(1907,9150512885652569923662),(1908,9150422813660022513722),(1909,127558852329543),(1913,1040455772897853591),(1915,124806851911818),(1916,86447051521488347440865294),(1917,1058470170803527819),(1921,8560244127685135614088),(1922,72846414748459278496555184),(1931,8670987639219748421766),(1932,896339318646771018263444283420),(1935,9150675064174335721653),(1937,109412029908191688335450154),(1938,1288079523287638033),(1939,8486484144393913065499),(1940,581655),(1941,1837511533753065478),(1942,9150566911255912357917),(1943,981871590654828571),(1944,11142315349115366932497),(1945,14698340499),(1950,986404880519848090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269401d832d1ac1 0x391c449815510ca 0x20c44283b10bea 0x21d4306847f0b1e) (w 0x219402088a9049a 0xe644e04155903e 0x24c4212891308de 0x17d430d81550822)) (q (w 0x1dc03e88850762 0x18345ba847f0106 0x207c2c7824d0eb6 0x227c02088a910ea) (w 0x139a0aac8650136 0xcb606486f50236 0xec601d809b1ae9 0xddc3738a0306d5))) (q (q (w 0xe841df803b0706 0xe0e21d840d0816 0x224c1d88d790961 0xec20583ab0706) (w 0x10ec02080c90dea 0x35820aac1551176 0x324318803b19aa 0xe0e020815500d6)) (q (w 0xcac19f86c71971 0x21944548875103e 0x25c0588a668743 0x21441d08e0d059e) (w 0x5fc3eb810d1b82 0xec44f83831126 0x11fc04380890dce 0x22a440f860d10ea)))) (q (q (q (w 0x1ac0b2890b019e 0x18c4432809b02aa 0x18201dc0410192 0x330431e80c10656) (w 0x189c30d86cb099a 0xe3401084131b22 0x90c04189f107fa 0x224c5f5810d0146)) (q (w 0x42409587d70222 0x20c671847f02ca 0x18c436f803b110a 0x207c064860d0cb2) (w 0x227c02088a910ea 0xee048809b10ca 0x22a443a881f1b7d 0xec3cc88650082))) (q (q (w 0x127c30c403b8cd2 0x25e1f2893880c3 0xae204dcbb90c0d 0x1a7c06b874705fe) (w 0x370c67340b18c1a 0x257c17f8b0c8183 0x2052064c0410e8e 0x45c3e3412b86ca)) (q (w 0xd961d58ae482ab 0xe0e25d8451097a 0x19f413684550b69 0x172c39987350c36) (w 0x7742c8826d8af2 0xe44025801d043e 0x26ec6b1823f16e6 0x28943b989210c1a))))) (q (q (q (q (w 0x13b435083e10ede 0xec62d58c588743 0xfb63ce81830ef1 0x1e840bb8dbf0f3d) (w 0x12e222ac7b30f56 0x2a2c2748c8708be 0x15e61b38c4c89cf 0x19322fac4a907f9)) (q (w 0x19a621b863d8702 0xa1a2f8c5f11a35 0x123440c80b50592 0x10f421a845f053e) (w 0x1e9a05ac4e9190e 0x4842b8879d198a 0xecc0578c3f0222 0x1ebc17c87b709da))) (q (q (w 0xda405a84f90076 0x1e7c03987b50822 0x1eb427484490ef2 0x73a143cc871516) (w 0x1cc14382c988ba 0x2a2c3d684110f3e 0x321c27484490ef2 0x2a2c1b38bf4850f)) (q (w 0xd9c58446c7990e 0x9b2373cc871516 0x12412a855b0432 0x1cb41b783710996) (w 0x1f7436e88ef141e 0x18343b887730be2 0x9b61d984ed0d42 0xdbc26487570525)))) (q (q (q (w 0x17c43ee826d141e 0x13b437384510ee2 0x1b1c3d782f90f6e 0x5dc3ce80410f52) (w 0x10442248779050e 0x11bc54584e90f5a 0x1ed427c8c8706d2 0x163c3d987ab0f42)) (q (w 0x1e92136c0b50076 0x33c07981b9072e 0xdb434f84910a46 0x154c2f884fb0c1a) (w 0x5b46c042878082 0xa1c3db8b8714aa 0xa1c22a8186850f 0x1eb405a8c871bd6))) (q (q (w 0x1ea4020826d0cd2 0x2cc3d140918122 0x2cdc5b5848d0062 0x13a4643843d08ba) (w 0x104404887ae8063 0xc427484490ef2 0x1de46e5879c8063 0xc43dc817d02ee)) (q (w 0x2461a087a70f52 0x1ea401889a50f71 0x60c36a877884db 0x1e8413683250f3a) (w 0x1e7c3d487b30f56 0x1e9c020860d0122 0x10401e895e84db 0x51c16487ae850f)))))) (q (q (q (q (q (w 0x349c3d6879d0106 0x1e7c02084390306 0xa4e04884e90822 0x29ea164c2591365) (w 0x61c20882c9066e 0x10414984e90ef2 0x1ee413680910f52 0x337465340318062)) (q (w 0x15c4537409180e6 0xa4e685803a84db 0x2702164c1f719fd 0xea17cc4c3098a) (w 0x13641b5436f9c3a 0x10f6544803a872f 0x167a22ac9f30075 0x1326138899116b6))) (q (q (w 0x132e3c180731059 0x13663cd8073110d 0x18363fb8b650fd5 0xc2152c2a50075) (w 0x44447b466981ae 0x170e2e1803a8d8f 0xea05ac0b50075 0x283c71f458d8b1a)) (q (w 0x1dbe6708b628dcf 0xc26193826b0611 0x23ea3bcc0411661 0x168628d840d0b42) (w 0x10445c86dd1129 0x1e660c187d88dbb 0x242a332c0410cc9 0x310c4c247a18082)))) (q (q (q (w 0x1eae5fd87a38fc6 0x213c431892f1289 0x1042ce47bb8082 0xd2602083488b3b) (w 0x22d2212c0410849 0x1b0c43147d79aee 0x213c58f884a8d87 0x20564e6803a8feb)) (q (w 0x10424f8a650e35 0x206649187f68e37 0xa2a232c4650075 0x175c01d428b8b56) (w 0x16fe2df803a8baf 0xea2dec5bd0075 0x13d401d45c18b82 0x177e2d585de89eb))) (q (q (w 0x13ea40fc95b0075 0x16e401d44fb8b56 0x16de2db803a8b73 0xa221a7c041069d) (w 0x16ac23642898b56 0x138e02084e288db 0xea2e7c5cf0075 0x1042f645d58baa)) (q (w 0x17be02085ee8bdb 0xea2f5c0410bd5 0x11a401d445f88be 0x1666020859888d3) (w 0x165a2cac0410b29 0x10427245978082 0xa0e141803a89cb 0x166a1a5c0410695))))) (q (q (q (q (w 0x104478459b8082 0x13e62d584f89077 0x2c32154c0410551 0x2ca401d48518082) (w 0x21d659c803a90cb 0x2e22442cb4d0075 0x16ac5ce48938b56 0x22a65d8803a913f)) (q (w 0xea3adc0410eb5 0x1043b840c7818e 0x1dce02087728ee3 0x2c2a3eec0410fb9) (w 0x2b8401d48b78082 0x1d1e02087469177 0x2f9245fcbaf0075 0x31c401d48f18b56))) (q (q (w 0x23ee2d58c5c91ef 0x32fa480c5ab17dd 0x4bc01d490b8082 0x248e0208a28825f) (w 0x244a49cc9fb0075 0x28c401d49138082 0x11ee020847a928b 0x2d3a24cc0410931)) (q (w 0x1045a0495b8082 0x26d64e5803a9367 0x18224e5cd8f0075 0x348401d46098082) (w 0x274e5d9803a939b 0x1a8a4f9c5ab18cd 0x375401d46a38082 0x27ee5ef803a93ef)))) (q (q (q (w 0x2a02501c0411b35 0x270c01d4a298082 0x28c658d803a9387 0x11e2533ce410075) (w 0x1045b344798082 0x69602081a494df 0x16a32dc65b0075 0x10417b405b8082)) (q (w 0x26e602089b885ef 0x2e4a540c04119c5 0x1043b44a898082 0x2b860208bb68ed3) (w 0xea584c0411db1 0x10448142818502 0x2c2e0208bf09207 0x7a214cc0410531))) (q (q (w 0x16ac6c041e98b56 0x1d0e0208742961b 0x243a58dc5ab1e3d 0x10460f490f8082) (w 0x18be2d5862e9653 0xea075c04101d5 0x10d401d4b31986e 0x2c060208b00886b)) (q (w 0x4a259ccd1f0075 0x10401541298b56 0x2e605c803a8057 0x24f2221c0410885) (w 0x1d8401d493d8082 0x24a6494803a8ec3 0xea3a0c7410075 0x10456a46138c26))))))) (q (q (q (q (q (q (w 0x1a36020868c95ab 0x36e2046c0410119 0x10423f4b418082 0x2d362d58d4088ff) (w 0x1e024ecc9d90075 0x10434447818082 0x264602089908d13 0x269a3bbc0410eed)) (q (w 0x10474c49a78082 0x123e020848e969f 0x1a820a3c041028d 0x10431d46a18082) (w 0x11c602084708c77 0xea38bc5ab0e2d 0x254401d42e785ce 0x29fe2d58a7e92a3))) (q (q (w 0x281a217c5ab085d 0x1042cf4a078082 0x118e231803a8b3f 0x1842565c5ab1595) (w 0x16ac53b46118082 0x2d560208c4494ef 0xea117c22f0075 0x33cc01d4b2b9656)) (q (w 0x2d8e645803a96b7 0xea2a3c5470075 0x1045384b6798da 0x2046020881094e3) (w 0x257a46ac04111a9 0x10440e495f8082 0x11160208444903b 0x308a5b5c0411c09)))) (q (q (q (w 0x10432f4b738082 0x2b3e567803a8cbf 0x2f8a49bc041126d 0xa1401d4b898082) (w 0xe6e020839a850b 0xea521c0411485 0x392401d457f8afe 0x2e760208c189727)) (q (w 0x32ba5d7c0411b7d 0x10467d4bb18082 0x2ede0208dbc9767 0x377a384c0410e11) (w 0x10448f4bb98082 0x4f609e803a923f 0xea5efcc7b0075 0xa5c01d4ac7958e))) (q (q (w 0x1b5602086d4852f 0x34525f1cd7d0075 0x1046fb4be58082 0x2f62d580bc97df) (w 0xea2d5cded0075 0x1040584137826e 0xcb6020832c8163 0xe82407c041101d)) (q (w 0x139c01d43a18082 0x17c602085f089cf 0x13221cbc3970075 0x3b0401d40418082) (w 0x1326462823c8077 0x24ea462ce970f0d 0x1c940d485350432 0x166c1f483990d92))))) (q (q (q (q (w 0x208c3ba899d17ca 0x2fc612688ab10ee 0xc8c18282130699 0xb4c16882b10c46) (w 0x213a182c63311de 0x145c2fd492f925e 0x2fd6175839f0a2f 0x257a60cc25902d1)) (q (w 0x3cb44504c1f864a 0x273e4e789569847 0x257a61bc2d512bd 0x16146af4c3f863e) (w 0x37fa621c6070c0a 0x2112622c77309da 0x1d42626c8430c76 0x12644254c5988a2))) (q (q (w 0x27d46a14c5d909a 0x1cf2631c7ef0fe2 0xa6c2cf4c678eb6 0x3574319826b1a7e) (w 0x31c62938d6298db 0x2c762cc8b1d0b2d 0x21344258ed5104d 0x55e211815698f7)) (q (w 0x322e4148271085d 0x3892653ced51051 0x329c4304caf8eaa 0x24744214ca790be) (w 0x2daa65fc84f108e 0x29f42cc4cc584e2 0x33860bd803c99bb 0x2b72671c1090e8d)))) (q (q (q (w 0x24a423283eb16c6 0x33ee01e8c2699e7 0x1d6c2e6873d19b9 0x1e0c414841104b2) (w 0x337641c818309d2 0x1b7c27484110121 0x2a2c4168a370c62 0x60c0bb87830fbe)) (q (w 0x2bb441c4cdd99ba 0x342e75d830699fb 0x1dca68ac75b0d69 0x1adc4944d1f9242) (w 0x334c55d8a39180a 0x21d4303822b1756 0xabc2d84d218b0e 0x213468e8d6312be))) (q (q (w 0x283c38c884b107e 0x42425f4d418ee2 0x9c458585b3097f 0x171466983eb1a82) (w 0x315c2928771141e 0x89c27c8a490a86 0x161c303831f1d06 0x169456d8d210e5e)) (q (w 0x150e2c386070456 0x334e41f896d12bd 0x3aec43084af1159 0x334c13883071452) (w 0x11846ae869f0c66 0xcd418f82ad09f2 0x350669085431a6a 0x3aea6aacc3f1a69)))))) (q (q (q (q (q (w 0x18cc1838d5505ae 0x34d419a831f1aba 0x355669082710a86 0x21826afc2d70695) (w 0xc7c1388d551452 0xab46698d211a6a 0x150c69a8335063e 0x89c69d856a99a7)) (q (w 0x24041b584810b4a 0x35042c38a551756 0x150c69a822b19a6 0x6c45ff45439a42) (w 0x2e7e5d48b9e8363 0x2ea64298d2b1165 0x41a5d5c0711371 0x307c421410783e2))) (q (q (w 0x38920f8c8570f92 0x18ac3aa87270e1e 0x1c3e16882d30cda 0x1ff43878ac312bd) (w 0x161c108858f1092 0x1d563b88a0f0e32 0x70c669c2471cd1 0x163c0b481c3174a)) (q (w 0x34863b887190422 0x348438782af1749 0x17142d8819704d2 0x163c3aa83350c06) (w 0x283c38c85870422 0x305468e47558ee2 0x7642f085870eaa 0x305441f475589f2)))) (q (q (q (w 0x20fa3aac5870eaa 0x25b418f8ba592be 0x34862c38d35182a 0x34843aa8c151095) (w 0x2c2a3aac587055a 0x3c9c3e8885f064a 0x2924529870e9a43 0x45c0ca81f51116)) (q (w 0x1e0451d830705ae 0x13e4108858f064a 0x357431988ef04e2 0x34843b88a0f0e32) (w 0x294e2a18e4b0eaa 0x292430185c51915 0x264458581f5063e 0xab45298859022e))) (q (q (w 0x1d5427c85430b0e 0x1c3c27687d294a7 0x89c4af8a4905ae 0x1f1c3e78d35063e) (w 0x283c6908a530f82 0x13e43aa87710e32 0x150c72582110b1e 0x39d41208d328eab)) (q (w 0xafa529c95f0b9a 0x293c2d84c8b937e 0x1dc450784eb1a43 0x5560aa88589a77) (w 0x2b6c2e285eb05ae 0x149469d8a491d76 0x89c51d83070b4a 0x34d418f8e830456))))) (q (q (q (q (w 0x392c2c382fb04e2 0x23cc6ae86330eaa 0x1c5a113c5430ee2 0x34ee0d883079d06) (w 0x1ae44798a4f0bd5 0x214c4b6883f0696 0xd2a527c5a50a4a 0x293a47ac5eb11ea)) (q (w 0x305418f822b044e 0xab43aa8d3b1a6a 0xb5c47a42278b0e 0x1d546118a528eab) (w 0x150c15686090a62 0x10442d285251c96 0x14c62c3898f0b4e 0x14c4450875510b5))) (q (q (w 0x8bc2c385a50a4a 0xfc62c383f1044e 0xfc61f885c507e5 0x181c1158abb0b4d) (w 0x89c1f8858710ea 0x1672113c5871586 0x197c3ef422b8222 0x217a1f8c827105e)) (q (w 0x132458385090a42 0x10944dd86df0a4a 0x163c6f78d5d146e 0x165a1f9c787083e) (w 0x2d4c12686bb0eea 0x24e405c89f68a63 0x1fec0598ac68173 0x24a425d805d1396)))) (q (q (q (w 0x6143c1405d88ca 0x21d45cf836a8a87 0x23d627a8bc10af6 0x1ab249cc57b10c9) (w 0x2e0411081df052a 0x106c58b893f16a6 0x1c1c3ba870d11de 0xdb458347079786)) (q (w 0x293e5078770931f 0x1a72529c3231c7d 0x864102469d85e2 0x2aee13285be8433) (w 0x18224bfc97f069d 0xbac2fd415782ae 0x109c12c8598973f 0x2eae1278baa9783))) (q (q (w 0x323a5f9c4df17e5 0x36544c282cf0bee 0x120454584e90872 0x261607487e31936) (w 0x2a4c2fb82c71595 0x323c03042c7810e 0xb1c5f940618fee 0x32543f187f300c2)) (q (w 0x117c24080e90fd6 0x258c366898506ce 0x26140c64061816e 0x10ec69c42c781d2) (w 0x258c3668487058e 0x1cfa030c061016e 0x26d21b3c5791266 0x34e2160c9c30582)))))))) (q (q (q (q (q (q (q (w 0x13dc16049339262 0x2ee43fb42c181d6 0xb0431e83a313b2 0xdac23689331232) (w 0x1f8c1e183cd079e 0xd9c3f989850fd6 0x2dc4b186cd00c2 0x24c420442c1890e)) (q (w 0xb041638409810e 0x258c24386cd00c2 0x33c3d04061816e 0x1e82160c06b00c2) (w 0xb0420742c780e2 0x1bbe09086ee8583 0xcfc3c68785183a 0xb1c1d58013079a))) (q (q (w 0x2b645ef498588a2 0x261416049c39596 0x33c05b806112c6 0x1bbe37788e6930b) (w 0x2b2e42786ed107d 0x21c2068d8b1261 0xb041e783c3130a 0xf0e6fe87a0810f)) (q (w 0x1bbc405845d1262 0x2614043833f0ffe 0x33c4b182c10756 0x18603080b708a2) (w 0x3072043c2cf0dd9 0x121c03042c18ef2 0x1bbe548834c80c3 0x1c464c88c502d1)))) (q (q (q (w 0x10dc21c841112d6 0x1e524c2c75b0e7a 0x2f7e3c187931daa 0x152a5f9c24f13f9) (w 0xfc1d48a491656 0x6840d681af06d6 0x31cc07b819d0356 0x24c45c6863d1a72)) (q (w 0x117c2438061016e 0x152c2028f02807f 0x684482856f158a 0x2af21d4c19d0356) (w 0x3652202c23d0b32 0x1cf44dd84050f42 0x15b42b8875b1aba 0x22445088bf2880b))) (q (q (w 0x10122a5c7e90f1a 0xd9c02b84070822 0x1ac22f83a9079e 0xea627a8a4a80af) (w 0x23ac1e783a51991 0x33c02b808f11b2 0xea401f845f016e 0x15e030848701ce)) (q (w 0xfbc1b583a313b1 0x236447583cf0ada 0x121c02b845f011e 0x185202bc0e7007e) (w 0x2c043ff831d0212 0x15ac2df85ff0ae2 0x265440580130dfa 0x1b340ce81a1129e))))) (q (q (q (q (w 0x103c20683cf1472 0x2dc06780e700ae 0x15e01f845f090e 0x2d443b78b010a95) (w 0x7cc686800a811f 0x23c4fd826105ea 0x238c301400b887a 0x158c13082f503e6)) (q (w 0x2764005808f0b6e 0xa4c012803f019e 0xe8c51c840f005e 0x121c01485d306d6) (w 0x15c07b892b08be 0x1802005c0b700c2 0x295422740258ac6 0x29dc03080f71256))) (q (q (w 0x121c005889f016e 0x295422788d8807f 0x2dc53b803f01ce 0xfe243800b113e) (w 0x1cf40358a190b29 0x1d6c3d085710a4e 0x313c37e856b0e02 0x2da46e481a114aa)) (q (w 0x1b340d581ad035e 0x29dc06780e71bc6 0x121c005889f016e 0x960128b1280af) (w 0x1bb404f408f989e 0x244c4728819007a 0xb6c376885a813f 0x20c444e87b11142)))) (q (q (q (w 0x10ec207808f013e 0x3dc66f80290822 0x2dc53b806100ae 0xfc243800b113e) (w 0x121c01f8c531962 0xfe02c8a3e8017 0xfc0ce81a10add 0x2c51f83cb0052)) (q (w 0x1b32005c487016e 0x33c035802902ce 0x2eac009403f816e 0x1b343fd86fd0dae) (w 0x18c401f840e80af 0x284a02cc487146e 0x13b40e187f70a4a 0x36543f78a45084a))) (q (q (w 0x1df43f587f31232 0x1e6a047c7df0fe2 0x31c4292895b17ee 0x2eac3ca8bdf09da) (w 0x27e0e187710e32 0x27a0d6cdb302cd 0x357434f81c3133e 0x7ce1638792813f)) (q (w 0x7cc04f8ad10f41 0x18c4047809f835a 0x2dc43ad8a370e7a 0x1cfc02c80070812) (w 0x121c0308451019e 0x2c23284fb08ba 0x1144067809e80b3 0x32c45898a370c62)))))) (q (q (q (q (q (w 0x2c27d8059079a 0xf0a047c46500c2 0x121c067808f1472 0xfc206408f88ba) (w 0x23c4988a370c62 0x1641e6845d090e 0x256c2e28b4a807f 0x1fbc01489f51436)) (q (w 0x32c4589803f0d9a 0x1641df83cd06d6 0x1144232845d09f6 0x2dca01fc00b016e) (w 0x13dc4da87f714b2 0x1663f9875b0eba 0x23e13281c30579 0x357434f80cf00b2))) (q (q (w 0x18400587df0fde 0x33c04785be80b3 0x13dc02c85c50fbe 0x1843f78d5d0d3e) (w 0x17e43fb40598016 0x31c4292808f859e 0x29dc0e18ed50576 0x2dc06787f300b2)) (q (w 0x1c646ae869f0fe2 0x1843ef87ef0ee2 0x23a02cc00b007e 0x3b5415d85250bca) (w 0x29dc4fa895b0386 0x357434f87f108a2 0x1b32047c7710e32 0x117c1b38a391256)))) (q (q (q (w 0x33c3f78059011e 0xfc0058487016e 0x174202cc0610fbe 0x1934658802d15b2) (w 0xc0c347402d890e 0xaf405482f9051e 0x1a7c25984ad0576 0x28dc6ae86a10dea)) (q (w 0xe2c1d18c4709d6 0x236c2e881b90756 0x1f943f684511386 0x23e22f87e90fd6) (w 0x27e0dc86890479 0x27c29085250849 0xb4047806b1b2a 0x117c51c89310fe6))) (q (q (w 0x1843ef803f019e 0x1934208800b0fe2 0x7a2016c059090e 0xda427d88fb16f6) (w 0x29dc27d851b194a 0x164326802d113e 0xfc0058487016e 0x10ec5a78786805b)) (q (w 0x18145a48069063e 0x1c43ad86b51696 0x29dc1b483f50f42 0x18405b80cf113e) (w 0xb4005803f090e 0x1e244e28bec80b3 0x114568807100fa 0xcdc0ae408f85f6))))) (q (q (q (q (w 0x1ac04788db00a6 0x35743a387a10d3e 0xb4067817f0262 0x2dc030800701ee) (w 0x24cc0c5405380b2 0x121c02c845f00a6 0x18400380f70206 0x173c5494053816e)) (q (w 0x27e06783c2811f 0x27c22f89310581 0xb401f80cf00a6 0x385a029c48700b2) (w 0x121c06787a100d6 0x14c016800b007e 0x385c493840c8017 0xfe58780f6805b))) (q (q (w 0x18405b802d0052 0xfa016c00b090e 0x2dc005802900c2 0x2dc5b48056807f) (w 0x103421b843900c2 0x14e243803f0016 0x10444b5893d1931 0x1d6c35a873d086e)) (q (w 0x14c07380251526 0x10c44d084370902 0xb401f840d081e 0x2c24380611962) (w 0x2dc44c287a0804b 0x10dc21c84fb0f56 0x1f8c5fd86ec805b 0x1ac3d0803f8fe6)))) (q (q (q (w 0x117c01683cf081e 0x2d1400389a1086e 0x1840128487019e 0x121c5a2402d8016) (w 0x41453f4053804a 0x14c4d0845d08be 0x1c07b800b005a 0x2e05b8061004a)) (q (w 0xd0c005402582da 0xb616a81688017 0x1f8a029c1ff0885 0x15142fd405780b6) (w 0x1866018bbe80b3 0x28a430d83271c51 0x331413881150226 0x18a04fc1bb0382))) (q (q (w 0x18c40498165029e 0x190451b80638c92 0x14042ba85730d96 0x93c1cd84770b32) (w 0x28c31b8016816f 0x59404a8193003e 0x192c5e9823d02ce 0x2dc3a489bb0cce)) (q (w 0x364127894909ca 0x18c31c8038816f 0x166c11181e101f2 0x59c4a484e50b32) (w 0x25f439e8093012a 0x1a2c47e86490c62 0x18e40314039849e 0x252427280f9002e))))))) (q (q (q (q (q (q (w 0x254318897d02ce 0x234c0fc8a370c92 0xc1ac8039047a 0xe12780b706b6) (w 0x20aa00bc2b302d1 0x4044f84039867e 0x24e0ff86a080c7 0x256420835706a6)) (q (w 0x2de59d802500dd 0x1ca41fd8c3313a1 0xd4451b89570dbe 0x21da06cc55306a6) (w 0x10442b88ac1167a 0x1b7c39483fb13a2 0xd4c1a88a3712ae 0x36412088550aa6))) (q (q (w 0x357a06cc0b710d2 0xd5c52e40f98a9a 0x2dc434410386aa 0xd541a98d8c820b) (w 0x40e5278102822b 0x18e1a9835100c5 0x53e05b813190d2 0x5760a783410fc9)) (q (w 0x57427a82271a89 0x21c42bd80d910e2 0x210206cc10301b2 0x53c3f280d90682) (w 0x53e232892481b3 0x144a081c1031081 0xd440aec1c31a3e 0x21ba0b6c86f06ae)))) (q (q (q (w 0xd5c1a880d902ba 0xd5c1a88a2281b3 0x57405b886e82bb 0x1dc4031871910d2) (w 0x32d20c5c3410fca 0x72c14941ad842a 0x1e240be886c83c3 0x1f9420088c700ea)) (q (w 0xd443b980631302 0x36606c887306a6 0x2dc2081c18b0205 0x21c40b684f517f2) (w 0x62c15680950206 0x21aa0b6c0d910d2 0x1c7437a8115029e 0x21c405b886f02ba))) (q (q (w 0x5b43f280950206 0x62c42080d910d2 0x40e4e7811481b3 0x576420814f10d6) (w 0x16d20b6c52513b1 0xcfc04a418b949e 0x25643880d91056 0x26940f9c31f06dd)) (q (w 0x33c4ee88688447 0xd0c3f28ac702ba 0x20ac1a98351067e 0xe20aec09501b2) (w 0x11944f3403981b2 0x3641a1882a84c3 0x4541a187e48583 0x20ac0ae886b1082))))) (q (q (q (q (w 0x28dc37a833f01b2 0x1f9208ac0d91056 0x36441583430206 0xd541ab818a8207) (w 0x21c166415d822a 0x1e2421d851910e6 0x1ac03882a1147e 0x215416087e5022a)) (q (w 0x99421f80d91056 0x1f9459f815d0c62 0xf2c43688550582 0x2a32043c10310d6) (w 0x21c067800b19c6 0x36441582c10fca 0x21ac535810310d6 0x1f9409888410206))) (q (q (w 0x18c3f2400b8582 0xe400540638582 0x18c082400b812a 0x15c44b989d08073) (w 0x2e00584370b46 0x21cc58f85f310ed 0x1c6446485250016 0x256c3b887290b8a)) (q (w 0xd541ab835112ae 0x2e01c886f022a 0x2e005806310d1 0xea4149802f17b1) (w 0xe413e82928073 0x18e6ec836a8073 0x21e01c84f5158a 0xc3c2018ae30679)))) (q (q (q (w 0x1754302829f09d2 0x21c45d8a490b06 0xe427a88150cb6 0x60c2ea8152810f) (w 0xa7c1ce844d06d6 0x21c18c838109d2 0x21e01c85810af6 0x160404388bb00c5)) (q (w 0xa7201cc03909ea 0xe443a84e91342 0x47c0b2403989ea 0x364a043c07900c7) (w 0x2e8a04ac00b01a2 0x2540b187a10236 0x21743d4891f010e 0x199c3f1885b1002))) (q (q (w 0x170a06cc00b1aba 0x195c22884f70502 0x1f8c09084a30aa6 0x154c1ec86a08207) (w 0x45669384e8820b 0xfd44ed89cf0205 0x40e1d981ff020a 0x2b0c5d841058686)) (q (w 0x40a098c4a302aa 0x110c1fa8e9d02ea 0x7fc42f81051052 0x7fc31d85710262) (w 0x4c42b8863a8207 0x285c2da410583fe 0x235c1a741318a1a 0x2b0c1a6415382ca)))))) (q (q (q (q (q (w 0x62e20984e482bb 0x9f625e8ab10285 0x349a140caa71b49 0x342748ceb08ba) (w 0xa76454836a801b 0x337a150c4690339 0x26340b142c18876 0x25fc37542c78242)) (q (w 0x55e005815685eb 0x94412b86ad098e 0xd4e0778a2c86a3 0x87c12682470b95) (w 0x90c148862a86ab 0x247c428895f173a 0xd5e00582d5062a 0xa821accc0106d5))) (q (q (w 0x22fc1e4848d17b2 0x22a41ac8ac50b02 0x1ad468742a189ea 0x10cc37643598eb6) (w 0x20cc23f435b9106 0x20c11e8193002e 0x1dcc4ce8d5d1502 0x6144de43678016)) (q (w 0x1dac293841b0e9e 0x8f46e78ac1106a 0x9343b9899d0eea 0xe6e376803d06b6) (w 0x1dac20d81851061 0xf4126883d106a 0xe960c2803c8747 0x106c58a847717e1)))) (q (q (q (w 0xb4c1d289bf1876 0x1d474b83a317ae 0x1dcc37682950736 0xd6c1ac8a3712fa) (w 0x20403d861a8737 0x13470c407b8016 0x1fca040c00b0b3a 0xbf442780810682)) (q (w 0xa4465c807b047e 0xaec15b8ac1014a 0x20e455e88bd181e 0xd6c1cd88a71036) (w 0x1dcc4ce87710c5a 0xd04427408186b2 0xe8e1a0892e8737 0xd646078bb702ea))) (q (q (w 0x8fc02681648753 0xea401f8e191c8e 0x2941488cb91982 0x267431886970576) (w 0x28dc1ac8ac10c5a 0x229c55e87710ee6 0x303c45e88391036 0x278c3d043a98016)) (q (w 0x386414886228787 0x8d403b82bb056e 0x18b412182470786 0x229c3b883591582) (w 0x303c45e88391036 0x58a1e1c00b0752 0xf2600581671d0e 0x27ba1f7c17d0f09))))) (q (q (q (q (w 0x149c2f7440586da 0x10261ed836a880f 0x10c60f68b871b45 0x105c0438e1905f1) (w 0x28dc48982a90c62 0xe3c2f8443f8016 0x113600584e105f2 0x100430f8417171d)) (q (w 0x1e8436f80dd07fa 0x30aa227c00b146e 0x147c15c4487970e 0xbc1c38292895b) (w 0x26ac46d402f97b2 0xcfc52b88828527 0x39c07882930ef2 0xbc1c380070052))) (q (q (w 0x5d43cb402997b2 0x36b2149c7d501e3 0x50437e41018202 0x24bc4af413f827e) (w 0x8cc6e0451990c6 0x1eec3b486310a37 0x1f5442787f3146e 0x76c635451f925e)) (q (w 0x23bc319834d0696 0x152e12089228a8b 0x1fca2b1c61d0975 0x35c3f9456f8686) (w 0x289c73689de8b47 0x17460058773133a 0x22d22b1c4670ac5 0x37bc01645f989da)))) (q (q (q (w 0xe8c377402d90c6 0x1ad4431817902e6 0x3b415043a38eb6 0xbde16a82f681db) (w 0xb5417b87810525 0x20e43ad86b510c6 0xe6c1d187b90686 0xbde0058bae8527)) (q (w 0x213c4c382710959 0xe8e0c286688737 0x17fe1d98b911afd 0x1b8c043806d0851) (w 0x130c17c867d1c32 0x2c51044298016 0x187600586208c2b 0x189a002c00b0009))) (q (q (w 0x2c31446218016 0x18a60058b348c4f 0x1b2231bc00b0df5 0x2c4e046398016) (w 0x18f600586ca8c77 0x186a1b1c00b06c5 0x2c30f461b8016 0x19060058cba8c3f)) (q (w 0x3222324c00b196d 0x2c6ed464b8016 0x196e0058e468c9b 0x382233ec00b1c31) (w 0x2c2bb46898016 0x133600584cc8aef 0x9ea269c00b09a5 0x2c766427b8016))))))))) (q (q (q (q (q (q (q (q (w 0xa6600582988d1f 0x339a23fc00b08fd 0x2c5cb46978016 0x1b2e00587768d93) (w 0x22c2366c00b13c9 0x2c25046e38016 0x106600584188943 0x30a238c00b08e1)) (q (w 0x2c48f40c38016 0x1b5600586d48dd7 0x31fa377c00b17dd 0x2c1d046fb8016) (w 0xbe600582f88743 0x27a060c00b0181 0x32ac6ae400b8016 0x1c7641c8abd013f))) (q (q (w 0x27da39fc6b50695 0x27da09fc9cb027e 0x168a3a7c0cf19c6 0xb545db871d02fa) (w 0x168e431833f1072 0xb4318817d14ad 0x220c3dc8839146e 0x1ee42d180b7067e)) (q (w 0x2b040c28a908b47 0xcfc45e88631072 0xea22d1c5a3054a 0x1e5a1d4c33f011e) (w 0x61420887f30122 0xea23b7c4e902f6 0xea643180b706ee 0x2ae4526817518c1)))) (q (q (q (w 0x1f742f886df1282 0xe2415088b5146e 0xdb444e813f1122 0x124422883a91106) (w 0x2021c4c48d0b46 0xdf4152886301d6 0x12441d4889d0712 0x23c04043898b46)) (q (w 0xe24014833f06fe 0x4fc43184910752 0x170c1b68ebe8053 0x1c6415e82650912) (w 0x22bc55e87710c5a 0x20e40148025019e 0x1fca047c0b7067e 0xd5c54087b901ca))) (q (q (w 0x218c40d88a7113a 0xa4067813f1122 0x4fe04788831072 0x1fcc3dc817d0059) (w 0x1b7c09f8a810ede 0xa40678a370c62 0xb604788831072 0x3cc3f98c610f41)) (q (w 0xa4067808f005a 0xb60a68bb48053 0x29a2047c15f1945 0x57c59440f3886e) (w 0xd5e13a8b6a827f 0x1f8c42d80710005 0x3702001c78710c2 0xdfe41f87c70ef2))))) (q (q (q (q (w 0x18fc1a643898fc6 0x23bc4dd81650753 0x10de51b8d5d0c62 0x1f8a2d1cc5b0fb1) (w 0x1e5a31fc13b1546 0x18fc0848611134a 0x1dbe08787688c7f 0xc7c31f800310c5)) (q (w 0x28e449889a10c0e 0x117454d88cd0822 0x236c27c8a6b096e 0xd0c13083cd008a) (w 0xe48d8055067e 0x17341a582591d2d 0x24a2130cd5d11de 0x18fe1e6876509f2))) (q (q (w 0xf342058cd91471 0x2e23b2c91b00aa 0x50431f877789ee 0xc2a3c4c0031236) (w 0x36d44138d4314fa 0x18cc0848d23106e 0x5044ab87291aba 0x1e5e31f80031236)) (q (w 0x189c2948f2b0931 0x212c3fe8c7b0386 0x21823d5ccc5109e 0x21343e98b0b064a) (w 0x643cb80db0f56 0x1d1c318871902ca 0xfd43c48a370ee2 0x1d940998109008a)))) (q (q (q (w 0xc48d81410c7e 0x1f8466280b8808b 0x1d9627b87df0fe2 0x1d923c4c2730579) (w 0x424001863f008a 0x236c48d813b0282 0xe1e6891b00aa 0x6840018e011e2d)) (q (w 0x18ea022cab10006 0x2f1c4f740558c36 0xf361c38c848277 0x358a31fc24b1ce5) (w 0x17c10647659a3e 0x357202fc42d0afa 0xb3c4af420d88fe 0x15f60c18aea885b))) (q (q (w 0x147a3cbc1830ef9 0xac43a3451f99d2 0x283c38747ab8d46 0x5a427683231242) (w 0x2b042e687730ee2 0x1eee40d88a7116a 0x1f7616a80d70735 0x1a7c101899b0d99)) (q (w 0x35744c8865f0d6a 0x22bc3dd87e58eb6 0x1eee45a881b114e 0x2dc44187e50dc5) (w 0x22d440d88a70f76 0x1f94191895e8fcb 0x261c1cd80dd1122 0x2c2c42747e5909e)))))) (q (q (q (q (q (w 0x1b436c47fb930e 0x206c0b281630cfa 0x206c31189870ef2 0xdba36cc92f114e) (w 0x218c36c87b90fba 0x2ab443046d9863e 0x202e30d86228fbb 0x11658883cb0089)) (q (w 0x73a40ac1091321 0xe84622482b8836 0x38637580e09083 0x28ba42ace671071) (w 0x149416548699032 0x5a42128959059e 0xe6469642cb8eb6 0xd341a78bc3052a))) (q (q (w 0xb2a435c6b50e06 0x9c4484486d921a 0x28ec4b88d5e90df 0x21ce33e82f890e3) (w 0x115c31e83b70c4d 0x2b5454484b10032 0x1bd408881470e8e 0xce46214147946e)) (q (w 0x1fc08d862690ef 0x1bac04a87a10e8e 0x18c404387f91066 0xf7c3044095946e) (w 0x28dc36f841307fa 0x97612e866087bf 0x22c60b2807f16c1 0x30435881a3065d)))) (q (q (q (w 0x68e06a84c50d2e 0xdd41d686710c75 0x1c0c36d83ff07fa 0xd2c12881a309ca) (w 0x59c06a80fb069e 0x23bc3338087129a 0x106c481849d092e 0x14d42bb89b08347)) (q (w 0x21aa197c25704a2 0xeb62cd85990442 0x435a832f069a 0x1c8c0b283750cba) (w 0x18ec1b184a90ce2 0xff46508b4109ca 0x1b84386874907fe 0x106c24e84970346))) (q (q (w 0xb74148834a8003 0x34431041a384ee 0x125c24e857684ef 0x1d245e184e5162e) (w 0x20c126847f0e1a 0x182c1ff432f8836 0x48441f4363949a 0x17d455f44e590b2)) (q (w 0x59421488b08a6b 0x186c17c44298e8e 0xff400e838f0beb 0x21c08d84a907f6) (w 0x1b6e30f8ebc8d63 0x19f421f84950c75 0x1c8e51b8631010e 0x104c20b841b0851))))) (q (q (q (q (w 0x10a651b86f50c62 0x2a020e6c1cd14b5 0xc43d848b181ae 0x232632d81a8917f) (w 0x33aa466c61f0d9d 0x38e2328ac701c6 0x122246bc9310815 0x95c31148d988be)) (q (w 0x2396012848891b7 0x18f2475ca9706ee 0xbac28b49098c56 0xa26144831c8a2f) (w 0x17ea48dc07b0c45 0x2f1c1ff491f859e 0x1b7c42d885718ee 0x317c5694927946e))) (q (q (w 0x836126820c9253 0x24ae3a38be715a9 0xca433e82d90c45 0x264458583090092) (w 0x9c426b8dc1021e 0x39e0738aa88613 0x1c0c5808b410e45 0x1c8c3a344d78eb6)) (q (w 0x18c436f84c50d62 0x106c51b849b157e 0x229440b8881123a 0x1fc3244933916a) (w 0x244c523890e9283 0x253e18f8d5e9293 0x2b467f850709dd 0x1c4c26684c50d5a)))) (q (q (q (w 0x6a431586c50c72 0x9a42c482b88a0f 0x29942f581dd0a0e 0x1d6c3ae88a5102e) (w 0x357434f8957144a 0x86c18f84950936 0x164c2d488b48a0f 0x104412085eb0a4a)) (q (w 0xc7c283860914ca 0xab44308a4312be 0x17843ad875d0d6a 0x162608d87468a0f) (w 0x7600d801d0931 0x164e026804f0d41 0x37c20edc1db1ba1 0xc8c1a646c58646))) (q (q (w 0x25c627a848692d7 0x222233cc6210cf1 0x158c37e48f991f2 0x2fec30c87f292ff) (w 0x244a4c2c7e30fee 0x186c390498d8846 0x26ae17b878a933f 0x11fc3c3898f07e5)) (q (w 0x6e451b86df19ea 0x35744dd8def047a 0x263e0bf878487e7 0x27060ca8193047d) (w 0x20d441982991079 0x175c19c8c309387 0x5a43a68836939f 0x39ac42b49d18d42))))))) (q (q (q (q (q (q (w 0x2d1c11e49dd90b2 0xfdc25849e5847e 0x23c2ce43f78c12 0x2846172878093cf) (w 0x35ea50bc0cf0541 0xce419d834d13d6 0x15219ccaed063e 0x25243d0849500fe)) (q (w 0x5a426a82410e46 0x21243fe896d10a6 0x48408d8cf11682 0x21c4be88f909ca) (w 0x361202aca370c62 0x1c8a19dce4b14da 0x214c41389eb89aa 0x28dc4be8b411092))) (q (q (w 0x10fc33e844c9433 0x21c455883d1172 0x1232510ca370c62 0x2292516c83718b2) (w 0x28fe39984fd0bfe 0xa3430a80211405 0x21346808c4d0766 0x393433085710b0e)) (q (w 0x169e42483f50b4e 0x169a330c4950c79 0x14d412082470822 0x46c424885308fe) (w 0x2ddc4a688f909ca 0x1b7c31883f50b3a 0x26ec04189c1146e 0x1d540e345359aba)))) (q (q (q (w 0x19dc29985c70642 0x187c393863d1972 0x91c00f86270c36 0xef401089f08cef) (w 0xc0c72186c10c42 0x19dc51383bd847e 0x47408c82470486 0xf7c2ce8b770752)) (q (w 0x211442c889509aa 0x270429a888b1112 0x25f447789bb0106 0x357451286310dbe) (w 0x163c2828957146e 0x286442346c187ea 0xecc196861a8e4f 0x21c41988370c76))) (q (q (w 0x28fa3aaca370c62 0x13543aa84d70cfa 0x2d041fb8a210986 0x1d1c0438df512fa) (w 0x28dc318816500fe 0x28665c98da89407 0x181c2d2831f0a95 0xc7c6fc87ae8a97)) (q (w 0x1cc45c980c711de 0x15c42c28d4306d6 0x724275837d0a96 0x7fc29e8afb0106) (w 0x2d9c725888f1dca 0x36a20e4c3f512e2 0x33c5c9849106fa 0x357c064854b863e))))) (q (q (q (q (w 0x3574477882f05ae 0x216444a88450392 0x279c36085351112 0x14d60c287848393) (w 0x1e1412084490b4d 0xbdc23f82470236 0x2124041859d1502 0x72441f8d5d0ffa)) (q (w 0x1b06090859c8b4f 0xf9c3c045a78b4e 0x132c3e181850e63 0xbdc6668b5c8997) (w 0x18c444588090106 0x7242d38859146e 0x169e06782968393 0x1f2443b8b0d14a9))) (q (q (w 0x221c402887d09a6 0x10c24f3c747019e 0x21ec7058d47199e 0x197c5758a8313ce) (w 0x15ec0af884317c2 0x1e1473b8ec48863 0x134c3e282f715da 0x21243fe883f10a6)) (q (w 0x278c58049e7908e 0x10c454589e7147f 0xb8c0b444318392 0x196c0d48cc113cf) (w 0x2ec413a826b0646 0x357432f86331632 0x210c5f088871102 0x57c42b887d100a)))) (q (q (q (w 0x2642d04a478392 0x1e1421d83811e0a 0x21243fe883f05ee 0x10c427d8a4715f6) (w 0x2662188a47147e 0x215c44380f91059 0x75410186cc8703 0x264467f80dd0646)) (q (w 0x2c0432f88711582 0x221c440882d0866 0x21f4402884317c2 0x357434f815f10ae) (w 0x26421880b70b43 0x21dc58640998392 0x2c0c21a44318c0a 0x2944163487788be))) (q (q (w 0x124424480cf0b6e 0x14544e4836a858f 0x2782163c2c706fa 0x2e846d1836b04b6) (w 0x30141638a3115f6 0x37343c581ff10ee 0x25c4440884310ae 0x1a4a12dc1c90132)) (q (w 0x9a13cc2790cb6 0x2e4c6d4896506fa 0x257c064831f019e 0x26412d882d0866) (w 0x2dc0e4884310ae 0x9c05b8878804f 0x106c5dc40278392 0x726423884f0133)))))) (q (q (q (q (q (w 0xcb212dc84310a6 0x1b6c36981ff0776 0xc8c4dd86231be2 0x1f417282df05c6) (w 0x2c046ae8a8900ee 0x93410686ed134a 0x21f44028887058f 0xab428286c11106)) (q (w 0x167443d43bb8242 0xeee09083bb0da7 0x225444880991111 0x9c12d83bb10f2) (w 0x214413483508777 0x1254560872712be 0x209c4b68847109e 0x1ff465f884310a6))) (q (q (w 0x19f431149c99092 0xc8402482571463 0x1b8c32f8b010646 0x22f413886a3116e) (w 0x4844558823107a 0x135c24d843e948f 0x229c607839b09af 0x9c52388391036)) (q (w 0x178c5fe83b48737 0x142c2bb89b109fe 0xdb422885f1118e 0x33c1288491091a) (w 0x1b7c39e8a2500fe 0x182424d8495091e 0x1d6c4ab865f1602 0xe6c20d891d146e)))) (q (q (q (w 0x21ca1cdc027148e 0x9640a982f500da 0x32a424d817f0f16 0x21c430c84ad0f5a) (w 0x20b4219827110de 0x220c43e8805110e 0xeec4e481210736 0x95c36642f5804e)) (q (w 0x37432f8ac100f2 0x9c443884ad0646 0x203444b88a1113a 0xbd443d8831137e) (w 0xeec01389c90242 0x344c4e3875285eb 0x247416b88ef04b2 0x22244178d5d1582))) (q (q (w 0xbd443c88951122 0x83217ac0270776 0xe6e2ce8a8102c2 0x21243fe8843109e) (w 0x32a23a9c0270777 0x197c4778b530afa 0x1b04441815f1aba 0xbd43a9c0270ea6)) (q (w 0x15c42228ccc90e7 0x167418f808f0c0e 0x3574477889116a6 0x271e43c875b0e7a) (w 0xbd601382f510e6 0x21ce12c842712b1 0x1e124acc9e30e8d 0x2dc17a49c985ee))))) (q (q (q (q (w 0x2c74261857685eb 0x108c386874909c6 0x1c361268b5508fe 0x278e28f81831b65) (w 0xc943ccc7990f35 0x25b430c8846948f 0x167442b4a4d90a6 0x216252dc4e514af)) (q (w 0x28fe52d883f147e 0x135c58042f585ea 0x261c2ce888289af 0x19a2534c02714bb) (w 0x21ac2cd4a7f9c72 0x1b04429486b8836 0x1b7c3584a8d910e 0x28dc48e86090cce))) (q (q (w 0x211c20d859d1aba 0x2a4e36088490ffa 0x210c5f082c710f5 0x2a34549887d100a) (w 0xb1e156850502be 0x22243058bb91129 0xa441a842c7858e 0x2b044af8851092a)) (q (w 0x1ff4424891d0e4e 0x25b4423882710a6 0x208c50b8a20951b 0x1d543a88932942f) (w 0xa842468df508a2 0x2c5423b8a1709aa 0x1fc090891d1512 0x1c0c58080cf0cbe)))) (q (q (q (w 0x1d5651b86f50eb6 0x19f4191832111b5 0x26fc418895f02d2 0x1ca43aa880d112e) (w 0x197c580895700f2 0xbd453482c7151a 0x29a4163835b004e 0xdb459742f5804e)) (q (w 0x33c19284911ae2 0x257c36f849b092a 0x28dc48e86090192 0x20bc30582d7108a) (w 0xbd443c88951112 0xb1e5348027058e 0xb1c01389c70ea6 0x189c374845a804f))) (q (q (w 0x2dc01342c788e6 0x13fc2808596804f 0x116e0ff8df085eb 0x28fa239cc1f0f85) (w 0x2dfc6064027804e 0x211c3c2859d00e6 0x1ba651b86df1086 0x47408c86770779)) (q (w 0x27043d08a370dbe 0x90c1238d5d1376 0x1e4426a83df0b3a 0x92c3c7878b0f36) (w 0x28943748aeb086e 0x57c3ad89570e06 0x9c2a984a30a0a 0x120425d43bd8b1e)))))))) (q (q (q (q (q (q (q (w 0x2404483836b14aa 0x42476e847f0482 0x21243fe88430b3a 0x1da2374cd5d02be) (w 0x173408481650466 0x181c240831f0976 0x15ec541836b14aa 0x1ba46ae86671202)) (q (w 0xd9a1dec027077a 0x2bac21b46e98482 0x1d5631086808ea7 0x28dc33386df0121) (w 0x167444348db9aba 0x271e1de825a9267 0x1d6c435c73d10d5 0x22f441185050646))) (q (q (w 0x18dc0878c40942f 0xe6423b83e90aee 0x25f42cd8b151786 0x1aec35e89150eea) (w 0x285c5a9881d0d6a 0x106c45585530946 0x207645e824d117a 0x24564e38083086d)) (q (w 0x13bc66085c912b5 0x5432486210e26 0x12ec69484510dfa 0x42408e811919d2) (w 0x206c0af85530a0a 0x24542ce8563114e 0x2644e383bd004e 0x271c1de8027103a)))) (q (q (q (w 0x22f412686e2903b 0x24564558823107a 0x1d1c05385c717f9 0x18ac344861b0c7a) (w 0x1dc1918a250c46 0xb8c210842300fa 0x8344d2895705be 0x221c2e3c6ed1772)) (q (w 0x2074441887d100a 0xe6a40ec9c7077a 0x21ec44e8897101a 0xef61de881d12b7) (w 0x13d457b88a90e81 0xef44e3c027103b 0x1e403f86cc877b 0x1b8c3d0825104ae))) (q (q (w 0x1ad44b5886a942f 0xef605b83bc92d7 0x224a510cb7d0b39 0x12dc22e8a3f8af6) (w 0x1b441ba4a69804e 0x27c41bac0210c92 0x28dc38186df09aa 0x20042ce8a810eb6)) (q (w 0x119c4c9464990ae 0x29a41d586489507 0x216c433883f0a0a 0x192601388f5077a) (w 0x17a62f4836d0201 0x3fc2468bd91505 0x20a418487c71a52 0x18b431987a90bd2))))) (q (q (q (q (w 0x1dc46ae849f0c62 0x2004013891d146e 0x31dc433883f10ba 0x215c324886310b6) (w 0xc2605b89c7077a 0x2a021deccd9190d 0x35b44038af31b6e 0xf141e88f331812)) (q (w 0x52427443bd877a 0xc2425b845d0762 0x66c2a84149804e 0x3ccc6048edf0342) (w 0xc241de814907a2 0x2cc0834149804e 0x33ac69785a505e6 0x5645558187067a))) (q (q (w 0x120424184490976 0x29545c3860709d2 0x9c184857b147e 0x214a059c14902be) (w 0x2b62083c887122a 0x26241d883d11962 0x13a459b84bd0976 0x34332878482b3)) (q (w 0x2a7a006c10902be 0x3413e8143096a 0x209c0af808d02b2 0x9c1848843109e) (w 0x257a006c1490166 0x20e41928261074a 0x19946f2408d8f86 0x21c443783250062)))) (q (q (q (w 0x21bc018408d811a 0x21c20a1ccdd0302 0x50c046882d1952 0xc2400681590212) (w 0x5240598107004e 0xdd2006c0b7138e 0xeac1fe89f1071a 0x28dc08486df097a)) (q (w 0x57c67c8a810b3a 0x20fc40080270a0a 0x2dc006808d90ae 0x213c20d8abe801b) (w 0x2ce4218853108e 0x2b745e2845d004d 0x3427d80271202 0x12ec41283c6820f))) (q (q (w 0x19e40e341338266 0x23420a1c1d5003e 0x214c41e87d904e2 0x71e20e88da8293) (w 0x9344b588fd0475 0x228445e8ebb0106 0x9f6411888710a6 0x289a0e4c1c91085)) (q (w 0x93445388b50cee 0x27041ef811d0232 0x167454084d5086e 0x35744dd85050106) (w 0x220a179c75b0e06 0xc2643e88050b8e 0x317c10642f385e6 0xbcc4068897113a)))))) (q (q (q (q (q (w 0x14140af827d0392 0x2cba13ec107001a 0x26c2179c3e91842 0x289a1bac4ff0a02) (w 0x47408c89530286 0xab42ce8cf91502 0x215c400850502be 0x19f20a1cd5d1376)) (q (w 0x18ec6e08af100f2 0x2c5424a82f30c6e 0x20a40838863123a 0x9c25184d50286) (w 0x20fc42e880109f6 0x215c42d886110ce 0x18c43ad873d0e06 0x3413e8a370dbe))) (q (q (w 0x2c4c1a9819a820f 0x13ec0cdcb250006 0x2dc083427d804e 0xeac7918b6a820f) (w 0x7fc25d84b70212 0x3bdc57a42f388a2 0x66e00184650336 0x43c19287ab0f01)) (q (w 0x25121a9c75b0d6a 0x33c56343bd93c2 0x112608489f6878f 0x120e232874f15e9) (w 0x12d60af856319d5 0x194c0cf81a108a9 0x12d4097c465025e 0x34013846516be)))) (q (q (q (w 0x3740b34107820e 0x38e09780e2896b 0x16fa097c3c70191 0x265c40d455189d6) (w 0x25043a345a58326 0x36c31345bf8f42 0xd122dfc5bf01ba 0x41e08385e982be)) (q (w 0x208c443839b1179 0x15f409f46499156 0x28dc318815f02ce 0x349c43e89aa827f) (w 0x114422e81010a16 0x1044248848d06da 0x33c3b88a0f09d2 0x1a2465c457d827e))) (q (q (w 0xea60b283a91382 0x15f6013857d020d 0x15f441f814310c1 0x33cc2744143801a) (w 0x9c0a181070ccb 0x50c006827c8287 0x9f40cd814284fb 0xe8c3bd4143804e)) (q (w 0x1f0c2658dc08337 0x342c68c8684fb 0xe8e013857d020e 0x213c60c81150f09) (w 0x456083814312da 0x1f5460c819b0191 0x1ad413e83531cea 0x66e51b86310eb6))))) (q (q (q (q (w 0x208c13083470dc5 0x303c16b81851156 0x3374097843307ce 0x41c44281150336) (w 0xe8c013857d0286 0x2a2c013c08d001a 0x9c27d81e9020e 0x41c0068951001a)) (q (w 0x2a144234027804e 0x226a046c8451086 0x2ec2083c88f15ae 0x1144083859d1952) (w 0xbb4067808f091a 0x28dc37a808d0c62 0x5430d8732822b 0x21c07e85ff065a))) (q (q (w 0x209c68e8b410766 0x210c4298847109a 0x1d6c38188450ffa 0x2202097ca370c62) (w 0x28dc318888f1cd6 0xac05d81288287 0xc7c15582cc8057 0x29dc66586050516)) (q (w 0x123401580090066 0x1d4443d40098922 0x123422880091112 0x2ddc0678a370dea) (w 0x121c51b86310286 0x280a004c02709f2 0x20bc418882d19e2 0x1ca408a812f0012)))) (q (q (q (w 0x121c51b89570dea 0x262c7802709f2 0x1182015c3250edd 0x2ee013803389f2) (w 0x3f400383d51441 0x210c4298847104e 0x22e46368cb8822b 0x8407e861b1156)) (q (w 0xeac1ea89f1000e 0x47408c8437097a 0x2a042ce80830212 0x283c2858a370dbe) (w 0x298c62241298ee2 0x220443f81ff09da 0x11443b88a0f0252 0x7141d4412995ba))) (q (q (w 0x226462f8c6d144e 0x1144094889b112e 0x1d6c35a815f15ba 0x35744dd8a370c62) (w 0x2448080bb022a 0xc0c3654129804e 0x15c47068c4505c6 0x17143028601063e)) (q (w 0x16d42d7827504d6 0x20dc6918add08a2 0x20c4419883d0ff2 0x283c08a8129106a) (w 0x2448080bb0ee2 0x345407c4009804e 0x24094c853022b 0x1062e28040825f))))))) (q (q (w 0x121c0fa812f14aa 0x2401384f91492 0x1f2c3e784d6825f 0x26441a98ca9032a) (w 0x23464581491476 0x1d6c35a82ad011e 0x35743198a370dea 0x21441098e7e811b)) (q (w 0x2b046af814b18d2 0x25b44258d1d0e4e 0x1ff44218853109a 0x1ad415688451092) (w 0x1ca43b887190eb6 0x2340a6802712ae 0x11b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338198536491371080083545055883666964519002126),(1,14698537099),(2,1805962143481282566),(4,5030634336511996613141778787647519),(5,284758551490926711916334432285),(6,1117021915707818015),(7,98967590600843),(8,136905372590158),(9,657604719695413264),(11,292764215570391063),(14,517972787932028935),(18,14161666199),(19,136354945515551),(20,131953945624688),(21,292766414190927901),(22,981886975428763675),(23,129208119517298),(24,15100739608),(25,1085496718249115763),(26,59847953079089831810809991),(27,1053962173465305238),(28,1058472921126355058),(29,136901345615986),(30,136351656902713),(31,1117024661198323742),(32,9039890947661952901162),(33,128103306305670),(34,129207314809039),(40,127008761307318),(41,481941788937347086),(42,41210956484709903032618051186295300123),(43,1116992773749702686),(44,136905372401833),(45,9150404802557900193822),(46,120408737988662),(47,1085496716705767610),(48,1085496717980836020),(49,1288079523287515147),(50,1504317179809054734),(51,4543774787473436241304043255873672),(52,16712081486),(55,15503843478),(61,1751943688038268943),(64,9150666050928169631809),(67,1288079526508879883),(69,936862535235395729),(70,337598992448247219886595064591385190916127),(71,981886983817388059),(72,12323713114717175406609),(73,58830449360955),(74,55009703870686927526289433),(75,269902968788146322503121567778),(76,544997683829006401),(77,113263322300587),(79,30790016876566),(80,1085482420772519966),(86,111838108835827811588194388),(87,68006025366425663801868302),(88,2250768520160596975641),(89,74962256262181968128213050),(90,16175079538),(91,1892559),(92,1017933924792713330),(93,9150670557275233345567),(94,950359589014364275),(96,16617317561419300461217300369379508230),(97,386577386038335467288713041540026365878298),(98,2951834876848101343246),(99,117108525703282),(100,2398342472750273388566),(101,132506923475142),(108,8264852997331994927168),(112,67796266542517852348336962621524819974),(113,70730240959116493882179698),(115,115462613704839),(117,9150666050926625734753),(118,1058472916696588402),(120,1080951332280336400),(121,1121522766153654479),(122,115462613950599),(124,11807001703885046292535),(126,1035928528602734689),(127,84122774093888),(128,43985767284767),(129,8485984209099603574843),(130,5755866086190589935675),(131,856725237611053821546581344315),(138,1085496710933258295),(147,1121528814205984993),(148,74962293205198708211662903),(149,1117025214175772877),(151,5030634339837206789979691127676959),(152,916183833466578105988018880562),(153,120409946300555),(154,120410080764061),(155,8523418199577964306546),(156,614091105900292572029103235270),(157,13208544363248182157350),(158,571996609321662447126827810930),(159,1013423178338525206),(162,981886983952629915),(163,156547669236556464984392350905939741892637),(165,109412029908202684592807978),(167,129207314800754),(169,2398328957551734112270),(170,981870484969185307),(171,2292159902540341538863445581373474),(172,74962071826276875999854707),(174,175937698668592),(177,157232243359766),(178,157232243359758),(179,157232243326990),(180,4362534960),(182,16711041129),(183,120410080534685),(184,1441214007528054809),(197,1585320401323024461),(199,1121530463808798926),(200,80273610948643),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,792374110366181863118170431506),(210,111234457600773039487164461),(212,14905419600110310195234),(213,92918531571846),(214,2150183024433192946639856491315210),(215,99515601338502),(216,9187564043226314096813),(219,194621209362531),(227,53331615801361),(228,72543814246066558301904954),(230,127008761110663),(231,8080619704192298377230),(232,1013396787307986972),(236,132506923581613),(237,166030081343529),(240,8671010155020405497970),(241,29922832695026112912244742),(243,1121528809910419486),(244,9150666051479267827827),(245,132506252435667),(246,132506923434153),(247,157232243359761),(248,927843788289327160),(249,16711041085),(251,7870322672226120327016601966919714),(254,116562125750422),(258,10994736881380184383498),(260,1040418382992457758),(262,4169414556357505572878),(263,128654404575370),(267,3033037474736217297269997036726999103628779534),(268,10994750418568285085706),(270,819742553087410230),(273,136896848994369),(274,4169450602749730758716),(275,16174653495),(277,50033080918045),(278,1121528813870252205),(279,16711524466),(297,508963937866752056),(298,1441218405574451217),(301,74962256262181968127991866),(302,1085494517749325969),(303,101716705247376),(304,9150404794864540065852),(305,15772434605),(307,282280554095039643588122443799),(310,13356510121307381817403),(315,122404993754203550075928582),(316,282266651374322586111426314255),(317,34456525915544701768908806),(319,289712427268387664956875931682),(320,69520835506141546326319119),(321,100617327632498),(322,124257364500594),(323,1116992773347090492),(324,465521978768795551508016021619),(329,16107430000),(331,14295416946),(332,36574212409954727766007896),(334,124258505785458),(335,1482931),(336,129208119640178),(337,9187428909396083916950),(338,2039922),(340,6510313560),(351,11806925115755695177784),(352,132505043869831),(353,136904768807138),(354,4746638510286148794878871739301968),(355,34457817327232103433191430),(356,64473846090296095888991253856312934434),(357,47756739275831659442077726),(364,1396182408629731369),(371,9187564043223428407410),(376,136905372786857),(377,13356429060913209434171),(378,202317723639856),(379,450395699146907665),(380,14315123814493904920648),(384,136905372393550),(386,71952335094392443547660377490425331735),(387,9187564043226381131891),(388,4868288372746835709792133650538527),(393,120410617651387),(394,436884901674221593),(406,50032745373715),(407,18777495623497251004911244685833658393),(412,792356587435848599388837314625),(413,1085497267803455645),(420,1441214007528095800),(421,175926223011896),(422,175926223011888),(423,175926222979120),(424,153824247165830558965059153868589258645538),(425,292766415063343133),(426,4021732517377980375074),(427,517972784979329043),(428,1117024661197561916),(429,9150666037732418633793),(433,6774919089568719059797132448415758),(434,7505387883296789250697935456788507),(435,819698567253196831),(439,16711647346),(441,1468216364308684806),(442,1657386792058101839),(447,837755296893100046),(448,96723216239727610552565838),(449,7505387888133931411227947395670043),(452,837756402579013646),(459,1121508470824583282),(461,4169414564056167366687),(463,1121528264047124633),(464,2332747007691072466023374716715042),(466,1117016414861008953),(467,1013396237485015056),(468,53175245827228865735690668002408251398),(470,4594454426482128090202614201080816715860148258),(472,1117021914432864371),(474,2028466290842674116885172300431366),(476,2211005499581924213504224828604426),(477,8855364999162767032351),(478,72845861206502385392951410),(481,74962256185607575357104159),(483,14697775127),(484,14943150779228225789974),(486,127558852468871),(492,1053968764360220736),(494,1630361895557537869),(495,53331616178190),(502,1013393480921317392),(503,1013412181410529296),(504,8043618185734217187342),(505,72540862289574374561538062),(507,104575662479396922064060431),(509,1504246261309063238),(510,1504246261309063182),(511,1504246261309030414),(512,1504245711217672206),(514,13208765039629923311654),(515,13872496541113814548536),(516,14228717645),(524,15053052125886106181711),(530,62129386946608),(532,19109680920556404512522981911174570010),(533,837756952401887248),(534,12415672380),(535,8634112118189757825074),(536,74962293047573826940092531),(537,1117005969499996217),(538,14295646322),(539,292766414593581070),(542,1121525514999611506),(543,2028481148239097785172451578339351),(544,1121528814205804689),(545,56628540162062),(546,13577312604387052888081),(547,123705594740752),(548,14697775131),(549,72846340929954487597588656),(550,960673812940915499691307376719),(551,16949624535606124955602604514762407946),(554,124259512238194),(556,1522266157712302098),(557,411078879733990672527643084857760322781218),(559,14295916658),(560,132506923581626),(561,120410818887794),(562,14698569842),(564,14161174642),(565,8892312527214696603738),(566,981901281160478835),(568,30226724568576032986357789),(569,6715317440110234370102),(572,113652751966364216383176756),(573,1441187618846277661),(575,130869909614858716412370958),(577,1040451924338294815),(579,1085496717980942542),(583,4464621021529241034800),(585,12322906976431257542673),(588,517972787932479526),(592,36271464338120168576712728),(598,2066283061724846440470),(599,11437526317884045189170),(600,1558296054712582170),(601,1558295504352788506),(602,1288059732078215175),(604,126457931768014),(607,120410079911963),(608,120410617364555),(612,1360166259886702606),(614,15052993577442286829597),(615,136905372393641),(617,299616249814161661050187145245),(618,1585333595798102089),(620,9150512881256066441231),(621,93696215650149293718151206),(622,927827844632526872),(625,193520556802136),(626,981886977643372571),(627,132506588029042),(631,194620672491619),(632,194621209395299),(633,75264487762128769931346074),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(643,579392512634829883031310237751),(645,203417369329699),(651,136904701304985),(652,1080966175620202552),(653,10551803349480799199261),(655,1080966175754780784),(664,508966138500620348),(665,13282160193960348811304),(666,1013412181007876112),(667,13282196226605859799080),(673,1013409981984587792),(674,8782565638935674197615565276020778),(675,8892389113149185663090),(676,9187559539075454533801),(677,1085494511440207895),(678,16175161405),(679,9150670557827942711496),(680,134152364900451),(689,1794195),(695,131953677172766),(699,4021867640762111950892),(700,132505044328587),(703,1121520564512931954),(708,50029859618835),(713,58830448975883),(714,1657386792527921232),(715,1657386792527921200),(716,1657386792527724592),(717,1657386792259289136),(718,5301854234),(719,63779392602162),(720,41210814492983770222041689564167913503),(721,1116978479695863836),(722,1360219033223643171),(723,14295121943),(725,136905372786802),(726,104576326593708772664172570),(731,134705409843314),(732,134705409581170),(733,10551947467966604615705),(734,134155586912370),(735,123615579906902096089440266),(736,134154512908402),(737,124258908258418),(739,2454456322406731948573762242494495),(741,33853944681719847509622818),(742,4362567728),(743,16712114290),(744,17780452845533653648720121416737087506),(745,113813212414094),(746,16443416690),(747,16443154546),(751,1117027411990839411),(755,9150670554527864299720),(756,12483739679),(757,1693419988130267192),(758,1693419988130136120),(759,1693419987324829752),(760,481935193277063238),(762,2028481148843671343907465085403142),(764,8855491060922825105507),(767,901329760518984575620118863948),(772,6510313552),(773,8855419053355559501905),(774,9150593953743793422366),(775,544997684231733304),(776,292766963208503313),(777,1042382087290659613793833115686),(778,32342455257716895141478406),(779,837756952133451792),(780,4464621025927824416824),(781,1751918947952836614),(782,1787947744971800582),(783,1769933346462318598),(784,1823976541990764550),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1841990940500246534),(788,61146942257474661218891842470466420808),(789,15089887040847405711394),(790,3449143),(791,8634112117636982112294),(792,3514655),(793,3547451),(794,1085497266461343889),(795,30226576990133590396829724),(796,1824012830304206920),(797,1747451636638908488),(798,1837523629186318408),(799,1360130522537607185),(800,14942272545964605792262),(801,3186959),(804,9150666037728257777695),(805,31133529438102815655477258),(806,50180385232885341968700090921890496518),(807,3186967),(809,128657559011467),(810,14905446625006609326090),(811,104580717454789893650120730),(812,3514653),(813,1823976542863245327),(814,3383583),(815,50031738740750),(816,123314898163171308555829320),(818,123709756653682),(819,3547423),(820,1013393482733314071),(821,14647165183078376472610),(822,14794739135668052885538),(823,3187043),(824,3187015),(825,8043600130098720235574),(826,50180425894264476946820392258879422498),(829,11031603344631304355874),(830,14351814606019314769930),(833,36574175471412439178207254),(834,1121530463137849554),(836,14351832620417824284678),(838,4169432579003291844622),(839,14942272559708702466054),(842,3383607),(843,15052993577442018426905),(844,74962256293718157952106630),(845,86446461225662594499076155),(846,9187564043776405455000),(847,3547447),(848,58830449360938),(849,32989308665882),(850,129758144315435),(851,11437233557518913028111),(852,594278926303651131075743645738),(853,13872496542762679066649),(854,247606446115881701997610811420),(856,3724613747799689189566023328769629919654436891),(857,80273610948709),(859,8265082710607321956496),(863,4169432579004432842800),(864,50033081147423),(865,108207716328559133046915136),(866,3367551376800496292247190837712636264982069282),(867,27505128679287941501263894),(868,277331515976455218006417620998),(869,17780452833154253255857309269266481170),(870,136123747942639491146247041674447245361158),(873,1008919572671356954),(874,15975330763531618607121),(875,1035908187906162790),(876,338961118715154098228560236809792021397535),(877,16321753051493542756696070),(878,74962034874184199735730190),(879,3514703),(881,247611886540355916106073128991),(883,573055446647536724749984978595671617896482),(884,819752444262621215),(885,15052993577442152669209),(886,7583834168),(887,435578046327251259143184955956175504089094),(888,2312442301262406305528384630046738),(889,5534437603311664840718),(890,3514715),(891,7627097208897392872371151748735037),(893,143617366974359995321851920390),(894,1080944184179867760),(896,1116972981198831736),(898,3088737),(899,2292159902540193942392858170638364),(900,4169432588352093814832),(901,1053922586415644778),(902,6026710433283619964376388108639509679779258190504993631715342),(903,33801217360022313011377338762068873468206637219874),(906,15638012054),(907,132506386399347),(908,3449191),(909,846743256909144089),(910,8855473083357954768918),(913,164713282907300588285135744695686408691735),(916,3416427),(917,14295728309),(918,3481963),(919,16174768301),(920,96723215973969593341796381),(925,129207314407563),(927,226503757889592),(928,1040451924674576498),(929,62129386938385),(930,15101173963),(931,2080587798),(933,13490135175),(934,1117021357562339383),(937,62265509529834779144749087),(938,1346594981489491974),(941,413),(943,614090803521236687583271452728),(944,1017928976990388338),(946,517972787999858726),(947,98968060395688),(948,32989308600346),(949,544997684231667760),(950,132502963200105),(952,420),(953,424),(954,3481969),(955,8634112174819372351602),(956,287),(960,1441187618846343197),(964,11437499269896189689875),(971,1013396788113293328),(972,1117016410699300880),(976,2080555022),(977,1080950781651648542),(989,21925134060230659347520827065118335169569914830854),(1003,9150666053128802877545),(1006,128655343222827),(1010,39881586497192807100286871427202080799),(1018,886437612163849164542370693178),(1021,594277112176858300195380060191),(1023,837749804301860922),(1025,123155973406774),(1027,927821796849270862),(1029,247603725516224686323537100806),(1031,2398346977998698528794),(1032,409863304178384925),(1034,698121168120897578),(1036,9150296712870456139806),(1038,129208120205426),(1039,842271545871089778),(1040,1441218405574565905),(1045,66196436765371994835509262),(1053,2398328957551734079502),(1056,284758551601791832739608313890),(1064,30790016974870),(1066,8855274924974552252467),(1074,16712040562),(1076,614066017663778581495658512414),(1077,68457675951880885720917222853313921058),(1078,594273484366372772734864588830),(1081,15200662114420499423249),(1082,15839436914),(1083,14295687282),(1097,136355281272947),(1103,119860996128883),(1108,15168348274),(1112,43434400538649),(1115,32438948806682),(1117,124259109585010),(1119,10201333784),(1120,8744815161659289624774),(1121,1639370194860736556),(1122,1116992772810154000),(1123,12322934001327489499206),(1124,247603725516224686324409581583),(1125,196819561537571),(1126,1472695771055865862),(1127,1720391),(1129,1360149212691685393),(1130,62126769537041),(1131,954876934013198478),(1132,14295810162),(1134,9150621011627119288416),(1135,9150621011629736509529),(1136,9150670554528199868616),(1137,124807254859944),(1138,13893157015),(1139,1288079525166702614),(1140,708176663915671796788658708502),(1141,1695945),(1142,1058459725644046478),(1143,3547457),(1144,127008224387187),(1145,3449209),(1147,12282126450),(1148,8265123232001669980187),(1149,119860660609139),(1150,3383599),(1151,12986944725439260139551),(1152,136355616759923),(1153,3579078221848289452046),(1154,1085496712611577990),(1155,132506923376816),(1156,247613398103517349159771635746),(1157,1441187618846318617),(1158,8855364983771751915550),(1159,66527433523256),(1160,35738087718941),(1161,6510280784),(1163,4868357723079779336619114633617434),(1164,8855148803293056737310),(1165,247611886060673007947937366031),(1166,62128917250127),(1167,16712007737),(1168,3481959),(1169,292766964349485070),(1170,129207314825423),(1171,8855446074956880281614),(1172,579423646275164632415038210074),(1173,50583642038298),(1174,1116979029519302672),(1175,1080966175620202557),(1176,116562259992721),(1177,1117005965338861594),(1178,8043708259925788590144),(1179,67706708798869163211096078),(1180,136905372819570),(1181,1360143716006101034),(1182,11807033199947460124720),(1183,175929444278328),(1185,216195873938522126),(1187,1080967826968477808),(1188,8892123343589384847416),(1189,13288808583),(1190,1288079525166702606),(1191,1441255792728088631),(1192,128657961640050),(1193,1360145915297792014),(1194,91282533294887394091450382),(1195,416),(1196,127007484796954),(1197,8855446074953256411167),(1198,981898531575742554),(1199,4362567736),(1200,11437526296992653131814),(1201,13893034119),(1202,14027399318),(1203,8892366588004559020166),(1204,216195873938554894),(1205,68457675951880885720917222854052151330),(1206,1116994974383554617),(1207,128108541395150),(1208,8892389116448660373618),(1209,132506923630800),(1210,508942495779176462),(1211,216193674915266574),(1212,132506923581642),(1213,851230361647308827),(1214,3514721),(1215,1080984316354281584),(1216,3481935),(1217,16711852201),(1218,74962256073004389526863902),(1219,8855419042361449373723),(1221,3416379),(1222,62128917250121),(1223,837755852621824016),(1224,517946396431958042),(1225,80273610948672),(1226,1008886590141939808),(1227,1360149214235279398),(1228,120410416455834),(1229,792375319292005981896594251817),(1230,3481903),(1231,1625818158386462726),(1232,123709286916303),(1233,16710967353),(1234,7583834172),(1235,409860005374976025),(1236,1053921485226065969),(1238,1292563332980850710),(1239,2914837795464362057750),(1240,13577312604388730871887),(1241,13577312602188029493265),(1242,136904365719666),(1243,708176662587380121594640662619),(1244,56628540211214),(1245,3547439),(1246,1035951071812124711),(1247,1117015865104793657),(1248,20267163662),(1249,614087779435304772844225495094),(1250,1035927979517337616),(1252,56220363724769185732247583),(1253,14697947250),(1254,136905036890226),(1255,1085496714960543858),(1256,614088988361052308436737720362),(1257,124256962101362),(1258,136905372737720),(1259,114363102470286),(1260,16712007794),(1261,8486430115495793917994),(1262,10552519508134623404063),(1263,3221569574),(1264,132504909906065),(1265,8855450567561928638479),(1266,91282754872004455023558670),(1267,66524815949865),(1268,8486340029205837258813),(1269,479137679226598751647774847614042306240535),(1270,945855989319712920),(1271,13208413754460270542886),(1272,1504245711217672223),(1273,74962256307208068395270259),(1274,8633787858466026315806),(1275,14698102898),(1276,8634112177563386011744),(1277,124257364779122),(1278,216193674915266577),(1279,851282596570955932),(1280,11437274089914821189654),(1281,4036905872940675771275072670609112505864413210),(1282,11142914397691440136234),(1283,911196410293036462894704099358),(1284,15772237997),(1285,12684501057),(1286,8892168412026620747834),(1287,3449203),(1288,11806461178467112427545),(1289,616564261504849560192244039702),(1290,113813010628743),(1291,2292159897099179113822144528900118),(1292,132504574460018),(1293,1085481323139809415),(1294,129206643695786),(1295,916146359274931756155043266610),(1297,1612345298024710199),(1298,3416435),(1299,1360145915297710094),(1300,58827899101234),(1301,1116976274834137143),(1302,7018293133813522750213142809591839),(1303,66526359593016),(1304,2028377149487147582856308617043978),(1305,120410818969754),(1306,1121528813870399654),(1307,428),(1308,132505379938511),(1309,11585073225236054728730),(1310,129207784136843),(1312,1022419930287661190),(1313,11807033228536776048688),(1314,13577348635934461796369),(1315,74961702391407871636496400),(1316,132506923581610),(1317,1040455772025569414),(1318,614085966194455548264196874298),(1319,371),(1320,1998909),(1321,33798563564536544944477934455751495146680673959970),(1322,16376537323),(1323,113253992882202),(1324,819742001720664094),(1325,981897980947202079),(1326,8855419053361532370975),(1327,111830102944390724457275474),(1328,1666466566462398514),(1330,1540213),(1331,1121525515335155826),(1333,1058470171944542394),(1334,1933493),(1335,53332421509149),(1336,131951059542076),(1337,1998957),(1338,6715299469140554866704),(1340,131955220398129),(1341,1540205),(1342,892989),(1343,72543850716144316696420368),(1344,5301854230),(1347,981863889644298289),(1348,53332421484570),(1349,16175079631),(1351,16711852220),(1352,131951059542065),(1354,96723215838844014482128951),(1356,123708951322774),(1357,114363102093451),(1358,132505044336841),(1360,14698143891),(1362,113260301385750),(1367,7748564838554048479296),(1369,10670833718),(1370,8486213926214093299735),(1371,233649442471950),(1372,1080987069696835665),(1373,134155586125875),(1374,1080990366620844071),(1375,66526963794000),(1376,66524816007216),(1378,129207784546474),(1380,129207314784410),(1381,131953878057016),(1382,1058466322915647686),(1383,16711491698),(1384,819734300642762767),(1389,1999021),(1390,1053962723422486732),(1391,2066283061724846407694),(1392,292764764185214993),(1393,1080987619922919581),(1394,7505387856700126030729720984199195),(1395,8634058098081557733406),(1396,1121528813870227632),(1397,113260302041103),(1398,16175161532),(1399,1288072926217846801),(1401,7785453852792479875210),(1403,129207784661197),(1404,129207784562893),(1406,13577348635934797389872),(1407,1085496717980704954),(1408,50031738740758),(1410,1843281),(1411,12322933991431280402446),(1412,931005871798895159290219675704),(1414,1117027409843110003),(1417,127008761307302),(1418,1585329197751697487),(1420,11585037213481465954335),(1421,9150670538033914617971),(1422,61146921975065661993044060364001869858),(1423,13208413754460270772294),(1424,136904701657257),(1425,1121523315976364201),(1427,136905574195431),(1430,100957333674368742474727496),(1432,1017933924591100018),(1433,12765561280205473407007),(1435,14698586266),(1436,1013424829016227954),(1438,1121528814205984976),(1440,1585320401255915597),(1441,16712081615),(1445,134156526633164),(1446,69521278363136448215449715),(1447,11807033199946923253820),(1448,5030631862445970836599073125040158),(1449,175929444278332),(1451,127007821758663),(1452,827014676003959742973000204302),(1453,136901278662770),(1454,10552519497145680912398),(1455,127007687368839),(1457,15772377202),(1458,66526963761232),(1459,12147990642),(1461,58827831918618),(1462,16376094877),(1463,1622039),(1466,1855545175393804336),(1467,10552519508142810456086),(1468,136905573720215),(1469,1121528264315732168),(1472,4169432588351825379393),(1473,14698561611),(1474,1228883),(1475,16175161525),(1476,67707889516604968001536096),(1477,14094033031),(1478,116562125267079),(1481,14295728242),(1482,2028471242300489109506482273075206),(1484,1639371844329496620),(1485,1639370192847331371),(1486,4362412057),(1487,136904768413849),(1488,132506655146185),(1490,102258608390200),(1491,136904701657289),(1492,747790745615525802462866235440),(1493,508963386432938001),(1494,13288857753),(1496,58827899101210),(1497,4464548958986393821201),(1499,131951059542072),(1500,544997683829014593),(1501,1378133375638200343),(1502,127558852591715),(1504,13577312604388260847633),(1505,1585329197751664719),(1507,1228871),(1508,8043600154838469697559),(1509,13318999609771288756258),(1510,1085494517883805879),(1511,8707921659766699933834),(1512,436884901942657053),(1514,127008761258150),(1515,66528037314615),(1517,9150422813657874776121),(1518,132506923450569),(1520,8043708259925788049435),(1521,8265127748253063970930),(1522,1657386792527724609),(1524,16175161461),(1525,14698102859),(1530,136905305284761),(1533,1116992773749678110),(1535,9187564043226314096808),(1536,15503794326),(1537,1085496717980852429),(1538,132505379938449),(1539,1121523315976560841),(1540,15503646855),(1541,9150670557277851328681),(1543,1117024661197946937),(1544,136905372786914),(1545,136904768413877),(1547,15772115117),(1548,62126769504273),(1549,129207314784443),(1554,15772000413),(1555,4362534929),(1556,136904701305001),(1558,1085496718383653076),(1559,1117024661197946928),(1562,1121523866068074649),(1563,35738154885145),(1564,16376103021),(1566,130306826453197),(1567,12684107832),(1568,1414190210337841178),(1569,132504574460085),(1570,517973337956999210),(1572,1058462474557808839),(1573,1058470171944542378),(1575,136905305669845),(1576,1121528264047296712),(1578,136905641001160),(1579,136905037021384),(1582,70730646787462470421659686),(1583,1008919576832638991),(1584,1080977170870697999),(1585,896339319089276680710371368990),(1586,30226244894692669781499910),(1587,369),(1588,13208413748962376736809),(1590,517972786523103285),(1591,1058460275534053515),(1592,108203325485551235583762470),(1594,1058470170803470504),(1595,1080977166776803392),(1596,157235464626198),(1597,886435798775119776134854410298),(1598,8855274878243026100282),(1600,13577348635934797389889),(1601,113808983597127),(1603,16175079636),(1606,136904701190297),(1607,9150296712868308394014),(1608,1121530463137489065),(1609,136903225057464),(1611,936862535436583047),(1613,15101231311),(1614,16711606453),(1615,16711647413),(1619,108207494967663784778072128),(1620,927827290380279867),(1622,157232243326993),(1623,120906233092572646318964786),(1625,13892763783),(1628,14315123796898967068706),(1630,1639371844329545772),(1631,8855446074959296397370),(1632,14905419607257672720418),(1633,819754099772031030),(1634,517972784979566618),(1635,62126769528861),(1639,1450157),(1640,13355929156954645700650),(1641,3991996744684384869592983271290146467577380898),(1642,1288079523287638030),(1643,14698111123),(1645,120410215104712),(1646,123707273224246),(1647,114363102011527),(1648,1117016414861123641),(1650,9150620967646654177296),(1654,12322934001327489499150),(1655,1612416766616289318),(1656,8043618185727237677083),(1658,15975961310915394265102),(1659,13577731441903123890273),(1660,113260301385743),(1661,1116992773347090449),(1662,1058449278739808310),(1663,11437499272096421175334),(1664,837768498281513018),(1665,810742502202261534),(1666,98967590600768),(1667,981843547941068864),(1668,87421442588700),(1669,777501306705948881646967545906),(1672,2039989),(1673,9150566928848098377817),(1675,8265123232005697019962),(1676,132506923630768),(1677,12322906976431257542726),(1678,8634112156672665083962),(1680,1666461612217483314),(1681,8634112154473641828406),(1682,1116980129299365904),(1683,123709286916241),(1684,129207314391179),(1685,11142315362309506523184),(1688,12064621012759039246370),(1689,1121528814205984944),(1691,16712040629),(1694,12765628834750780792858),(1695,1414189110893436978),(1697,1630362445917470779),(1698,1062978719843827884),(1700,1058472916629209118),(1701,1116980126815584272),(1702,136902688170168),(1703,1612345298024603689),(1704,11142306355111057031182),(1705,12281397278),(1707,15772262588),(1708,8855364996965891448886),(1709,927841589400092687),(1710,432),(1711,1441218405574606903),(1714,129207314800794),(1715,127558852591799),(1716,123705728958492),(1717,123705728958480),(1719,8855450578560132645008),(1721,108203325485551235583762487),(1725,1116991675178483832),(1729,66526963695641),(1730,124806650757288),(1731,98967590600871),(1732,79721035989016),(1738,1080950781651591198),(1739,11437499272096421175318),(1740,1121521114201645228),(1742,810742502202212376),(1743,1053941280395296874),(1744,98967590625448),(1745,927840490828922958),(1746,1035941176207327271),(1747,16174915772),(1748,132505379864764),(1750,1504246261309030431),(1751,136901546647657),(1752,8265123242997524987979),(1754,1053944579600334891),(1755,1720343),(1757,1008905284121591904),(1760,1288061931101593614),(1762,8486186851288941322263),(1763,3357573160184251146254),(1764,1035926881885814886),(1766,3948013095078022340625),(1767,1117019163639873575),(1769,12987588814957059964992),(1771,126455112851606),(1778,1013395688333213712),(1779,4169401058206027358264),(1780,355810761391726614),(1781,136905372786901),(1783,16107307057),(1785,9187564043223227007144),(1786,1630431714076123171),(1789,91284894117785883143143462),(1793,299611716231621605807499042822),(1799,129206509478058),(1801,648580474184785984),(1802,13577312602188029632529),(1805,1085496718316142761),(1807,32342344752912628957028366),(1810,112443752355270242096021554),(1811,1085462078800461854),(1813,13872496542763753201720),(1814,9150638968851158327395),(1815,1121528814205984849),(1816,891425031574052344718489354278),(1817,767614100285683726121861111835),(1819,117581244339748101895807014),(1823,503637843795665278203456558679590902759458),(1825,549957784193497929607120731413282958934050),(1826,136905305702613),(1831,1085495068646301872),(1835,20106784481367164887935140564314718242),(1838,1085494517279621265),(1840,936862535235256395),(1841,492747478663925329136632426847865212829730),(1842,1010270902122921203043815292947),(1845,1288079526509109279),(1850,9150404801458388541468),(1851,1085494517682217105),(1861,1008892638462214160),(1863,1121528812259319953),(1864,16711590041),(1865,1058470171474780360),(1866,9150598457895323967537),(1867,9150404794861318774800),(1870,113259361861647),(1871,1085496718316085393),(1872,11142761248912809738278),(1878,136905372786872),(1879,1058460275534078091),(1880,1747458235386396716),(1884,131952066560054),(1885,1117021362931564587),(1891,1080962878159519856),(1896,12765628834200420605963),(1898,13208386729564038815799),(1901,1080992565912535083),(1902,927843788423381007),(1906,981883686357368922),(1907,9150512885652569923662),(1908,9150422813660022513722),(1909,127558852329543),(1913,1040455772897853591),(1916,86447051521488347440865294),(1917,1058470170803527819),(1932,896339318646771018263444283420),(1938,1288079523287638033),(1940,581655),(1943,981871590654828571),(1944,11142315349115366932497),(1945,14698340499),(1950,986404880519848090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28dc37a81211405 0x5262d088788287 0x2234447808300a5 0x52434d82ad0286) (w 0x28dc31882ad011a 0x9c0af89570e52 0x18e4266818a80a7 0x23619581a90c56)) (q (w 0x1ab42e482910b61 0x86c24a808d0287 0x357c26a8a2f18d2 0x25b44258d1d1582) (w 0x1ff44218853108e 0x1c0c35a82ad1092 0x1dc450787190eb6 0x1d3427688b28293))) (q (q (w 0x181418f895f1abe 0x11442da85b30b8a 0x283c3ad86b515ba 0x24040a482710ee2) (w 0x9c004812f00a6 0x100c06540098b1e 0xf2c47d854f06d6 0x13e4601857b12f2)) (q (w 0x1e12029c009004e 0x212407e82f70582 0x1f12065c8530ffa 0x1ff44248d17028e) (w 0x50a097c845108e 0x125424d812f029a 0x357c120821b1292 0x209c4b68ac118d2)))) (q (q (q (w 0x1ff442480090196 0x3474425884d108e 0x1c644298d5d11de 0x9c0298771141e) (w 0x50e54e8cda825f 0x15c42ad81478756 0x209c6af831f0c0e 0x1ca409789010196)) (q (w 0x34746ae895711de 0x9c4298847109a 0x1b22097c0530012 0x64350855b065a) (w 0x12820a4cb010cbe 0x11bc28680c10732 0x104451c836d1226 0xeac1db840b081e))) (q (q (w 0x6438c87290292 0x1dc44ab8a8900d6 0x48432f8b0109da 0x208c44a88b31172) (w 0x62e2c780271156 0x286c2f383d71429 0x2a1c21b419b800e 0x66c0358089129a)) (q (w 0x62c07e8a370c62 0x4bc0298009004e 0x2ccc1f4814884fb 0x37343c7428b8ab6) (w 0xa2c1d5840b0876 0x255c37a806b0e52 0x222444d8a370cbe 0x297a145c58f13f2))))) (q (q (q (q (w 0x2afc5b2850d094a 0x102c207841106da 0x283c39481490756 0x1dc44ab8a890e32) (w 0x20dc69183f100d6 0x9f441a882f19e2 0x9c0af828b0316 0x4bc02980090b1e)) (q (w 0x18cc1388b188293 0x178c098427d9aba 0x9f44468a1f09da 0x90406789490a0e) (w 0x2b040648719141e 0x62c16b82710ee2 0x5240298009004e 0x331444d418b825e))) (q (q (w 0x14c0a4818b11f2 0x3aec3504149825e 0x22e427681471172 0x62e48080271166) (w 0x3f417b82c10f29 0xa2e41b88a5102e 0x2b92155c96301f9 0xaac691848b08a2)) (q (w 0x10340358167019e 0x42459b8a391e7a 0x1dc45078a370c62 0xbb613a86da859b) (w 0x15c43008a6d1619 0x33c1558d230ab6 0x51c14582cd0e8e 0x80c0f141479202)))) (q (q (q (w 0x50c1d5855b0abe 0x181c28380db0ae2 0x28bc064801f03aa 0x258418f83210646) (w 0x9c45608d5f05ae 0x1ad43168729028e 0x9c3ad877112ae 0x4bc0a4818b1202)) (q (w 0x24a0a3c00900a6 0xd92049c1430756 0x4241c1414388a2 0x27e4049889a8317) (w 0x4bc0a48901028e 0x26013800900a6 0x130c247821f0aed 0x2f0c4d884d50836))) (q (q (w 0x211c42988430166 0x1d6c39e8703109e 0x12542e4835080a7 0x29345608d5f1612) (w 0xaac049c82712da 0x1d6c35a875d00a6 0x213c42588450a4e 0x21243fe8853108e)) (q (w 0x14e2a98009004e 0x57c5f08099130d 0x2642ce83088133 0x4be00486490133) (w 0x21ea0a3c2ad0101 0x18c40af812f0d36 0x258c075412f946e 0x186c182893e8293)))))) (q (q (q (q (q (w 0x20f44c880db0092 0x48432f80190292 0x208c44a88bd11d2 0x1ad46ae815f1156) (w 0x80e51b86310eb6 0x320419083231cad 0x20e454483590dda 0x20cc3fc882f19e2)) (q (w 0x9c3ad873d106a 0x1a2444586228517 0x8d40b242cd8242 0x7c0ea82cd0607) (w 0x32419083230326 0x2b0416b8d5f12c2 0x80c155828b04e2 0x28dc318875b0d6a))) (q (q (w 0x80e01387710c5a 0x1cf44d28a7d1901 0x228444c889d0eb6 0x24013812f0406) (w 0x18f2029c0530aa6 0x29ac324412f898a 0x126c314420389f2 0x2474145c73d092a)) (q (w 0x106c424875b0166 0x80c2a9884f1086 0x9c425800900a6 0x9c02984f914d6) (w 0x46448586da8167 0x31842ce83a9023a 0xab407e80151502 0x18c43ad86b502be)))) (q (q (q (w 0x220c6ae89bb146e 0x204184c8a71036 0x20142e34365804e 0xe0e5dc841b10fa) (w 0x2c5426a84950c51 0xe8e1ba841b123a 0x14c101838306c9 0x2ce01380b30012)) (q (w 0x1162ca84110089 0x14c27c8a6b0165 0x244ad40b3804e 0x15c402243658166) (w 0x1cf41b283cb0ad2 0x226444e875b0a4e 0x9c27c82030166 0x722022c0530012))) (q (q (w 0x14e00486490132 0x14c01380090291 0x213c049884480a7 0x1ad442487fd10a6) (w 0x20f2049c75b0eba 0x26644a88b904fa 0x2ce60787e51071 0x2c6403b82e505d9)) (q (w 0xfc4580801d0dda 0x20dc41a87f9105e 0x2cc6ae863302be 0x11402980930132) (w 0x2cc5eb8009004e 0x11402980930132 0x192a029c0270012 0x1dc2ba832104ea))))) (q (q (q (q (w 0x31c464089a51632 0x228444c889d0cbe 0x222444d8847112e 0x1c643ad873d00a6) (w 0x1146ae86330ee2 0x96a029c0270012 0x19241c186490612 0x266004802704b6)) (q (w 0x33c28384ed0261 0x26404040b38c32 0x1a8204cc0270012 0xb8c03b82370772) (w 0x320463889a505be 0x212c68e8acb041a 0x1ff4429884d109e 0x1c643ad873d1092))) (q (q (w 0xee2098c0270ee2 0x157403b83211a9e 0x13b44d286ed0d42 0x22e445e8ebb041a) (w 0x1c6445588231166 0x279c2e541c98ee2 0x4246368c4106aa 0xf8425b84bd08a2)) (q (w 0x13b4350855d0756 0x206c45788b51db6 0x255c3948d5d0c66 0x228c409845a8407) (w 0x9d445b425b915a 0x1ce4344861b1736 0x232c280862b0c46 0x1dc12d85271902)))) (q (q (q (w 0xc8c21b8b7505c6 0x269412686ed0642 0x5409881c90406 0x1d6c39e82ad01d6) (w 0x35744dd87710e32 0x128c01389570e52 0x34c41b940eb87ea 0x126c01182510536)) (q (w 0x31a45608d5f1612 0x25b452687f518e2 0x213c4258d1d104e 0x21243fe8853109a) (w 0x1c643ad875d0d6a 0xefc5a541318ee2 0x16d42e28451096e 0x20f427682710b62))) (q (q (w 0x1dc450788b31172 0x22bc5eb88348393 0x3240678cb28407 0x158c60788390dfa) (w 0x1dc1dc427d8006 0x32040de86a10642 0x31c46da8359041a 0x1cf441b88331a46)) (q (w 0x149c465875b07ea 0x9c3b887190406 0xb5c05980c885db 0x9f429382ed04e2) (w 0x3ac09881c90406 0x283c38c809907ea 0x9c00480450ee2 0x1d1a04cc0530946))))))) (q (q (q (q (q (q (w 0x22740c58b1f1e52 0x226c42388a11132 0x1ca4029809913f2 0x1dc44ab8719141e) (w 0x260138009008a 0x9ac022c64b0ba1 0x2ec4514811d0232 0x22e441188ab1d76)) (q (w 0x1364032888680a7 0x1f640c18a8b09d2 0xeac51b802b0dbe 0x15ec524856903ea) (w 0x2e64350406589f2 0x1d6471282fd0aba 0xc84191862b0e72 0x157204cc771141e))) (q (q (w 0x14c059c1fb043e 0x22ac6a780990b9a 0x22e4276858f1046 0x1943b887191166) (w 0x7543b2405390a6 0x257c0b4809903ba 0x1ca402980eb89da 0x163c03288b912ae)) (q (w 0x22cc41188ab0012 0x1662029c853004e 0xd1c3038571160a 0x1d6c39e89a5063e) (w 0x30643c0879880cb 0x1d6c35a885300ca 0x12e025862080cb 0x1d1c0b286a10032)))) (q (q (q (w 0x389413a82ff05fa 0xc8c31581a90eb2 0x283c51b86310642 0x19445e41318ee2) (w 0x321a029c00900a6 0x2bbc5ae81091466 0x210a032c18100e6 0x6143c280651516)) (q (w 0x2b72032ca370c62 0x3b745ae890103d6 0x8c462241c982be 0x18d429285710eca) (w 0x7220eac2411c9e 0xbdc3c281d50306 0xc7c0328bdb02d2 0x1ff44248a370c62))) (q (q (w 0x2722032c84b109a 0x257c0e4cbdb030a 0x2442487fd00ca 0x3792032c0270176) (w 0x10dc03883ed0302 0xc9400482e5068e 0x13b40ff8e6283ab 0x1f443e087cf03f7)) (q (w 0x1e440fd421f8fa6 0x60c3ca87930efe 0x5a41258247043e 0xc94190832303aa) (w 0x2ec2c780530012 0x19401389570e52 0xae28d802a83ab 0x18c42c78243043e))))) (q (q (q (q (w 0xb8c16f85cd146e 0x92c1d341fb92be 0x173417281fb0306 0x1ca403281d512be) (w 0x14c004802712ae 0x88404b40658176 0xb8c1a38afd0b36 0x2c2204bc52705be)) (q (w 0xc7c04b81d594ca 0x2f6c12c853483f7 0x72210fc95f0b9a 0xc7c0ea87fd1092) (w 0x194004884f043e 0x726013875b0eba 0x2a420eac93f125d 0x1d6c35a81d50306))) (q (q (w 0x9343dc41d582d2 0x9646f2427d85ca 0x18c401542ed8faa 0x604176402b946e) (w 0x257c2e6827d0056 0x61417b877a8057 0xb9401887c10f9e 0xc9417280310302)) (q (w 0x240e4802b03aa 0x1392004c06500a6 0x1b2a015c109097a 0x1d1c35180a504d6) (w 0xac0a184ba80a7 0x1cda032c10909ca 0xe4c65e84950c72 0x50e30482a907ba)))) (q (q (q (w 0x311417e8a65085d 0x29ec18f886110be 0x2ec013883f063e 0x19441f41c98012) (w 0x255c3948771141e 0x21840e48bb100cb 0x9c41f80bb07b2 0x197c42c40bb8012)) (q (w 0x7262068acd00d6 0x2d942ca83e91c05 0x8c0e48411157e 0x2174361850f06da) (w 0x217c43388630a4e 0x1dc438c875b0e7a 0x1392011c85710b6 0x27bc18181091aca))) (q (q (w 0x165420881c906da 0x756293883f15fa 0x216427285ad116d 0x15ac1d583cb03ea) (w 0x28dc37a883f0ad2 0x9f42b881d484fb 0x216c1d188570046 0x219c431883f09f2)) (q (w 0x1d6c39e870310be 0x1dc438c8a370c62 0x242a980270176 0x1e1c0c1837e83ab) (w 0x72442b841f07f2 0x2ec431883f06da 0x72620881d50012 0x9f651b86310605)))))) (q (q (q (q (q (w 0xf2c0c18e1310ad 0x1394087802b0f8e 0x16540e489ef04fa 0x218c293883f15fa) (w 0x1d6c39e885f10ce 0x9c05d87710e32 0x224a015c00903aa 0x139425d86010902)) (q (w 0x7d42b541c98212 0x72453d831f0ed2 0x20fc27c802b0ae2 0x17aa015c0270012) (w 0xc7c2e280531a9e 0x350c2b886070c02 0xac1ec886100ca 0x149c3ae87190e52))) (q (q (w 0x218c3ad877112ae 0x20fc42e88010176 0x9c004885f10ce 0x18d41e98bce8013) (w 0x2834015c9e115da 0x3f400382f70f0a 0x15ec07c89cf104e 0x1d6c35a87fd1092)) (q (w 0x21cc4c78ee88177 0x23c05d89870532 0x1d6c42588531092 0x72660585468177) (w 0x7244c381fb043d 0x211c5b38c251a02 0x212404785530176 0x1cf442588530ffa)))) (q (q (q (w 0x38205dc75b0eba 0x187c3138b770ca2 0x18c415680fd002a 0x21244218055146e) (w 0x46c08f88530ffa 0x15626f8027108a 0x1d841b58025006d 0x357c18f8da71726)) (q (w 0x2402a80cb104e 0x13dc3ad86b510a6 0x1ac458a4037804e 0xa6c1a840558836) (w 0x25b45608d5f1612 0x15442182ab104e 0xdc4c38299092a 0x212c42987fd1092))) (q (q (w 0x1d7438186b5108a 0x28dc36f86310eb6 0xde01380090176 0xc7c30386f70c09) (w 0x261c065c21f0177 0x1d7401b884709ce 0x214c425875b0e7a 0xaa01bc009004e)) (q (w 0x1c17b878d08d6 0x3e44e78cf101fa 0x222c404808f0af6 0x1512015c75b0d6a) (w 0x20c1d481a70642 0xab407e801503fe 0xf7c31d40e19376 0x28bc0b0867d092a))))) (q (q (q (q (w 0x38467882d70192 0x222c404811d09aa 0x1d6c38186b51aba 0xac4478a370c62) (w 0x2243c640e18242 0x202407e819b05ee 0x2582044c8951116 0xbfc06e82cd037e)) (q (w 0x357c064821b0642 0x4844048ac105ae 0x1dc4316875b0d6a 0x3840448be08193) (w 0x324678815f0056 0xae0908895111a 0x18ec14b874b0811 0x125424d8d1301d2))) (q (q (w 0x1a2401588910532 0x222c40480fd002a 0x225444680c919e2 0xbdc3c640158242) (w 0x25c376402b8306 0x1d6c39e8553134a 0x5401588f88113 0xdc09088091116)) (q (w 0x560048027011e 0x27da015c0f90eed 0x32c42340378012 0x32651c840c811f) (w 0xda015c02b00b9 0x2bfa00ac0150212 0x15ec52a86070b6e 0x12c416384b2806f)))) (q (q (q (w 0x10ec20583ab065a 0x7bc76e80770f0a 0x1ac37a87fd02be 0x28dc31881650032) (w 0x21141dd80cb8e8e 0x384155808e81c3 0x1d6c3ae873d1096 0x214c42280cb109e)) (q (w 0x94414d827e811f 0x2e943078b0904ae 0x23c413896d1582 0x1d6c3ae80cb109e) (w 0x1ff442480150012 0x2114013884b10a6 0x109c12c86be811f 0x24c44eb836a8197))) (q (q (w 0x18ac3ac847881c3 0x1844602879a81d3 0x2f742ea831f0a9e 0x15ec01b8a550c0e) (w 0x46e1bb88e081fb 0x13dc4548a390272 0x3f649980fd0273 0x2fc2e085d70199)) (q (w 0xa0c23480ef086a 0x337c75781450e02 0x1e6c0c284390306 0x208c455815f05ee) (w 0x3f432481491142 0x3734523880e817f 0x93405f88b91d76 0x225432481491142)))))))) (q (q (q (q (q (q (q (w 0x46a05fc0fd117a 0x1ac49980c91472 0xd4c3ec80c70cbe 0x20f444a89a70f7a) (w 0x94436640c9817e 0x336371807904ae 0x3064036867d0609 0x22f449687471aba)) (q (w 0x269c3ec87bd0192 0x2fc41e865f06a6 0x9c4558823112a 0x1b604780150012) (w 0x12245e7800712cd 0x17542a7836b07d6 0xdc52a860717ba 0x29402240078af6))) (q (q (w 0x2dac03b83210646 0x20140b281ff1762 0x18c443f888110fa 0xde51b87470b3a) (w 0x15e41b54007800e 0x23dc4b18877120a 0x1e4a05fc13900be 0x32644c87b5030a)) (q (w 0x112a003c0bf000d 0x369c248836b0e2a 0x2b046af8241063e 0x2fe26f875b0d6a) (w 0x9c00480070bd1 0x3be14b836a800f 0x4e4248805f06ee 0x21f4402809680bf)))) (q (q (q (w 0x16745a9893f10fe 0x1cf435a815f18c2 0x154c3bc81650eb6 0x1b40038027006e) (w 0x227201bc015011e 0xda07ec83914fe 0x46e013806d0556 0x227437e8b3918dd)) (q (w 0x2220a2c96311ee 0x22644c880d112e 0x2240a4cb3909d1 0x2272044c06b028a) (w 0xb8c133414593c6 0xc8c05d825a8337 0x2694376824d0642 0x1cf41568089028a))) (q (q (w 0x35744dd875b0eba 0x28dc3188165019e 0x9c08d874702be 0x23c03680070012) (w 0x382044c037002a 0x33c3c988ed052e 0x13ac57c829c8177 0xf0c43980bb163e)) (q (w 0x1d6c248836d06ee 0x59403587710e32 0x1d1c0678a370c62 0xc8c0cd88b68177) (w 0x36d437688330642 0x2ec1e18bd706b2 0x23c03680070012 0x9c0448747006e))))) (q (q (q (q (w 0xe9441840bb802a 0xf0c5eb86ed15a2 0x2ec51b863102ca 0x5400380370112) (w 0x2382003c06d011e 0x153a01bc5d5192e 0x1d1a036c57b17ba 0x67c22a4089878e)) (q (w 0x2cc4001846501ea 0x16f401b819e811f 0x2404440378b86 0x1b2003c007002a) (w 0x2a64205401597c6 0x52044cb3900d6 0x33c02f401588ca 0x21642728a571602))) (q (q (w 0x9c0048007107e 0x28dc37a83f680bf 0xbe205dc8570cbe 0x126c278892b0cde) (w 0x241d182990046 0x217c433883f10ba 0x218c2a984e510b2 0x17c3ad873d0e06)) (q (w 0x8e003885b004e 0x2c04067814914b5 0x24011883f10b2 0x29c2fa4023800e) (w 0x195c05d807909aa 0x6442e880110ae 0x1c0c42c8b010cbe 0x2ee51b86f50eb6)))) (q (q (q (w 0x20a42288ed10cf9 0x125415587610c76 0x17c43182990936 0x20040048a890176) (w 0x139442f886710ba 0x2164580886109ee 0x8c51b86f5107e 0xb1a02fc027000e)) (q (w 0x195c69e8079014e 0x2184272880110ae 0x2164580865f0032 0x254451b86f5107e) (w 0x24011805f10b6 0xa2c55f4023800e 0x2d8a02fc75b123a 0x167203cc0230012))) (q (q (w 0x2ee00480230892 0x2ec42b808f0171 0x9c27b80090046 0x18a2003c00700f2) (w 0x1732004c35d07c6 0x8e68c82410a9a 0x25ca013c0070a72 0xdaa03cc57b0882)) (q (w 0x2e7c0c6408f9bd6 0x79469b8d870362 0x2e9c0478ae90b0a 0x1c51a853902be) (w 0x2ffa047c02709f6 0x8b412e8df31826 0x37ac60240bb8a72 0x13ec04780bb8176)))))) (q (q (q (q (q (w 0x1c2d58007004e 0xb3c61f8604804f 0x3682047c0070bee 0x160428a856b04c6) (w 0x176c2ec836b113e 0x1c2a0853f011e 0x257c18f8d56811f 0x17ec478836b059e)) (q (w 0x1c04785f30bb2 0x261c48b8890811f 0x1e342f8878a81eb 0x1cf42cd82591352) (w 0x149444f836d0eb6 0x46e00385f70bb2 0x46c1678a910d7d 0x1e2a08dc0f50a4a))) (q (q (w 0x1b7c4d4878d1a36 0xdb451b81691832 0x17cc2ec82cf113e 0xb1407a811b0bf6) (w 0x9c55c815f011e 0x270423f408f800e 0x229c21440f59376 0x182c4c388831036)) (q (w 0x269c26e87c88237 0x46c20d884306a6 0x1a5c386411b8c16 0x54c17082dd0c56) (w 0x333c0334145849a 0x8440a2806780d6 0x20145f08da30f5a 0x57c20d842110fa)))) (q (q (q (w 0x150420885050bc2 0x1c2a980270c16 0x516047802714ba 0x22040ff806712d1) (w 0x9344218be11b46 0x514208815f0836 0x145c2a08c090086 0x23c08d8d59193a)) (q (w 0x9c52e8007004e 0x19ac39a8b9a8087 0x1d2417082dd0b2e 0x9344b4847f02a6) (w 0x36ec45f821118be 0x14940af8c9d0a2e 0x225c40688470a82 0x332033c89d11f2))) (q (q (w 0x20c450b865f0032 0x227420a8067028b 0x203444b887b1112 0x9c0038043108e) (w 0x186c17c84e28087 0x25f447380d10182 0x1af403b807d0cba 0x2f843d681530d6a)) (q (w 0x24fc43e8843100a 0x57c20d8423049a 0x1c28b860b14ba 0x317c126815280cf) (w 0x57c03388f9113a 0xf6c2fd82cf004e 0x17cc2ec88f106d6 0x3562021c0070086))))) (q (q (q (q (w 0x51444e40678236 0x203444b887b1112 0x9c0218067108e 0x43834043811e) (w 0x21243fe884f0f4e 0x17645bc40018106 0xffc1b6889f0922 0x473586631302)) (q (w 0x145c28285e11206 0x7fc4a140018106 0x94c126832f01f6 0x1ebc44882111702) (w 0x2114404888b1dca 0x327461480830002 0x18ac09740018a2e 0x125c17082dd0e12))) (q (q (w 0x94c1268211093a 0x20143d68da31702 0x443c887d1106 0x628b8c9d1852) (w 0x23bc333893f1df1 0x19e0418dad0dc2 0x25f45bb80c111fd 0x1af403b807d0cba)) (q (w 0x93449f81530d6a 0x220c4028be10f5a 0xdac1b683db00ce 0x17cc16785d9113e) (w 0x427f85250bf6 0x628b88f102be 0x160c1d586a51b8d 0x36ec49480c5049a)))) (q (q (q (w 0x21ec44488f9113a 0x32740008c5f108e 0x1342000c15f1852 0x11dc0b086ff07be) (w 0x244c3048a170b7e 0x47409088091116 0xdd2016c02d19e2 0x42f4406798ce)) (q (w 0x600380270086 0x210a013c257069d 0xb4c013404398fa 0x1fe03f84b4804f) (w 0x600380010549 0x186c047c37113e1 0x2d0404385ff0e66 0x1c0c31886df0e52))) (q (q (w 0x28dc1d98957065a 0x210c68e884d0eb6 0x14a062c7fd1096 0x1ca40758d4f0132) (w 0x1dc44ab84ed0e32 0x21fc43e88051102 0x4842ce80070bc2 0x163c24380c500a7)) (q (w 0x1c00082a509f2 0x9ac1ef85ca81f7 0x18cc0418d3f1a86 0x2642e680b31aba) (w 0x223c27680eb1a9e 0x21142c785e1090e 0x13e443c888b1012 0x1ca444687710e32))))))) (q (q (q (q (q (q (w 0x3ec000800712ae 0x47408c864a8167 0x46e151848c81f7 0x2ce00380b30549) (w 0x2322097c6c10775 0x242c0688b9d0646 0x1ad45fa87ad16a6 0x20143ad8b010cbe)) (q (w 0xeec097887d1106 0x5162768130825f 0x4be059812f000d 0x222c43c839b1121) (w 0x2ce059812f1012 0x2ce05988f90da5 0x2d32097c4f9090d 0x12342508c4f0716))) (q (q (w 0x11dc3a380cf01ae 0x32fc02a8b41162a 0x2114421884f104e 0x1c0c2f088490ffa) (w 0x28dc36f86310eb6 0xc8c4cd86d8831b 0x1fec37189910642 0x1ad440d88a71072)) (q (w 0x1c3b8862d0eb6 0x2741c583b48337 0x11b45a683fb0a16 0x1244246836d08a2) (w 0x66c20d8067189e 0x1bd436f83f70986 0x4bc3b88a0f146e 0x6406780070242)))) (q (q (q (w 0x202a0cdcb010cbe 0x36c19083230092 0x20b40138a3b1322 0x66c43e8883100a) (w 0x2c0432f81210032 0x3574319875b0d6a 0xb40b2419b825e 0x20bc448807f019a)) (q (w 0x2024445860b10f2 0x66c016ca370c62 0x4003812f031a 0x4be00382a50166) (w 0x3162c780c51089 0x14e062858f00a5 0x16d42e28451031d 0x223c13884ed143e))) (q (q (w 0x314029888d105e 0x14e0038771141e 0xc8c3dd80670199 0x1bd45168df51476) (w 0x4846ae8633146e 0x197c5808019019e 0x9c0a28a3a80cf 0x220c402882d1102)) (q (w 0x484033887f10fa 0x18cc3ad86b50bc2 0x14c0c6802d1aba 0x400389570e52) (w 0x15fa016c12f0166 0x1c097802d09ee 0x1f32000c0b30002 0x197c1a980731d16))))) (q (q (q (q (w 0x21ec44488311712 0x57c0598001108e 0x8bc6488df28003 0x359a016c2e70b9e) (w 0x14e3708dad06da 0x104402988ef02b9 0x15ec68c89730482 0x1ce27d8c1080cf)) (q (w 0x1a4003853900ce 0xf445044067800e 0x327437e8ec70167 0x3612062c5631812) (w 0x3ccc64e81a10166 0x312059c5411812 0xdaa066c41b1852 0x33c0848c011592))) (q (q (w 0x11743338c7902ca 0x20c06681cf00a6 0x20aa029c0070002 0x31463a800f15e6) (w 0x2cc64e8af704c6 0x20c029853f0a82 0x622029c0070002 0x734062c6fd0266)) (q (w 0x13ec5fa841b0ac6 0x336003815f0a7e 0xa8a062c15f0189 0x1a3416781b91de6) (w 0x734062824d04a6 0x73c0008467000e 0x2fd4292853f019a 0x14c27d80010106)))) (q (q (q (w 0x13ec161800700ce 0x14e033800700a6 0x2cc1318c9d1b45 0x36642fd40c58a82) (w 0x31d2066c3d11412 0x201c1e880cd1646 0x3141e68c131e66 0x181c2c58da2818b)) (q (w 0x220c5bd8a0b193e 0x13ec5d384fb1646 0x1c0338053018a 0x38bc0e740538002) (w 0x2f341cb8083187a 0x20c415406788ca 0x2d7c033865312fe 0x14c003881d08ca))) (q (q (w 0x149429840678002 0x368c18f85711826 0x3244117836f10ca 0x19c01688830b9e) (w 0x27c2029c00700a6 0x33c25e83ab178e 0x167454086df0212 0x3160008067946e)) (q (w 0x1d1a066c069000d 0xc8c37781a904ee 0x1f403b82e10642 0x83437689a50f5a) (w 0x201443e8007073e 0x220c421875b0d6a 0x14e02980c5019a 0x31623285cf031d)))))) (q (q (q (q (q (w 0xcec7998d290355 0x15ec1e68241126e 0x1cc29c84611a32 0x4003815f18be) (w 0x34a44ca407380a6 0x43c25d87cd08ce 0x247c0a940cd8212 0x33612683cd019a)) (q (w 0x165c57b857118ad 0x334292853f0166 0x225c12680f50e92 0x46406a880a8167) (w 0xb741708323023a 0x1aa449189691286 0x1ec4059889b03fe 0x57c5fa8c5f049a))) (q (q (w 0x1cc44e8897101a 0x14c4238001000e 0x2ce1cd889c80e7 0x167444d89f90315) (w 0x283c27c884708c2 0x4059887b0ee2 0x1ca443d8897101a 0x314029807312ae)) (q (w 0x21ec05980070002 0x14e029880d112e 0x14e403c84fb0175 0x4033806880e7) (w 0xeb42e64067800e 0x284a059c75b0e7a 0x122406781b908a2 0x14fc1be8c010a42)))) (q (q (q (w 0x31603383ba8177 0x160c2fb815b13fd 0x2a3c59b845d090a 0x3361b58c570bb2) (w 0x20e2090caf7174e 0x20b441987f90736 0x17142288684825f 0x4ce27585b10b6a)) (q (w 0x4644e08beb089d 0x16740418109023a 0x5166ae89bb0a0a 0x47403e83230d99) (w 0x9c662820d134a 0x220c440875b0d6a 0x4840a2887d100a 0x283c09782710266))) (q (q (w 0x19c02980c50ee2 0x143a0a2c0070002 0x6644098cff1346 0x1dc438c862d0326) (w 0x229c55e82c882b7 0xd9c2ce824d0d12 0x35744dd87710c5a 0x1fe51b863100fe)) (q (w 0xbbc4af80b10f59 0x34446d18549059e 0xd4c3e48c2515ee 0x2d2c61e86008163) (w 0x16c42da85c508a2 0x21fc058888109da 0x314138815b00fe 0x1dc45078067025e))))) (q (q (q (q (w 0x51427c80530002 0x2fac4f84067800e 0x11745ab407f86da 0x361a058c48d0922) (w 0x17142cf40c58396 0x6e42928eea825f 0x51611e89b3160e 0x11620aec6210d5d)) (q (w 0x6262da85b108ea 0x2621080090c11 0x5920c5c49b1319 0x18c4052829104f2) (w 0x28dc5b58bb10e8e 0x36c4668372831b 0x9a430a418f81ba 0x1e8415e807d04e6))) (q (q (w 0x9ea0ccc7710c5a 0x1f415e82bb051e 0x19520cdc0470386 0x26e402682130c42) (w 0x36c06e81610886 0x1d6c39e8008809b 0xddc47281fc8013 0x2be4454819f86d6)) (q (w 0x58c0cd8166834f 0x17ba0cdc6670d3e 0x23ac07741ab85b6 0x21430f864481df) (w 0x114449241b18032 0x288a0dfc4eb0b6a 0x171461c41cb8742 0x129c254859f0abe)))) (q (q (q (w 0xc320e6c9570e52 0x18cc1358c6d0956 0x1a3c1ab41cf9aba 0xedc0e781a90c96) (w 0x348c62285610aea 0x255c39487f91066 0x75641a81c5037a 0x350a0f2c1f51029)) (q (w 0x19c459641cb8396 0x1b7c3f48ae7089a 0x289a0fdc7ed146e 0xc9c19481131236) (w 0x9c45148cc50016 0x18ea089cd5d1376 0x62c14c84950012 0x20644e580e283fb))) (q (q (w 0x4dc27b40e3923a 0x2e0c35041378172 0x7fc05c846509d6 0x87e05b88de8427) (w 0x6ae3d381ab10a5 0x16d422884c10d41 0x1db2129c771141e 0x34ac76a8c450482)) (q (w 0x2bac4aa425d83fe 0x68434c42679b2a 0x6fe0df8a6a8343 0x9ae29f8c550bed) (w 0x6a213bc41f0925 0x2431c82510536 0xd3c01385eb1abe 0x1ad43ae84950936))))))))) (q (q (q (q (q (q (q (q (w 0x1fb43ed875b0c1e 0x2fec3f985270fc6 0x1fac3fb87ef055a 0x1fda004c553000e) (w 0x2400387e3022a 0x9e627c8a6a8013 0x1e1c04581c30809 0x15c42ca8411084e)) (q (w 0xaf2045c5270ad6 0x70c52284430362 0x7d44c881250246 0x1cf434f87190116) (w 0x9c43ad8d5d0ee2 0x217c42d886310b2 0x24003883f1002 0x211a045c3f509f2))) (q (q (w 0x1a7c25740938126 0x9c41568d5d0406 0x9e404582ad0126 0x24e0b98a2a8117) (w 0x15ac04285711781 0x6402481f50c86 0x26e449d82bd03ee 0xfd4126893f0386)) (q (w 0x1d6c39e86b504e2 0x22cc6ae869f1376 0x228441188ab117a 0x1c045885310ce) (w 0x17c42b408589f2 0x217c42d886318ee 0x2142a9814710ba 0x22e0a3886680bf)))) (q (q (q (w 0x13e4230808500be 0x21cc30b8ee880bf 0x6ac38284e2810b 0x5d40bc8d171dd2) (w 0x32c3c2814f108e 0x25b441f884700be 0x212c4298527055a 0x38da065c84f0012)) (q (w 0x149c3b881fd0e32 0x70c42e85530247 0x217c433885b10c6 0xc84074412580be) (w 0x257c3ae825704a2 0x3a616b875b1582 0x2edc0a3c1750a31 0x6c616b8bd70357))) (q (q (w 0x352a0fbc1250012 0x1ad40b4878104b2 0x5e413041fd8eb6 0x28ac0b987d9064a) (w 0x32c00482ad03fa 0x260fb88bd024a 0x2600481f70115 0x14944b988d91471)) (q (w 0x1c64511850f06da 0x70c23084eb0ee2 0x2364602408b90be 0x25cc12089b91d3a) (w 0x143c1b685251a32 0x70c3b887191446 0x301403640cb90be 0x32a00ac01508ca))))) (q (q (q (q (w 0x1184275805f0116 0x2408a805f8012 0x15ec43a80148117 0x143c2928022802b) (w 0x22cc6e787710e32 0x13ac156805f0116 0x742004c00908c2 0x1f8c4af87a3064a)) (q (w 0xab45fd87e3022a 0x8e00387e10012 0x213c02fc25907dd 0x1d6c56086b501f2) (w 0x22e0118009107e 0x2aea065c17d0ef5 0x38ac67f82b70b8a 0x357434f875b0eba))) (q (q (w 0x149c0e1850f09d6 0x3384092c7710e32 0x7de156885f10c6 0x7dc16b8bd70a31) (w 0x33bc61641fd82ee 0x13e442f88750386 0x15ec23080f909d6 0x1ad438c808b03fa)) (q (w 0x8c004875b0ee2 0x22e0fb883e8047 0x1e040fbc1770fb1 0xab4670875b0d6a) (w 0x1fdc43388530012 0x67a004c023000e 0x7f657c8023989e 0x17ec2fb8a6112dd)))) (q (q (q (w 0x95e03e864c84a3 0x314212cc2ad0689 0x1240d6426191f6 0x1ff442589b91276) (w 0x9e657c8260835b 0x9ee00484f914d6 0x217c0e1816d0a1d 0xa4a0b6c7710e32)) (q (w 0x10f4275816d0446 0x24156825904f6 0x946167825082db 0x217c13881c3056e) (w 0x283c6ae869f107e 0x13f42d8427b8ee2 0x56c335427d8a06 0xf9446181ad0e6a))) (q (q (w 0x10942cb85010442 0x1d6c39e891f0a4a 0xa541268d5d1376 0x1ad44d280270dda) (w 0x33fa0adc27b0eb6 0x213c55e885504a2 0x357434f82ad02b6 0x5b41528771141e)) (q (w 0x1d520adc0090aa6 0x65410a8205014a 0xadc15d80490032 0x70c4dc893b19fe) (w 0xc840dd8e3e82db 0x204c138832319fe 0x9341a4816d1096 0x24620f809082db)))))) (q (q (q (q (q (w 0x11442888daf0b3d 0x33c248848d06da 0x1c646ae869f057a 0x2443c341ad8ee2) (w 0x29415d40918306 0x24e4019815a8443 0x1faa004c15b0012 0x17c5604033930a)) (q (w 0x56e156803e80bf 0x213a0acc16b02b1 0x5ae429883f17ae 0x3a743d480e5124d) (w 0x5d46e980b7093e 0xe1c01a425190b6 0x249c4c9806b1d3a 0x283c55081bf0e76))) (q (q (w 0x2dc63b40358ee2 0x9ee3e3885914de 0x6fc3d48c771b05 0x33fc06781b9006a) (w 0x357434f827110a2 0x94413d8771141e 0x2442d875b0e06 0xf140f2856c806b)) (q (w 0x39405885811592 0x94413d8035007a 0x219c42d875b0e06 0x24006815b055a) (w 0x37bc617403582d6 0x340ad82ad028e 0xd45eb82d70012 0xb4419186e6828f)))) (q (q (q (w 0x1bb44d2877105a6 0x208c45588bd037f 0x14142a98035028e 0xd60b582710012) (w 0xec41b4817d1add 0x51c0ac88f0828f 0x3401a815b016e 0x2fa42d840358012)) (q (w 0x1dc4507846109d6 0x51e01a883f04e2 0xb4c16882431c7d 0xce43ec878117a2) (w 0x1d6c35a85050aa6 0x9c43b88a0f04fa 0x4a408a88a11046 0x4a60a380350012))) (q (q (w 0x214c0a381150069 0xc940be8b4e82b3 0x3e43fb83390fb2 0x4a40ac875b0d6a) (w 0xd4004800d055a 0x3b409e4035828e 0x352427a802f0542 0xd41568009001a)) (q (w 0xd605b8856801b 0x240068a4f0265 0x227a076c83f04e2 0x17dc2fd85d90a2a) (w 0x3405d80cc8253 0x176456d40bb8012 0xdaa066c8f106d6 0x9ac2fd41339306))))) (q (q (q (q (w 0x181c39d8bce827b 0x2ea0a3c581078a 0x24006812109d6 0x341205dc259028e) (w 0x2459082631a22 0xb3c0d54147801a 0x176429285f719ee 0x15c42c0836b0586)) (q (w 0x56605b875b0e7a 0x23c40ac82631a89 0x56e126859682b3 0x2412c8159028d) (w 0x4ca0a3c0bb001a 0xb3c094413391e2 0x34004884f0dda 0x4a41388d208253))) (q (q (w 0x361409985810253 0x343b88a0f1a22 0x4a20acc4eb0012 0x1dc40ac8a0f0b06) (w 0x2ec0a380ed09d6 0x227413881be81db 0x211c42d880d112e 0x1784282855301da)) (q (w 0x3ab2076c00d0012 0x89c68c807904be 0x2400680ed0a72 0xf4c20184e880f3) (w 0x3c6c38c750a46 0x3512007cb211a22 0x98c090800f0b02 0x3b66888d84801f)))) (q (q (q (w 0x2400680bb0265 0xb3c4af89348243 0x2ec05b81770bf6 0xcf40c1831f0a82) (w 0x3b409081b31aae 0x240068079001e 0x3405d80cd001f 0x1d1450440bb8012)) (q (w 0x3e03c800f0176 0x9c44c884bf0b69 0x2ca03cc771141e 0x213c4218043049a) (w 0x294a021c7fd107e 0x1bb44d2802705a2 0x24533800c8177 0x22ba004c00f055a))) (q (q (w 0x357c685400d8bf2 0x3574319875b0d6a 0x32ba007c2710012 0x33630a866d04e6) (w 0x27944cb8215003a 0x149c2958b5305a2 0x20fc4278acb0386 0x212c68e8c7b109a)) (q (w 0x1ad415687fd1092 0x1c646ae89bb0eb6 0x3b60048771141e 0x329c69585911a85) (w 0x217c431886107b2 0xb3c0d64121855a 0x22d4456816d0386 0x9f434f875b0d6a))))))) (q (q (q (q (q (q (w 0x3b40908a0f04e2 0x1dc438c89570e52 0x17840048d5d1376 0x48445a8bd71172) (w 0x1c644ab872901da 0x246ae89bb0ee2 0x34ac1a38cfe8253 0x4ce1388a290386)) (q (w 0x9343768a7b1639 0xc8c09988af0406 0x28a42d2831f0642 0x9c4090812903fe) (w 0x1d6c39e82ad01da 0x1c646ae869f1376 0x244ab87290ee2 0x155403c885881db))) (q (q (w 0x231c2f883ab0aae 0x1cf41cc838f1362 0x218c51b86df0eb6 0x4860ca85a480f3) (w 0x10e28280510085 0x1e9c021817b108d 0x20fc4278bd702e2 0x1ad407684fb055a)) (q (w 0x10e12c80090eb6 0x54431b857319a1 0x2c5403c8477039a 0x2dc42b8c771786) (w 0x1d6c38180ed10b6 0x283c13e89570e52 0x33140ff88630ee2 0x244308a29063e)))) (q (q (q (w 0x35a2028c04304e2 0x7a416c88570226 0x357434f84fb10ce 0x20043b88a0f04fa) (w 0x55203cc27110c2 0x424603817709e6 0x10602086048253 0x21640aa8277088d)) (q (w 0x1e409488570082 0x3314514831f00a2 0x13ec431886103fe 0x2451b86df01da) (w 0x106021827104b2 0x14645a824d1485 0x24fc49e81731ce9 0xc943ad86b5049a))) (q (q (w 0x2a4203cc2ad06b2 0x1f5445e8ac102ea 0xab41ac832500f2 0x1ad405d88b480f3) (w 0x283c138827d0eb6 0x35744dd81210ee2 0x2ac09786028177 0x70402385710c36)) (q (w 0x265c4a98623163a 0x1ad41268027127e 0x283c13e875b0e7a 0x35744dd81210ee2) (w 0xc8418f8cc503fe 0x2ae1388a290646 0x2dc441863f01e1 0x28a419280ab0faa))))) (q (q (q (q (w 0x1e42f080bb03fe 0x9c46ae89bb0a0a 0x96400480ed0082 0x2143f040418086) (w 0x20fc0038853149a 0x15fa021c75b108e 0x17da03cc041055a 0x173c41f895f059e)) (q (w 0x213c02185cf14a2 0x1f82021c041055a 0x20fc003885300be 0x10c4278041054a) (w 0x8942b888648087 0x155c1fe405f83e6 0x18fc2228075083e 0x1f5c07488b8810b))) (q (q (w 0x2a52055c8a5102e 0xdb45d640bb82f2 0x70c09289ef007a 0x1c64156885f10ce) (w 0x9345d440e98ee2 0x1040748bd70156 0x246ae89bb0086 0x2ae00382ad007e)) (q (w 0x2ac43181b11179 0x2ae00382ad007e 0x24340ab80e303f5 0x125419081690fce) (w 0x1f6c3f6818b016e 0xcc02d8bfb0fee 0x243f187eb0fe2 0x2ac28280070086)))) (q (q (q (w 0x9ea019c041055a 0x1041568251026e 0x28dc4be80330156 0xce433885b0012) (w 0x27442c9868f0771 0x70415781b716d6 0x265c58e81a90e26 0xb44191862b12d6)) (q (w 0x9c45588a11d76 0x2f5c37689a500a2 0x26ec0198121049a 0x1d6c6ae86b50e7a) (w 0x10c0208009055a 0x1fca019c0ab0a0a 0xcc4318c0f0356 0x3cc2019c007055a))) (q (q (w 0x104152405b849e 0x29cc6a140338066 0x2ae27585cf10c2 0x257c2e682d106a9) (w 0x15c41f089cd063e 0x22d476d8d430ac2 0x1ca405581210446 0x10c6ae89571376)) (q (w 0x10603c84eb0082 0x1fac3f9805f0fcd 0x16c6b5405f8fc6 0x219c04580b710ae) (w 0x964021886310c2 0x1f5202dc0330012 0x24f43768a910306 0xd64192817b007a)))))) (q (q (q (q (q (w 0x357435a89bb00b6 0xcc02182ad0eb6 0xce004804104b2 0x26ec12e80b710bd) (w 0xcc3b887191aba 0x1060048861107e 0x10442b81131a11 0x1c3f1885d1002)) (q (w 0x219c6ae869f05b2 0x24430883f04e2 0x217c292851c8083 0x127c0dc81c3121e) (w 0x10401e87a919fe 0x219c41f82ad09f6 0x1060048d5d0d3e 0x2184081813910ad))) (q (q (w 0x5cc3f1404390b2 0x41442b405b800e 0x84c42c8043016e 0x218441f8033055a) (w 0x16c42d80410012 0x11c00d86268083 0x254c11c863d04de 0xe5423e8a291762)) (q (w 0xaa418f824107c6 0x243c38d894916ca 0xf43d4849f0d56 0x2004156885b0082) (w 0x20fc0ff886710ba 0x35744dd875b0eba 0x6e004803310c2 0x33fc0bb800b0f8d)))) (q (q (q (w 0x357434f885d1002 0x2c05a80328017 0x1f8c00d817b007a 0x24156883f10c2) (w 0x193c06f400b800e 0x1c00783230c46 0x357434f8961003e 0x206200dc27110a2)) (q (w 0x1df43df8a2f02fe 0x2fec00588210f02 0x1ad43f087f7055a 0x1c3f580070eb6) (w 0x1e040e8877c803f 0x1d6c35a801f1042 0xab43f08bfb0fee 0x136a00fc00b000e))) (q (q (w 0x212442586ad0386 0x5d44e240418ffa 0x7c156804119fe 0x1a7c16b895f184e) (w 0x2b0412382431aba 0x10c2020c14d0016 0x10ac6cb80cf1742 0x1a7c613801f0082)) (q (w 0xcc4af831f1aba 0x2427d800b05ae 0x18540a18c448083 0x18ac2968021099a) (w 0x31ec62e80a504d2 0x21244268d1d0f8a 0x33fc15d89610ffa 0x2415689e90386))))) (q (q (q (q (w 0xb5c4af80330b1e 0x1dc438c8d5d0d3e 0x91c12189570e52 0x2343e240439582) (w 0x6a023c7fd1092 0x33143e787c10146 0x11c19283211b2e 0x125424d80b703e2)) (q (w 0x10c4a48507093e 0x257c0048041057e 0x1ad451b897d05ae 0xcc6ae869f0eb6) (w 0x2b0412382430482 0x2e409c401b8016 0x2427b8033055a 0x181a021c01b0083))) (q (q (w 0x1e543c5878d04da 0x2415681750172 0x2427b8043003e 0x10ac18f89570e52) (w 0x257c00f8c270036 0x350a021c00b05ae 0x16a43ca839d177a 0x36a42b8853b1cba)) (q (w 0x2e4c21580430c0e 0x1ca4613801f0012 0xc7c560824112ae 0x2c16b803312be) (w 0x1ec51340438036 0x2940cb82911972 0x258427f8047020e 0x184c0f884510576)))) (q (q (q (w 0x10401587610386 0x1dc400484f713d2 0x28dc4be86f512be 0x90c6ae869f1376) (w 0x126c24a8ac1048e 0x1ad402182bf145e 0xcc00582d70eb6 0x3c62015c01b055a)) (q (w 0x11c19287d30426 0x2dc30381f10ae2 0x28bc24a849b0056 0xc7c00d8043057e) (w 0x1ad43948243048e 0x255c560895f12fa 0x241568a370eb6 0x349200dc00b05ae))) (q (q (w 0xc9405d402b8496 0x92c3cd802b0fb2 0x214c00f800b1752 0x1d6c35a88a11172) (w 0x2400d8d5d1376 0x24c6138d4a8057 0x53400d801f0016 0x10e72e8a188083)) (q (w 0x5a43cd831f0482 0xef2023cc2712be 0x2ec444a8e5d0212 0x2044120800f169e) (w 0x1043ec8bd1064a 0x3aec3ad86b50056 0x6c42988b91142 0x2c0198009055a)))))))) (q (q (q (w 0x350c13285508037 0x180418f85711452 0xfbc00f402b8c0a 0x5dc06540418036) (w 0x309c00f80410f02 0x6c3ad86b505ae 0x3a545d440418016 0x35744dd801f0016)) (q (w 0x16e004801b1172 0x2c007832503ed 0x104429801b003e 0x11c0c08a2a801f) (w 0x2d3c0c28a2a803f 0x7c3ec83250f02 0x1d6c35a805b001e 0x6c005804110a6))) (q (q (w 0x1ab2005c033055a 0x2f2c29b400f84d2 0x86c123800e8037 0x1a7c4af8169056e) (w 0x90c49d400f9aba 0xcac669401f83f2 0x1c3c4af8169001e 0x1784019858f1a3a)) (q (w 0x1c640e188490ffa 0x26ec00f8771141e 0x20fc425800b1aba 0x13dc2bf8009109a) (w 0x1060058009055a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8265123243002826334239),(1,14698537099),(2,1805962143481282566),(3,16644522015),(4,15772106807),(5,16644522039),(6,8855491124144945102947),(7,2332724712074983818091006372626460),(8,136905372590158),(9,657604719695413264),(10,614091105937186063475526975602),(11,292764215570391063),(13,2434166482744992814041768730624034),(14,517972787932028935),(15,11142315362309909176365),(17,1121528264047321292),(18,14161666199),(19,1441214007528054825),(20,131953945624688),(21,1630437213177995323),(22,1121528813870047346),(23,129208119517298),(24,15100739608),(25,16107651127),(26,15502786624),(27,337600155644457797560260334780218801733746),(28,1058472921126355058),(29,136901345615986),(30,136351656902713),(31,1117024661198323742),(32,126456319918135),(33,8892371078407831822450),(34,1193230081073228214747435902632605035847106570),(37,14942200488369695350790),(38,262474420308425724203454652439),(40,96723216235223459558146113),(41,8265069188811980283935),(42,3925385819705789055910756245440643864077787163),(43,1116992773749702686),(44,136905372401833),(46,120408737988662),(47,75264487717085623543021598),(48,1085496717980836020),(49,1288079523287515147),(50,56219293845156250314334235),(51,67707446794710361238413343),(52,16712081486),(54,9150670557278186914000),(55,15503843478),(57,1121528813869736051),(63,12323411438968116994079),(64,9150666050928169631809),(66,911224825362320089969479655441),(67,1288079526508879883),(68,1013423725679099919),(71,12322888955435275247623),(72,827030392740478430057110962207),(74,55009703870686927526289433),(75,61146942257474661218891827075759939618),(76,4036598235580089173313597255656979784693776418),(77,113263322300587),(79,30790016876566),(80,1085482420772519966),(86,111838108835827811588194388),(87,68006025366425663801868302),(88,127008291520662),(89,2434168957718266375670546225823778),(90,16175079538),(91,1892559),(94,950359589014364275),(95,596751179604727032687041716279),(96,16617317561419300461217300369379508230),(97,386577386038335467288713041540026365878298),(98,1040430481513177223),(99,117108525703282),(100,1035883995830878224),(102,33798563564536711057407633580128467764726517219334),(108,8264852997331994927168),(112,954876934147416206),(115,115462613704839),(117,492748808054210104164368166968831292932130),(119,113813144911986),(121,1121522766153654479),(122,15975330763532558131214),(124,11807001703885046292535),(125,255045873415228714428810911771),(126,72542264296176517663350800),(127,84122774093888),(128,43985767284767),(138,1085496710933258295),(141,1121497474567291030),(144,166042362454051),(145,299615948062362642307487637542),(147,1121528814205984993),(149,1117025214175772877),(152,163354645944955315847759547251088553164831),(154,120410080764061),(156,74962293200719308108980338),(157,13208544363248182157350),(158,136904701477048),(159,1013423178338525206),(162,7464753769372479635652969414926350),(164,123708950888562),(165,109412029908202684592807978),(167,129207314800754),(169,2398328957551734112270),(173,1657386792527921217),(174,1427659774782160902),(177,157232243359766),(178,157232243359758),(179,157232243326990),(180,4362534960),(183,120410080534685),(184,1441214007528054809),(196,111838108831314865574789138),(197,66528037576777),(198,34458333727990772433936410),(199,193140409412957761349448032266),(200,80273610948643),(204,2332742053813523996023376488685590),(205,130870426294835065087320086),(206,94018043199622),(207,14228775116),(208,9150666051473898553478),(209,792374110366181863118170431506),(210,111234457600773039487164461),(211,129207784562802),(212,14905419600110310195234),(214,75262421190800376928288806),(215,99515601338502),(227,53331615801361),(228,9150670557277851033714),(229,4036922184393296484779275815621067995141685282),(231,34760565327021164353462314),(234,318542514434560526362806688835797975908391),(236,132506923581613),(237,166030081343529),(240,8671010155020405497970),(241,29922832695026112912244742),(243,1121528809910419486),(245,132506252435667),(246,132506923434153),(247,157232243359761),(249,16711041085),(254,9187559541825978777807),(258,10994736881380184383498),(260,1040418382992457758),(262,4169414556357505572878),(263,128654404575370),(267,3033037474736217297269997036726999103628779534),(268,10994750418568285085706),(270,819742553087410230),(271,9150593980686123450457),(272,11437233557519047376915),(273,136896848994369),(275,16174653495),(277,50033080918045),(278,1121528813870252205),(279,16711524466),(297,66194370739048437453832234),(298,1441218405574451217),(299,411077715827796721407591144832127819989007),(301,50183103494211076549645555246727299116),(303,101716705247376),(304,75264487744113821666082931),(305,15772434605),(307,747788327911550634074047643678),(316,616566683784301921467476074611),(318,203417369485362),(320,69520835506141546326319119),(322,124257364500594),(323,1116992773347090492),(324,465521978768795551508016021619),(331,14295416946),(332,36574212409954727766007896),(335,1482931),(336,129208119640178),(338,2039922),(340,6510313560),(341,1035941726030602337),(352,132505043869831),(357,47756739275831659442077726),(376,136905372786857),(377,13356429060913209434171),(378,202317723639856),(379,450395699146907665),(384,136905372393550),(387,9187564043226381131891),(393,120410617651387),(394,436884901674221593),(421,175926223011896),(422,175926223011888),(426,4021732517377980375074),(428,1117024661197561916),(429,9150666037732418633793),(433,6774919089568719059797132448415758),(435,819698567253196831),(441,1468216364308684806),(448,96723216239727610552565838),(452,837756402579013646),(461,4169414564056167366687),(463,1121528264047124633),(468,53175245827228865735690668002408251398),(477,8855364999162767032351),(481,74962256185607575357104159),(484,14943150779228225789974),(492,1053968764360220736),(495,53331616178190),(505,72540862289574374561538062),(512,1504245711217672206),(515,13872496541113814548536),(524,15053052125886106181711),(530,62129386946608),(534,12415672380),(535,8634112118189757825074),(536,74962293047573826940092531),(537,1117005969499996217),(538,14295646322),(539,292766414593581070),(542,1121525514999611506),(543,2028481148239097785172451578339351),(545,56628540162062),(548,14697775131),(554,124259512238194),(559,14295916658),(560,132506923581626),(561,120410818887794),(562,14698569842),(568,30226724568576032986357789),(569,6715317440110234370102),(573,1441187618846277661),(575,130869909614858716412370958),(577,1040451924338294815),(579,1085496717980942542),(588,517972787932479526),(598,2066283061724846440470),(600,1558296054712582170),(604,126457931768014),(612,1360166259886702606),(614,15052993577442286829597),(615,136905372393641),(617,299616249814161661050187145245),(618,1585333595798102089),(625,193520556802136),(626,981886977643372571),(627,132506588029042),(631,194620672491619),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(643,579392512634829883031310237751),(655,1080966175754780784),(665,13282160193960348811304),(673,1013409981984587792),(677,1085494511440207895),(678,16175161405),(679,9150670557827942711496),(695,131953677172766),(703,1121520564512931954),(708,50029859618835),(713,58830448975883),(714,1657386792527921232),(715,1657386792527921200),(716,1657386792527724592),(718,5301854234),(721,1116978479695863836),(722,1360219033223643171),(723,14295121943),(725,136905372786802),(731,134705409843314),(732,134705409581170),(733,10551947467966604615705),(736,134154512908402),(737,124258908258418),(741,33853944681719847509622818),(742,4362567728),(743,16712114290),(745,113813212414094),(746,16443416690),(751,1117027411990839411),(757,1693419988130267192),(758,1693419988130136120),(767,901329760518984575620118863948),(774,9150593953743793422366),(776,292766963208503313),(777,1042382087290659613793833115686),(778,32342455257716895141478406),(781,1751918947952836614),(782,1787947744971800582),(783,1769933346462318598),(784,1823976541990764550),(785,14315123789751604543522),(786,2312442300355490579888528234397714),(787,1841990940500246534),(789,15089887040847405711394),(790,3449143),(791,8634112117636982112294),(792,3514655),(794,1085497266461343889),(795,30226576990133590396829724),(799,1360130522537607185),(800,14942272545964605792262),(805,31133529438102815655477258),(806,50180385232885341968700090921890496518),(812,3514653),(813,1823976542863245327),(814,3383583),(815,50031738740750),(816,123314898163171308555829320),(818,123709756653682),(819,3547423),(820,1013393482733314071),(825,8043600130098720235574),(826,50180425894264476946820392258879422498),(829,11031603344631304355874),(830,14351814606019314769930),(833,36574175471412439178207254),(836,14351832620417824284678),(842,3383607),(846,9187564043776405455000),(847,3547447),(848,58830449360938),(851,11437233557518913028111),(857,80273610948709),(859,8265082710607321956496),(866,3367551376800496292247190837712636264982069282),(867,27505128679287941501263894),(874,15975330763531618607121),(875,1035908187906162790),(877,16321753051493542756696070),(878,74962034874184199735730190),(879,3514703),(884,819752444262621215),(885,15052993577442152669209),(886,7583834168),(888,2312442301262406305528384630046738),(889,5534437603311664840718),(890,3514715),(893,143617366974359995321851920390),(901,1053922586415644778),(903,33801217360022313011377338762068873468206637219874),(906,15638012054),(907,132506386399347),(908,3449191),(910,8855473083357954768918),(913,164713282907300588285135744695686408691735),(916,3416427),(917,14295728309),(918,3481963),(919,16174768301),(920,96723215973969593341796381),(927,226503757889592),(928,1040451924674576498),(929,62129386938385),(931,2080587798),(934,1117021357562339383),(937,62265509529834779144749087),(941,413),(943,614090803521236687583271452728),(946,517972787999858726),(947,98968060395688),(949,544997684231667760),(952,420),(953,424),(954,3481969),(960,1441187618846343197),(964,11437499269896189689875),(971,1013396788113293328),(976,2080555022),(1006,128655343222827),(1023,837749804301860922),(1025,123155973406774),(1036,9150296712870456139806),(1039,842271545871089778),(1040,1441218405574565905),(1053,2398328957551734079502),(1056,284758551601791832739608313890),(1064,30790016974870),(1074,16712040562),(1076,614066017663778581495658512414),(1077,68457675951880885720917222853313921058),(1078,594273484366372772734864588830),(1108,15168348274),(1112,43434400538649),(1115,32438948806682),(1117,124259109585010),(1120,8744815161659289624774),(1122,1116992772810154000),(1127,1720391),(1129,1360149212691685393),(1130,62126769537041),(1131,954876934013198478),(1132,14295810162),(1134,9150621011627119288416),(1137,124807254859944),(1142,1058459725644046478),(1143,3547457),(1145,3449209),(1150,3383599),(1152,136355616759923),(1155,132506923376816),(1156,247613398103517349159771635746),(1157,1441187618846318617),(1160,35738087718941),(1161,6510280784),(1164,8855148803293056737310),(1166,62128917250127),(1168,3481959),(1175,1080966175620202557),(1176,116562259992721),(1180,136905372819570),(1181,1360143716006101034),(1182,11807033199947460124720),(1183,175929444278328),(1187,1080967826968477808),(1188,8892123343589384847416),(1189,13288808583),(1191,1441255792728088631),(1195,416),(1196,127007484796954),(1198,981898531575742554),(1199,4362567736),(1200,11437526296992653131814),(1201,13893034119),(1202,14027399318),(1208,8892389116448660373618),(1209,132506923630800),(1210,508942495779176462),(1211,216193674915266574),(1213,851230361647308827),(1214,3514721),(1215,1080984316354281584),(1216,3481935),(1219,8855419042361449373723),(1221,3416379),(1225,80273610948672),(1227,1360149214235279398),(1228,120410416455834),(1230,3481903),(1231,1625818158386462726),(1232,123709286916303),(1233,16710967353),(1234,7583834172),(1238,1292563332980850710),(1239,2914837795464362057750),(1242,136904365719666),(1243,708176662587380121594640662619),(1244,56628540211214),(1245,3547439),(1246,1035951071812124711),(1247,1117015865104793657),(1248,20267163662),(1249,614087779435304772844225495094),(1250,1035927979517337616),(1254,136905036890226),(1257,124256962101362),(1258,136905372737720),(1260,16712007794),(1261,8486430115495793917994),(1262,10552519508134623404063),(1263,3221569574),(1268,8486340029205837258813),(1269,479137679226598751647774847614042306240535),(1270,945855989319712920),(1271,13208413754460270542886),(1272,1504245711217672223),(1273,74962256307208068395270259),(1274,8633787858466026315806),(1275,14698102898),(1277,124257364779122),(1278,216193674915266577),(1280,11437274089914821189654),(1282,11142914397691440136234),(1283,911196410293036462894704099358),(1287,3449203),(1288,11806461178467112427545),(1294,129206643695786),(1297,1612345298024710199),(1298,3416435),(1300,58827899101234),(1301,1116976274834137143),(1303,66526359593016),(1304,2028377149487147582856308617043978),(1305,120410818969754),(1307,428),(1308,132505379938511),(1310,129207784136843),(1312,1022419930287661190),(1313,11807033228536776048688),(1316,132506923581610),(1317,1040455772025569414),(1322,16376537323),(1324,819742001720664094),(1333,1058470171944542394),(1335,53332421509149),(1336,131951059542076),(1338,6715299469140554866704),(1340,131955220398129),(1341,1540205),(1344,5301854230),(1357,114363102093451),(1362,113260301385750),(1367,7748564838554048479296),(1369,10670833718),(1370,8486213926214093299735),(1371,233649442471950),(1374,1080990366620844071),(1375,66526963794000),(1376,66524816007216),(1378,129207784546474),(1380,129207314784410),(1381,131953878057016),(1383,16711491698),(1384,819734300642762767),(1391,2066283061724846407694),(1392,292764764185214993),(1393,1080987619922919581),(1395,8634058098081557733406),(1397,113260302041103),(1398,16175161532),(1403,129207784661197),(1404,129207784562893),(1406,13577348635934797389872),(1410,1843281),(1411,12322933991431280402446),(1417,127008761307302),(1421,9150670538033914617971),(1422,61146921975065661993044060364001869858),(1423,13208413754460270772294),(1427,136905574195431),(1432,1017933924591100018),(1438,1121528814205984976),(1441,16712081615),(1447,11807033199946923253820),(1448,5030631862445970836599073125040158),(1449,175929444278332),(1452,827014676003959742973000204302),(1453,136901278662770),(1457,15772377202),(1458,66526963761232),(1461,58827831918618),(1462,16376094877),(1463,1622039),(1474,1228883),(1475,16175161525),(1477,14094033031),(1478,116562125267079),(1482,2028471242300489109506482273075206),(1485,1639370192847331371),(1486,4362412057),(1488,132506655146185),(1493,508963386432938001),(1496,58827899101210),(1497,4464548958986393821201),(1499,131951059542072),(1500,544997683829014593),(1501,1378133375638200343),(1504,13577312604388260847633),(1507,1228871),(1508,8043600154838469697559),(1512,436884901942657053),(1514,127008761258150),(1515,66528037314615),(1517,9150422813657874776121),(1518,132506923450569),(1522,1657386792527724609),(1533,1116992773749678110),(1535,9187564043226314096808),(1538,132505379938449),(1543,1117024661197946937),(1545,136904768413877),(1547,15772115117),(1549,129207314784443),(1554,15772000413),(1555,4362534929),(1562,1121523866068074649),(1563,35738154885145),(1569,132504574460085),(1570,517973337956999210),(1572,1058462474557808839),(1573,1058470171944542378),(1579,136905037021384),(1583,1008919576832638991),(1584,1080977170870697999),(1585,896339319089276680710371368990),(1586,30226244894692669781499910),(1592,108203325485551235583762470),(1595,1080977166776803392),(1596,157235464626198),(1600,13577348635934797389889),(1601,113808983597127),(1606,136904701190297),(1607,9150296712868308394014),(1609,136903225057464),(1613,15101231311),(1614,16711606453),(1615,16711647413),(1619,108207494967663784778072128),(1620,927827290380279867),(1622,157232243326993),(1625,13892763783),(1628,14315123796898967068706),(1632,14905419607257672720418),(1633,819754099772031030),(1635,62126769528861),(1642,1288079523287638030),(1643,14698111123),(1646,123707273224246),(1650,9150620967646654177296),(1654,12322934001327489499150),(1658,15975961310915394265102),(1660,113260301385743),(1661,1116992773347090449),(1662,1058449278739808310),(1663,11437499272096421175334),(1665,810742502202261534),(1666,98967590600768),(1667,981843547941068864),(1672,2039989),(1678,8634112156672665083962),(1681,8634112154473641828406),(1683,123709286916241),(1689,1121528814205984944),(1691,16712040629),(1697,1630362445917470779),(1702,136902688170168),(1703,1612345298024603689),(1704,11142306355111057031182),(1705,12281397278),(1708,8855364996965891448886),(1709,927841589400092687),(1710,432),(1711,1441218405574606903),(1714,129207314800794),(1721,108203325485551235583762487),(1725,1116991675178483832),(1730,124806650757288),(1732,79721035989016),(1742,810742502202212376),(1743,1053941280395296874),(1744,98967590625448),(1745,927840490828922958),(1746,1035941176207327271),(1747,16174915772),(1748,132505379864764),(1752,8265123242997524987979),(1754,1053944579600334891),(1755,1720343),(1757,1008905284121591904),(1760,1288061931101593614),(1762,8486186851288941322263),(1764,1035926881885814886),(1767,1117019163639873575),(1771,126455112851606),(1779,4169401058206027358264),(1780,355810761391726614),(1783,16107307057),(1785,9187564043223227007144),(1789,91284894117785883143143462),(1799,129206509478058),(1802,13577312602188029632529),(1805,1085496718316142761),(1807,32342344752912628957028366),(1810,112443752355270242096021554),(1811,1085462078800461854),(1813,13872496542763753201720),(1814,9150638968851158327395),(1816,891425031574052344718489354278),(1817,767614100285683726121861111835),(1823,503637843795665278203456558679590902759458),(1825,549957784193497929607120731413282958934050),(1826,136905305702613),(1838,1085494517279621265),(1840,936862535235256395),(1842,1010270902122921203043815292947),(1845,1288079526509109279),(1850,9150404801458388541468),(1851,1085494517682217105),(1863,1121528812259319953),(1864,16711590041),(1865,1058470171474780360),(1867,9150404794861318774800),(1870,113259361861647),(1871,1085496718316085393),(1872,11142761248912809738278),(1878,136905372786872),(1880,1747458235386396716),(1884,131952066560054),(1891,1080962878159519856),(1898,13208386729564038815799),(1901,1080992565912535083),(1907,9150512885652569923662),(1917,1058470170803527819),(1938,1288079523287638033),(1940,581655),(1943,981871590654828571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2762023c2f117fd 0x16e29c804709f6 0xcc00482ad0082 0x70c0e540418016) (w 0x218442f83d903fe 0x255c39487191002 0x1dc4507827104fa 0xea40ba81e680f3)) (q (w 0x1e4c3e88321046a 0x257c0b481c30382 0x89c67f8c270f02 0x199c4dd875b0d6a) (w 0x9c413e8d5d0d3e 0xcc03c8771141e 0x1ee004800b0082 0x22e13881c30359))) (q (q (w 0x70440981e30131 0x46408e8e330646 0x22b40ff8b6b1452 0x1a7c4dd85e10116) (w 0x9f44ab87291aba 0x2363b88a0f04e2 0x27a2045c2cf0115 0x22b43da8a2902e6)) (q (w 0xb4c04681e70116 0x1ec16782d105aa 0x163c004827100f2 0x2c0198041044e) (w 0x2415684f70afe 0x24156805b0016 0x13a2004c00b0066 0x1cf404b400b81e6)))) (q (q (q (w 0xce1ac86ed0eb6 0x6043f5817f1231 0x1dac4888c8f0f7e 0x1f8c3f7824d0dda) (w 0x1c3f987f70fc2 0x323c61387968083 0x16e00387e30302 0x1e7c12581850ef9)) (q (w 0x1efc1928a11069a 0x1f8c3f087f700b6 0x16e003875b0d6a 0x243ef82ab0fed) (w 0x16e003805b0fd6 0x5d40b98cfb0f05 0x138a03cc0091052 0x131c08b8a6f0186))) (q (q (w 0x19641928bd10f02 0x1d6c35a8a3712fa 0x2d3c0bc87a480f7 0x1e43e183251422) (w 0x2441e88271052 0xd0c02d875b0d6a 0xf945cd405b80b6 0x16c42f2815b084a)) (q (w 0xbf4389873909de 0x26ec50786750c56 0xc8419182e30e7a 0x1bb43ad8d5d0ee2) (w 0x16a03cc24d134a 0xc84362405b816e 0x35744d286ed1376 0x331c3e1408b849a))))) (q (q (q (q (w 0x23b4130408d99ba 0x29ac13c805a8127 0x88c02d40ab89f2 0x16c05582a48173) (w 0x1ac46b40bb816e 0x234c72281650f0e 0x35741d589bb00ca 0xf6451b86a10c62)) (q (w 0x2ec3f188610fba 0xd1402d896312fe 0x1d5c71240658006 0x1f403b865b0df6) (w 0x83451282950187 0x1ffc04e8957134a 0x1ff44248d1d1596 0x25fc05d85e10012))) (q (q (w 0xc1a2805b12c6 0xefc6a6836a8197 0x37e49888d7081a 0x1e440ff809d0089) (w 0x96c06f87950026 0x1ac03880770242 0x26ec1908323059e 0x35744d286ed086e)) (q (w 0x258c4bf824d0012 0x2ec72283450006 0x4e03280cb00b6 0xc7c3f08a7b18c5) (w 0x255c4d280130e52 0xd144b1897f0176 0x572009c0650006 0x15d413a833100fa)))) (q (q (q (w 0x73c238865f076e 0x1a846228bb116d6 0x216c1ec84e510b2 0x217c3f188610fba) (w 0x20fc400885d10c6 0x16d2022c0130176 0x30c2c48457014a 0x26941068a25052a)) (q (w 0x3474565884512ae 0x1ff4424884f0fc2 0x2ec02d85e10012 0x10941c6837280cb) (w 0x192c0d4852b0a22 0x187c36787710e32 0xbd403b807d0cb6 0x1eda065c75b0e7a))) (q (q (w 0x2dac3a380d1073e 0x34602d82750232 0xa5419180cb04b5 0x9344d286ed086e) (w 0x35744dd83f50012 0x76c098830a8197 0x22d4006898701d6 0x32c45388af1db6)) (q (w 0x1ca44dd812101a2 0x17844ab8d5d1316 0x19405d834500b6 0x192a065c013008a) (w 0x28941db862b1cca 0x1a8414a8323037a 0x5a42e689df12ae 0x1fa43f8824d03fe)))))) (q (q (q (q (q (w 0x1fb43f987ef13ea 0x11403280cb0fb6 0x4c05d805b0bc2 0xc8419180fa8027) (w 0x26940ff818d13be 0x1b5c0c886b3049a 0x25fc38589930ffe 0x258c00480031662)) (q (w 0x13940c6404589ee 0x2441f880110c2 0x16c111884e80cb 0x3b6c4c388b68197) (w 0x13dc4da82650446 0x16c02280650196 0x11600980bb068a 0x1143f182230fe5))) (q (q (w 0x2c05b805b0026 0x16c00880b700b6 0x2d0c02d400b87ea 0x2c0af8d528027) (w 0x20ba022c009104e 0x1f0c0ea83ab02de 0x93448889df0d42 0x20e46918db5106e)) (q (w 0x16e00580091052 0x2ac02d83430015 0x245594045808a 0x2e475c405b8016) (w 0x11402d800b0012 0x20e46da808a808b 0x20a441387f91066 0x2ec02285050012)))) (q (q (q (w 0x2e009800b0686 0x20a4413808d1071 0x19c41840138012 0x2022c8290fbe) (w 0x16e41487df00ba 0x11600580090089 0x16e005800900b5 0x402032c4770c6d)) (q (w 0x1f8c552808d9e52 0x216c63b800b10ae 0xb2a05cc00b0157 0x1fac3f3841b049a) (w 0x2c05c80530fe6 0x14c0554045808a 0x16e022805b0016 0x106c5dc805f0fed))) (q (q (w 0x1f8c3f387f30fd6 0x116005804500b6 0x93437689a30849 0x2c6ac8bb9107a) (w 0x16e00488391052 0x9345dc88230165 0xd0c02d40ab8836 0x1140048803008a)) (q (w 0x16e0c2879c808b 0x2c3c58ca911a9 0x2e6004805c8167 0x3412009c0130089) (w 0x324c16782e9176e 0x2bdc57184e906d6 0x4c0058c9d184a 0x215a05dc0450306))))) (q (q (q (q (w 0x2bac42e87e307e6 0x1dcc4ce8a05032a 0xeec3f040cb8016 0x2ec13340d18016) (w 0x2bac06580d1086e 0x13e402281831bde 0x2c0208773133a 0x33e46e087c68177)) (q (w 0x32e005883f0fc6 0x32a4192839b0f7d 0x37e12689a505ea 0x147c065812101a2) (w 0x1dd44ce86310176 0x2ee0058773146e 0x1f8c42b80910195 0x246005804510c6))) (q (q (w 0x1140c181f314e1 0x38c06f851e81c7 0x18c4048812101a2 0x28dc3ba899d1302) (w 0x2ec00580410ee6 0x20fc4ee87e28083 0x37bc3a940918016 0x269205dc0d10016)) (q (w 0x3cbc28f859d1952 0x34402280bb0306 0x2c51b86310122 0x142458340bb8082) (w 0x1df450380df8992 0xc943df818315d6 0x1f9c3f9824d134a 0x24406880bb0fde)))) (q (q (q (w 0x1dd44ce89810c62 0x2c0228773146e 0x1140be80418082 0x2ee0bb892e8123) (w 0x1e1c74e80df0e85 0x1bb419285a281bf 0x1d0a071c177134a 0x37c42f40e98a12)) (q (w 0x37e005886310ae 0x385403a8d51160d 0x2c421884b0f0a 0x8f407489e881db) (w 0x1dec0598075160e 0x114076832502ee 0x29c46f787750082 0x1dcc4ce898101be))) (q (q (w 0x37c53880bb0122 0x1dcc4ce89810122 0x822020c041008a 0x141404581ff00f2) (w 0x1f843f187ed0fb6 0x1e600380090fee 0x37bc3c38e9d0289 0x10403c804502fa)) (q (w 0x1dd451b86df10ae 0x2460058773133a 0x1bb40bd80e317b5 0x2440208079008a) (w 0x1e600980070ade 0x33e4065818307e5 0x200442e87e310ae 0x2c51b8631008a))))))) (q (q (q (q (q (q (w 0x2bac0c1805a8123 0x2c5ce81d7047a 0x1bb41268773133a 0x16c71f89cc80b7) (w 0x7fc17e8b1d0ae2 0xc7c19083250646 0x269437682f50116 0x24412680d10242)) (q (w 0x10428280450012 0x1dcc4ce87750bc2 0xd0c03c8771141e 0x60c67a40418026) (w 0x35743f98c610a3e 0x4c02083430016 0x20644a44013808a 0x5a412081830fd6))) (q (q (w 0x4c0bf8c8f0fee 0x2422020c0070fc6 0xb8c191849b092a 0xf7c2e6860d05be) (w 0x1fb43ed87f7184e 0x1f9c3f5841d0496 0x1f84005877d15d6 0x309a022c0070fc6)) (q (w 0x1f8c0228181191e 0x10600380410efa 0x2afc15484130cc1 0x6143f584d5099a) (w 0x92c121877d0c56 0x17344be82df05c6 0x1f6c3fb8a3712be 0x1f843f183250fda)))) (q (q (q (w 0x323c00580070fce 0x1043df832512be 0x1e00387e10fc6 0x4418806700b9) (w 0x6005800900a6 0xbac02c8dd70235 0x20a40098a81019e 0x2c004800110ae)) (q (w 0x2c67c83888083 0x43c3088542808b 0x2441387c3064a 0xbac4ea40538302) (w 0x1040c0804500a6 0x4a020c013000e 0xf642d740458602 0x105c5ca847d08c2))) (q (q (w 0x244c15484f909a2 0x289406089f70df2 0x47408784e50d12 0x255c1ef80d50212) (w 0x4c552859d01b2 0x215c42e8801107e 0x1ea40058cf910b6 0x4a029c0010082)) (q (w 0x39ac5e4405b83d6 0x2c0048827105a 0x114582810080cf 0x28dc318804100ce) (w 0x4fc067849106da 0x16c00380530016 0x2c09f80cf091a 0xa3c2e5404180a6))))) (q (q (q (q (w 0x158404c83af1452 0x318c0ff80eb1a9e 0x118410887f113ea 0x1784009858f03ce) (w 0x1f8c3f687db0fc2 0x255c39487ef0fce 0x13e400587731242 0x79a022c041000e)) (q (w 0x1140038013045e 0x71c42b40418082 0x4c03987870016 0x4003804110b6) (w 0x40168828808b 0x1c0098009008a 0xb3c39f40018082 0xc946e08ead0cba))) (q (q (w 0x209c66e8d5b0f86 0x4c00580091052 0x49c2c38df2805b 0xb429c8c13099e) (w 0x1c02080130002 0x79c050822c8003 0x400380410026 0x1e16f83548003)) (q (w 0x5bc3e1878117a2 0x52c1f083ab105e 0x20dc6da8d430ac2 0x1ad439684611a46) (w 0x20d441e875b0ee6 0x209c3fc8831105a 0x13e400980091052 0xb600083430016)))) (q (q (q (w 0x1f0a020c0e50161 0x24040ba80410e62 0x20a4413875b0d6a 0xb400080130012) (w 0x192016c0010686 0x11ec5b28abf09aa 0x107435a870307be 0x1e0c3ad80750496)) (q (w 0x20cc418882d107a 0x2c0048829104e 0x4251802d0686 0xc7c5768b58805b) (w 0x1e0c5a78075083a 0x1ad44c087c302ea 0x20bc3ad877300f6 0x1fe44198831105a))) (q (q (w 0x2c0048829104e 0xd0c01680130002 0xf4239402d8002 0x24414882719ba) (w 0x4016817b0686 0x1060b98000805b 0x15841f083550b99 0x20dc6da8d430132)) (q (w 0x2e7448584611a46 0x1ad439680410f4a 0x163c27c875b0ee6 0x1fe441388290bc2) (w 0x24009802d1066 0x30d41838df28083 0x2c9c1538539191a 0x14e434e80131d5a)))))) (q (q (q (q (q (w 0xd0c009802d0082 0xbcc2d740418002 0x17142308d23106e 0x4c03d882f0bee) (w 0x1cb441987f909f2 0xb3c3b88a0f0ee6 0x1043e1832512be 0x24414802d104e)) (q (w 0x17341258783043a 0x20a441387c3064a 0xd0c02080010012 0x10b475640458002) (w 0x20a441387c3064a 0x1141a180130012 0xb6000802d0082 0x8f45d9821716c9))) (q (q (w 0x95420e863f0642 0x1e0c5a780750496 0x191c35a883d1066 0x5d46ae89bb0eb6) (w 0x2c41688271052 0x2e00080091062 0x20ba020c02d0171 0x1fe4413882900f6)) (q (w 0x1f0c02080091066 0x2e00488310016 0xc94000817b050d 0x20a40058cdd0f86) (w 0x2005c009104e 0x24e4005c00b0686 0xaa009c013005a 0x20dc3b9872d0b9e)))) (q (q (q (w 0x209c016800b0026 0x600083430012 0x2bf4433400985f6 0xccc000400b90c6) (w 0xae10380008027 0x2016c20b0001 0x5040004041903e 0x14e0968000808b)) (q (w 0x202dc31d0001 0x241024065866e 0x1d619f800080cf 0x203cc3410001) (w 0xc6c000407b8632 0x24618780008117 0x204cc3110001 0xc5c00040a1866a))) (q (q (w 0x2e660d80008167 0x2eea05dcc170001 0x246fd40c18012 0x3464fd80008197) (w 0x206aca410001 0xc4c00040d99df6 0x38e471800081bf 0x2072c0090c49)) (q (w 0x2db400040e9850a 0x3b6397800081d7 0x2078c0090431 0x251c00040f3826a) (w 0xa6014800081f7 0x68a000c2890001 0x2402641018012 0x40e00486f0809b))))) (q (q (q (q (w 0x3a082c0090335 0x24061400f8012 0x19404d80f28013 0x29c69185b48137) (w 0x22ca052c0db014a 0x2b043f140c39c5a 0x25441640f38fbe 0x3cc3fb409581ae)) (q (w 0x59400c8746820f 0x1b5a087ca370c62 0x6ba089ccd7008a 0x2252022ccd7008a) (w 0x2ad44284117936e 0x4663b8862d056e 0xd6408dcd6513b5 0x181208ec1f5063e))) (q (q (w 0x47608e8a330bbe 0x1f1c26985bb1b11 0x20a4400885d10b2 0x19401f835910ce) (w 0x49651b8631063e 0x373c16b80331069 0x265c09086ed05ea 0x26743ad873d049a)) (q (w 0x159c30341278ee6 0x27bc035836d081e 0x20a44ed81c30886 0x7d4093885f10ce) (w 0x4943b989210aa6 0xf0c040411d823a 0xfc08e812990c6 0x83c00189da823b)))) (q (q (q (w 0x7d418f80a106b2 0x181c11489f2825b 0x4ba096c12d025f 0x47608e812d024a) (w 0x2af44e288d3007d 0x37bc3b989df133a 0xa0208ec1f5023a 0x9344cb823b1276)) (q (w 0x4b62c481e2824b 0x218a097c08113b5 0x1340b241318786 0x14446418594809b) (w 0x110c29381c300d6 0x49c42f88671052 0x1dcc490875b0e7a 0x15ac093c5710262))) (q (q (w 0x4c601f8553025e 0x2a026c04d0f41 0x134119856b0ae2 0xfc2a9885f1052) (w 0x1d6c39e8a370c62 0x8dc12b400b832a 0x1bb4126820d052a 0x2740e983c304fa)) (q (w 0x413182650ece 0xd64040831f00b6 0x267409881950016 0x255c3b9803f144a) (w 0x2182005c11d09f2 0x217c43388291ae6 0x6a40ef815a8263 0x27cc30382110ae2)))))))) (q (q (q (q (q (q (q (w 0x1f403b809d0c42 0xa5417a820d0002 0x1bb41268121063e 0x1d6c39e813106b2) (w 0x4a43b98921133a 0x2e08e800b007e 0x24a08ec26500b5 0x1340358cf91aca)) (q (w 0x28dc318800b0aa6 0x20a442f88010fc6 0x21045b781988127 0x329c317852b06da) (w 0x70c3c3809310c2 0x20a4400885d1756 0x1dcc49087e310be 0x13e40fe81248127))) (q (q (w 0x404e864c8253 0x4a40fa82370263 0xc7c35a800b004e 0x1f44d286ed052a) (w 0x26740908d5d08fe 0x1cf412682f50ee6 0x982094c0930eb6 0x20b4099caf91aca)) (q (w 0x2c27c83670252 0x32a094c093049a 0x9c065c2150cf6 0x1fbc3ef81c31276) (w 0x48435a85530252 0x1bb414a8773133a 0x24c12682f5134a 0x4b2094c75b0e7a)))) (q (q (q (w 0x56c44685b10aea 0x17dc29289990b8a 0xa5416785fb0046 0x1dc03e89a50dda) (w 0x26740908d5d08fe 0x1cf412682f50ee6 0x22b400b82af0eb6 0x7d449d8997024a)) (q (w 0x9343b9899d0dda 0x8e3ad86b5004e 0x1c940d481c30349 0x404e86210c9a) (w 0x2c2f080270046 0xc7c35a8957144a 0x4a44d286ed052a 0x357423f807700fa))) (q (q (w 0xbd43b9899d0242 0x24c3ad873d049a 0x7d405482528047 0x16240008747105e) (w 0x20dc004809d014a 0x178423f80231a46 0x255c5128d5d0016 0xc7c3b9899d0242)) (q (w 0xbd44d286ed052a 0x1d6c39e8093049a 0x7409840098252 0x24ec4dc802703ea) (w 0x1fbc3ef87f10386 0xa5417a81290012 0x1bb41268121063e 0x1cf44ce8093134a))))) (q (q (q (q (w 0x263ad87730d6a 0x18c4026813318c1 0x206c00584f9146e 0x2445788390fe6) (w 0xcac30a40238aa6 0x257c12380a501ba 0x1c3c00781690e3a 0x26744908841003e)) (q (w 0x255c3b98499144a 0x218c011800d116a 0x1fcc41c88af157a 0x1784004881b114e) (w 0xb4415b40098016 0x264303400b84d2 0x2427c8a490af6 0x9a42e4842e801f))) (q (q (w 0x66405280dd0c2a 0x70c29784991082 0x200442e8861194e 0x1f8c42f88671052) (w 0x1dc450787731242 0x172429985ea8047 0x19f40f1849b0e42 0x157c064804f145e)) (q (w 0x15c405280d70aba 0x8c430387a102ca 0x22b418f8243046a 0xb5c4108d5f1582) (w 0x373c0e181c10376 0x1ad451b86310326 0x1dcc396875b0eba 0x196a049c771141e)))) (q (q (q (w 0x2294660896104e6 0x2012092c8171172 0x13fc1d58841081e 0x12643b286a106da) (w 0x1ac041812509da 0x1dcc4ce84431276 0x4963b8862d0016 0x91c3b284ff0c29)) (q (w 0x26e402680a501ba 0x283c51b86310f42 0x6543b8862d0016 0x22ac061870e8253) (w 0x5a42e68ac1042a 0x4940ca81290466 0x283c3b989210b1e 0x196c11f40c38ee2))) (q (q (w 0x9cc66080dd0c2a 0x258456081d30576 0x22cc4568dc905ae 0x2c06188131146) (w 0x26742c782270126 0x24e3b8862d0ee6 0xc7c2e680070695 0x1a842b883e10c0e)) (q (w 0x1e3ad86b5188a 0x49611b823101e9 0x172434881010b61 0x8430a80050db6) (w 0x1ad411987a1014a 0x1fe43b88a0f0eb6 0x14bc28988370402 0x357441981250a1e)))))) (q (q (q (q (q (w 0x20d43b989211a46 0x1ac21d840c8203 0x4041b3847f105a 0x1c092851306da) (w 0x20f441b86d50f06 0x1fe441988351a46 0x1dcc4908d5d0126 0xc7c0fa811c8127)) (q (w 0x27d40e18007056e 0x1fdc3f88a5900ae 0x24c3ed87ef0fbe 0x3c3b8862d0046) (w 0x90448340078012 0x1a462b811b06ce 0x15ec24381e703ea 0x2d0c0ec8a4900c2))) (q (q (w 0x38c433e8720801f 0x21040e981990402 0x70c1138a231a0a 0x200442e886107b2) (w 0x163c3f1885f1052 0x2202030c7731242 0x4063ca8d9f1d1e 0x15c440286350efd)) (q (w 0x126462284ff1082 0x1c412081011daa 0x70c221893b0106 0x7c27f870e8237) (w 0x4040b484ed1daa 0x4a404180710466 0x163c0e1811b032a 0x1dcc490899d0bc2)))) (q (q (q (w 0x162080c771141e 0x21fc45887b505de 0x372436a87931d1e 0x89c08088131146) (w 0x186c75840599aba 0x311435081c507c2 0x4063b9899d047e 0x12647188371133d)) (q (w 0x91c12181010462 0x20c1b380a30b26 0x20dc034859d1502 0x1643fc88351a46) (w 0x1dcc49085e10b1e 0x1f7c1138e2680b3 0x1784007806100b2 0x1e00484f9000e))) (q (q (w 0x28dc31889c10099 0x16a004c773133a 0x36846828767129e 0x32e433e82ba801f) (w 0x21f4402800b1582 0x1dc43168cf90866 0xdca026c0770106 0x70c511850f0722)) (q (w 0x7740fc801a80c3 0x180a00dc9b90886 0x2be407085dd024e 0x154c6f78233025e) (w 0x16a034c06b0026 0x1a44ef81f5053e 0x70c003801309f2 0x1932034c5530012))))) (q (q (q (q (w 0x22ca070c1211156 0x1a4457885f17ae 0x265a034c0071a22 0x269449f82d30196) (w 0x1f8c0e180cb849a 0x1f6c3f687ef0fe6 0x1ad4003828d00d2 0x154c3b9899d0eb6)) (q (w 0x17f4292859680d3 0x20f469b85db0ae2 0xb3c41987f9012e 0x20a412689a5127e) (w 0x154c03488351072 0x1d6c39e86b5000e 0x4061c8818e80d3 0x66476a84990402))) (q (q (w 0x265c1a383f505ea 0x24fc09082d300a2 0x8c1ac80810786 0x1cf435a8013193e) (w 0x1dcc490899d0eb6 0x327c459411b8386 0x269449f82d7063e 0x1ad408d88af10be)) (q (w 0x29c2da411b8eb6 0x7430a8273057a 0x1f8c12689971372 0x27d40e18ed50a56) (w 0x1fb43f787f30fe2 0x24844ce828d0236 0x1dc4507862d0ee6 0x104473086a0814f)))) (q (q (q (w 0x2c7c3b5823706da 0x1ac3b9892118e2 0x46c64f883c8237 0x834126831f1ab6) (w 0x348c41b8829134a 0x20cc41a87df1072 0x1c03480a70ff2 0x29e0e189de80d3)) (q (w 0x1a08ecab70ee5 0x1e22090c069170e 0x6ec518412781b6 0x8f43d081f90402) (w 0x4a63b9899d023a 0x1ed4086817f0fa1 0x1e840b280d70cfa 0x4364098a370c62))) (q (q (w 0x43411a81270cb5 0xbdc6608cb90f26 0x2b0442f410d90be 0x1fbc0868d111166) (w 0x1c14688131146 0x2182086c7710c5a 0x13b40338215069a 0x189c33f86d100c2)) (q (w 0x49c03e80830c3a 0x79c02481950386 0x30c0114049836a 0x99415b804917f6) (w 0x29c4dc81f500b6 0x1dcc490875b0d6a 0x4c0e187710c5a 0x9cc01086148093))))))) (q (q (q (q (q (q (w 0x12644b082bb1082 0x1fb43f88e2717f6 0x8c12380c30fb6 0x4340e180491a22) (w 0x1a4003828d036a 0x8e09087710c5a 0x8040fc80a50c95 0x267408e823d0f42)) (q (w 0x1263b88a0f0ee6 0xdb42b081250931 0x10ec205840d0756 0x1ac6ad8ad11052) (w 0x1cb46ae828d0092 0x1f7c41a88330ee6 0x144a024c8371a46 0x164c310864b0042))) (q (q (w 0x18c43d08165014a 0x283c3b98921146e 0x210428940618ee2 0x330403082350466) (w 0x20dc02488290486 0x20cc41a87df1a46 0x1dcc49080230ff2 0x1c14680690242)) (q (w 0x15ec0598606800f 0x1932011c4f91492 0x12601382d10566 0x217c49f8b53049a) (w 0x18640988a3115e 0x335c6258cb30339 0x13e451e8af904c2 0x218c09d886680d3)))) (q (q (q (w 0x93401380e0814f 0xf0c1ac800b17ae 0x1840e18069014e 0x26743ad86b5021e) (w 0x1dc431687731242 0x8c3a380db019e 0x19a053c0070212 0x33e47508b53042a)) (q (w 0x3184402865b0d02 0x59403b80a71b4a 0x18c435a899d01b6 0x28dc3ad87730e8e) (w 0x1c084859d0046 0x3e471340678aa6 0x2c06587f303b2 0x1dc435a899d0c5a))) (q (q (w 0x1f6c2a9875b0ee6 0x1fbc0e187e30fda 0x20f2033c4f900ce 0x1bb44d2809700d2) (w 0x20b439e80cf1052 0x4242ce875b0e8e 0x1f7c41987f90aa6 0x1c0118839106a)) (q (w 0x14a40c7402380ce 0x143a033ced50932 0x206c0068a230202 0x360e187731242) (w 0x201476a81010931 0x14c3e840699102 0x257436b84b1098e 0x103454d81130756))))) (q (q (q (q (w 0x18421d82c10816 0x42443f87930192 0x186420849880a7 0x21840618d1100b1) (w 0x10ec3bf40598386 0xdb41c8840d031e 0x248402c8ed50932 0x1a202cc1c30ee6)) (q (w 0x169440040698386 0x70c03340a7832a 0x218400580ca80cf 0x340538067114a) (w 0x14c0e1806900b2 0x29406b806b00ee 0x7bc2ce810f02ca 0x1d6c35a81090e8e))) (q (q (w 0x357434f86671376 0x283c38c8a370dea 0x77c066400d8ee2 0x741198ac102d2) (w 0x1dc438c8ed5141e 0x70c005806103f2 0x188200ecd5d0d3e 0x258415d82730042)) (q (w 0x934660801b05ae 0x26ec005801d047a 0x1841008d5d0d3e 0x1dc438c8ed50722) (w 0x27d43f181c30932 0x1fbc3ed87ed0fe2 0x360118007001a 0x30414a811b1c49)))) (q (q (q (w 0x1ad449f89a5049a 0x6e3b88a0f0eb6 0xf5c58d837b0089 0x4ac206840b0026) (w 0x4421d80931536 0x348c414801b1072 0x7bc3c18837106a 0x1a4c035859d105a)) (q (w 0x1d1c052865b0eae 0x4240b28771141e 0x8c6ae8667000e 0x1e00687df0ff2) (w 0x29e449f80491349 0x1bc43e88571106 0x1f43a380cf01b6 0x29c3ad86b50106))) (q (q (w 0x6a2006cd5d1376 0x1f22008c725034a 0x42c43c80010136 0x4432d83c9013a) (w 0x9c168831f193e 0xd6c49f8bd7134a 0x20c43e88571106 0x199c3ad873d0d6a)) (q (w 0x4246ae89bb014e 0x1904008400182c2 0x3405b80008037 0x310a000c0070a0a) (w 0x3c206801306f2 0x1e1c4338e770876 0x1d6c35a807100d6 0x42427d8047044e)))))) (q (q (q (q (q (w 0x18546608238803b 0x2c16b82d31156 0x6e458940238576 0x26ec03e865b0046) (w 0x13ec0238d5d0d3e 0x3a5a011c01d02c2 0x214473a8a2b02fe 0x7401180a90216)) (q (w 0x13ec023807102c2 0x65c0c98e32803b 0x26ec4ac801d032a 0x2b0200ecd5d0d3e) (w 0x215c443804d046a 0x1d3435340238106 0x256400e81611486 0x1a7c00080470046))) (q (q (w 0x1c3ad8d5d0d6a 0x15640c4400189f6 0x33b448e805504d2 0x614124885b0c2a) (w 0x1c0c42e87a910c6 0x283c51b86df0eb6 0x199c0b280d70ee2 0x80400286e51bde)) (q (w 0x35744dd89c101b6 0x330200ec7a101ba 0x74126800b114e 0x8f41008a790c42) (w 0x37406d869f047e 0x35744dd89c10f42 0x3414050805a803b 0x1162468c8d017a)))) (q (q (q (w 0x219c2e48b850b65 0x4a40fa828d008a 0x26ec4e080cf0476 0x357433381650212) (w 0x1ea43b88a0f04fa 0x2162024c7a101ae 0x247402a83ab097a 0x37bc0c2885b19da)) (q (w 0x215c3d488630092 0x28dc36f875b0e06 0x4244dd89c101ae 0x9f46ae866702ca) (w 0x283c3d0801d056a 0x1fc1b140498ee2 0x29e407e849106da 0x12417b80f5127e))) (q (q (w 0x7415a82b304fa 0x28dc36f875b0d6a 0x27040678771141e 0x199c0b281091376) (w 0x763d080b71aba 0x22d4452820d10c1 0x35744dd89c1003a 0x1fc68389f0803b)) (q (w 0x252c525404986da 0x13ec42b87a90092 0x42406b8a370dbe 0x1e846ae866702ca) (w 0x5e00b823c8093 0x78c146800f1af5 0x15c42ae855f009e 0xd2c29e831f0c0e))))) (q (q (q (q (w 0x6e415982310a3a 0x91c1218109044e 0x1b942ff80ac801f 0xd7c1b0887d0e66) (w 0x19f400281e30a06 0x8fc00582010c2a 0x5c1218247001e 0x74023858f0092)) (q (w 0x1a7c3ad86b509f6 0x255c3948771141e 0x26ec4e080dd01b6 0x1e846ae866702ca) (w 0x226c2838948800b 0xbdc1208795030a 0x1edc521874d1172 0x1d6c35a88a510c2))) (q (q (w 0x3c0378004801f 0x26ec06780d71382 0x13ec0238d5d0f42 0x60038001003a) (w 0x7e40c2886b0fd5 0x2143cf823b0efa 0x1f6c0b8824d17ae 0x14143f1873d0d6a)) (q (w 0x35744dd875b000e 0x1fcc3f88a370dbe 0x2dc3f340058002 0x160008007000a) (w 0x147429e8b1b1a05 0x2b9a007c4fb0372 0x185401084010162 0x3c11f82b704e6)))) (q (q (q (w 0x1fb421887bf0656 0x1b7c6ae869f1376 0x91c11387f1146e 0x33c18f8da70fc6) (w 0x90472e805717f6 0x1df427d8047020e 0x1ad41138e271042 0x1c00087e30eb6)) (q (w 0x3c15d401d800a 0x2fec6ae869f003a 0x90472e8057063e 0x1df427d8047020e) (w 0x1ad41138e271042 0x1c00087e30eb6 0x310c681400f800a 0x397400787e71cee))) (q (q (w 0x208418f82410efa 0x389c02b81070fc6 0x1c0028227008e 0x43ad86b509f6) (w 0x9cc025855e800b 0xadc2b880191982 0x8cc30382bb0016 0x41c3f1831f046a)) (q (w 0x1c0238bfb00ae 0x1a7c3f687db09f6 0x1fc44ab87291aba 0x317a005c0050002) (w 0x9343cf818510da 0x1d6c35a87e302e2 0x14007caeb0fe6 0x1c05b80010016))))))))) (q (q (q (q (q (q (q (w 0x1fc33989f08003 0x1e84067849106da 0xdac009872a800b 0x18d42c385851986) (w 0x424002882d1cee 0x1e0c12081651cba 0xbdc07a86310dbe 0x1c4148a371aba)) (q (w 0x20dc41987f90fbe 0x83441440058002 0x2e41c88330ff2 0x1600087df000a) (w 0x400280b71ab5 0x4547134001800e 0x1600087e3044e 0x85406582af1c7d))) (q (q (w 0xb4435a89bb141e 0x26943b8811d05a6 0x2b040b4875b1aba 0x1f6c2a98505049a) (w 0x1c00087e30fda 0x3a00cc0050fe6 0x1c05b8019000a 0x197435a8380800b)) (q (w 0x2c2007c1671502 0x15344af40199202 0x1f240328aec803b 0x21e435a865d19aa) (w 0x22ac71f40218702 0xb441588a0f1046 0x1dc4121824705ae 0x842a98367003a)))) (q (q (q (w 0x3c06780190a0a 0x16744bd8aec803b 0x6400e885910ae 0x14003800f019e) (w 0x3a7c6d1400f8002 0x20c5758aed0026 0x89c0028007001e 0x26450e400f8002)) (q (w 0x176438b8c9306d6 0x2cf4039860104be 0x15ec00780471a66 0x3e0038001044e) (w 0x224400ccac90161 0x3f41ef84d50e46 0x92c08488a7117a 0x5c2ce89c1049a))) (q (q (w 0xd6c38189bb019e 0x43ad8d5d0f42 0x760078005000e 0x91472182690c45) (w 0x114c20c40218492 0x3c415a85990b6a 0x13bc010811d047a 0x19f431387110d02)) (q (w 0x6442c80870c82 0x36c06e8a0f0212 0x1cf44dd8667019e 0x35743d087710b3a) (w 0x20042a985050eb6 0x218c42b800510ba 0x400e8867001e 0x660028023000e))))) (q (q (q (q (w 0x3ec763802b00b5 0x3a44646848d017a 0x59412681090f72 0x199c06780d7002e) (w 0x46ae87a11376 0x64003800f000a 0x1140158d04803b 0x4243d48e91191a)) (q (w 0x1e842ce88b1019e 0x1c000801d10ae 0x21e200ec019000a 0x441e4813d0172) (w 0x58416782d305a2 0x1bb44d2873d0cce 0x14143ad8d5d001a 0x20c402887d0bc2))) (q (q (w 0x6400e8cf918c2 0x140038001001e 0x1405b8006800b 0x3e0718606800b) (w 0x386c57680131985 0x356c00580bb0dd2 0x441487df105a 0x1c05b8005000e)) (q (w 0x106c0468a808003 0x189c37586da800b 0xd2a003c0a3023e 0x229a005c2df0656) (w 0x4627f850102b6 0x2009c3cf01b1 0x26fa000c07900ea 0x14141ad86ed0156)))) (q (q (q (w 0x28043d640198102 0x214607401d9b4a 0x1441ad8169118a 0x23bc51b86df1bde) (w 0x1d6c39e8d5d1376 0x8e00082a48043 0x427a837d1495 0x116040875e8057)) (q (w 0x13d415080e901ed 0x8c01e8045008f 0xbc02240498002 0x4011803d0092) (w 0x15b460286b6808b 0x16dc04c81ed17ba 0x29543038d850baa 0x542438b8701da))) (q (q (w 0x11a00ac0010af6 0x1140008015005e 0x2d8c01c40458046 0x70c4d740478002) (w 0x20a442b885f01ae 0x1940c340498fc6 0x117c2b88d270c0e 0x13a420884b917ca)) (q (w 0x449f86bb0eea 0x11402380310092 0x121a023c023007a 0xa42bd81c9001e) (w 0x8c0008b63008e 0x20c00e400f808a 0x1ad441d86951ab6 0x379a00ec93f049a)))))) (q (q (q (q (q (w 0x3a022c7eb1032 0xb54416400f80ea 0x4146ae40478f5a 0x21fc025c0d70093) (w 0x20ba026c7ad105a 0x337402e87c30456 0x20a445887e2809f 0xa2029c7a910ae)) (q (w 0x2a0202ac0010032 0xf402a895f0a96 0x221a02ac0010046 0x11c1528ee7145e) (w 0x14c000805510f6 0x2e842db848880ab 0x1660758da906fa 0x7600e8dc512e9))) (q (q (w 0x110c08c82910c29 0x1edc6ce81d312be 0x35c06e87b30f6a 0xa41138a8101b6) (w 0x15427b80d1003a 0xf40418001001e 0x1e82007c0530046 0x20c402e882f012a)) (q (w 0x4041800f0f4a 0x3e02a8001009a 0x42d588690fed 0x763cf87df05aa) (w 0x7402f80450051 0xb543f587e70002 0x3c3cf80530fbe 0x1e7c16a809e803b)))) (q (q (q (w 0x4641218102808b 0x34c5ce8c37062a 0x743f781c3008a 0x1fac3f687db0002) (w 0x1e7c02987df05aa 0x19a4540400f801e 0x3c4148857003b 0x400e804e808b)) (q (w 0x13600080b4803b 0x7402386ed0052 0x76022800f0002 0xb54376804d0fe5) (w 0x743f187df0f3e 0x3e03c8075001e 0x226445088dd0c25 0x760008831137a))) (q (q (w 0x101a022c6ed1071 0x8c01e8867093e 0x216c06b81050ec6 0x1f8c3d4882910be) (w 0x3c0008075016e 0x17b4715821e808f 0x25941bb88c0809b 0x264707836b0c02)) (q (w 0x17142e08605004a 0x1d40a78117009a 0x181a026c001086a 0x134032805b0aca) (w 0xddc0128490809f 0x421a8e930b86 0x7bc53a816280a7 0x42406a8b8d16a2))))) (q (q (q (q (w 0x10d4029804d009e 0x403a80b70052 0x16e4302404d8046 0x33940ad404f8002) (w 0x1042b88b8d1782 0x13c45480130ad6 0x1974026809100f6 0x1ae400e88f30d6a)) (q (w 0x24f435d8775016e 0xa412680750046 0xf401480470002 0x400780750046) (w 0x1a0c01288ce803b 0x217c43380d70292 0x1d405b87e31052 0x312420640478002))) (q (q (w 0x383c0cf404d8816 0x134035823b03ea 0x27b421a404d9342 0x1ad447e804d08be) (w 0xc4023824d127e 0xa4011803d003a 0x76000800f00ea 0xde45ea80c51495)) (q (w 0x274c45d82631d26 0xc6000807509ea 0x1043b3838503c1 0xc4068801304c6) (w 0x1c52009c00109ea 0x153c4b9806d004a 0x24421a40258af6 0x2d0c0128a3915da)))) (q (q (q (w 0x74012c0130002 0x2dc007401d801e 0x20a4025885e8063 0x403a87e30f52) (w 0xc40148223008f 0x1bb4023404b8002 0xa4018804b007a 0x10201ec00100ea)) (q (w 0x119422a80371716 0x28e401181390006 0xc427b88a901d2 0x740078001007a) (w 0x41443f400f80f2 0x760008d5d1502 0x122018c3df13d5 0x160c4e640378002))) (q (q (w 0xec5678b5b01c6 0x421e800f0002 0xf60008b628077 0x2b12023c6d50f05) (w 0xac0d0836b005a 0x13d401780e91152 0x48a015c03b0002 0x216c433885f0386)) (q (w 0x154c000885d1052 0x221a016c03b0056 0xaea017cdcf1bd2 0x1ad404186951b4a) (w 0xbc16b893f1076 0x23640cf402f849a 0x1ac28988ed06da 0x27f44bb871f0f36))))))) (q (q (q (q (q (q (w 0x44598dcf020a 0x23b421a819e8093 0xaec15c89c504ca 0x20ec35a806b0d2a) (w 0x12416b893f15c2 0x93401781a709d6 0x1ac031402f8002 0xdb429485d3031e)) (q (w 0x1c6431885130a1e 0x225449d86870d16 0xfd445988231b9e 0x1ac46b89c48093) (w 0x23f44cb823b11a6 0x12416b893f0d6a 0x13ac70783c103ea 0xa5c00c81a701de))) (q (q (w 0xf4000802f019e 0xb4126802b0076 0x20d4019883c8093 0xb402487f91066) (w 0xb601d802b0aa6 0x70c29386130d71 0x2fec3f787f7127e 0x401687e30fbe)) (q (w 0xa2015c02b0076 0xae03a802b0002 0xb62bd800110c9 0x4e000801312e1) (w 0x52019ccf90011 0xf4012802d0026 0xcc42f40138056 0x65c08140159052)))) (q (q (q (w 0x70c309896109fe 0x2406780888057 0x20a442f8015006e 0x401e80390aa6) (w 0x139c04040098026 0x401e80390002 0x56004803b0026 0xa401785a71935)) (q (w 0x373a012c001004a 0x1b1c3bd402d85ae 0xbe3c689c5118a 0x5400080390049) (w 0x4c01d803d0012 0xc7c04b8cfc802b 0x1b5430881530e92 0x6143c18ad10496))) (q (q (w 0x20cc3fc8553001e 0x1f0c0888835107a 0x2400a882f19ba 0x401d803d0072) (w 0xec08340098026 0x3c0c2877d0496 0x1d400487e30026 0x120c00288568013)) (q (w 0x4e42d88630002 0x401484830031 0x1401a40138026 0x32002c86310b6) (w 0x2254168807d0036 0x2f5c376820d004e 0x4435a83590a0a 0x2674053875b0e7a))))) (q (q (q (q (w 0x1400080290ee6 0x172002c0230026 0x2dc6ac400d8002 0x20c441e88391772) (w 0x1601180051052 0x4232808b0975 0x120c6db8aa48027 0x2a9200ac00108ca)) (q (w 0x200467c88570062 0x663ad870310ba 0x219c00a8859016e 0x1d0200ac02310b6) (w 0x4c23180df1b4e 0x4e002800108ca 0x221c21986a71581 0x1dc43168a810f42))) (q (q (w 0x1bcc27086dc8037 0x221c04183b3087e 0x22ac41188b9112a 0x33c14b8025817e) (w 0x2f1c20040318002 0x226c43d8c5f1b62 0x260400d80cf0062 0x2401180150ee6)) (q (w 0x4e05b80050026 0x31c02c400d801a 0x20b470f87c300ca 0x400780b71ab6) (w 0x344178009106e 0x1600280131062 0x36dc006c9ad18f1 0x4e132800108ca)))) (q (q (q (w 0x215c00180ff155d 0x3c42f81c30026 0x2b7a009c00108ca 0x36041800d005a) (w 0x3421984490959 0x13dc000845504ca 0x42328db70012 0x407484550026)) (q (w 0x14004802309ee 0xc0738040801b 0x42328455001a 0x2400284f7001e) (w 0x3192001c00100ba 0xa640c589ef092a 0x4e4077802907b6 0xfd438c80cf01ba))) (q (q (w 0x70c00c8771006e 0x216c433885f10b2 0x14004800110ba 0x92006c0030046) (w 0x4e06780011152 0x25846af81d30205 0x26f44508dbb003e 0x225c406889b1132)) (q (w 0x20406d82270026 0x18b43ad86b5003a 0x3443b9899d0ee2 0x28c2009c4f70002) (w 0xb4403b8037003e 0x1bb410680271166 0x14400880a717ae 0x400981390052)))))) (q (q (q (q (w 0x26743ad873d0d6a 0x14004800d0ee6 0x1a006c0030046 0x5943d083b3011e) (w 0x20cc3fc8d5b105a 0x2422003c7731302 0x270c64084950aea 0xf6c17182df0316)) (q (w 0x4e40cf80450052 0x13dc00088a9000e 0x20f441b88330ff2 0x1d6c39e8835105e) (w 0x20a44188a370c62 0x8c0028009001a 0x401540038006 0x402140058c5a))) (q (q (w 0x141108960800f 0x1df400387ef0386 0x90c123831f0c5a 0x15c3b88c270482) (w 0x2fec3fb803f01e6 0x8c00187e30fbe 0x2dc332400380ea 0x60400740058002)) (q (w 0x326c25c84e8800f 0xa006c00108ca 0x2bc42b4005800a 0x216403880b70222) (w 0x2443087870f8e 0xc003800f030a 0x2d40104005800a 0x6140048001016e)))) (q (q (q (w 0x140018023001e 0x1fe44198046800b 0x1f1c79288588023 0x91c07240138f0e) (w 0x2c00f80db12c2 0x1e443ca877b1582 0x1e4c01789c50efe 0x1d6c35a80010f36)) (q (w 0x1dcc4ce87710c5a 0x2e51b86310026 0x1c412580171959 0x4c3b9899d0016) (w 0x4c0088a370c62 0x357431888a9001a 0x1427b8023146e 0x3c0c280090002))) (q (w 0x41a000c003000e 0x1f8c3be824b0046 0xc00781850002 0x7900ea) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h55 h59 h61 h80 h95 h96 h97 h107 h108 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3987 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u23 Z1039 23),(R Z1984 u55 55),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u23 Z319 23),Z4109,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1274,(R u98 Z2151 98),Z3524⟩,⟨(R Z590 u16 16),Z1455,(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨(R u80 Z816 80),(R u107 Z1789 107),(R u126 Z2787 126),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2025,Z3321⟩,⟨⟨(R u1 Z415 1),Z4139,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1322 82),(R Z2247 u43 43),Z3589⟩,⟨Z634,Z1501,(R (R Z2645 u119 119) u123 123),Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2904,Z3920⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4051,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,Z2053,Z3380⟩,⟨Z478,Z1370,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z664,(R u127 (R u95 Z1595 95) 127),Z2682,Z3828⟩,⟨(R u23 Z934 23),Z1881,(R (R Z2961 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4074 u96 96),(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1232 u87 87) u96 96),(R u107 Z2094 107),Z3463⟩,⟨(R Z536 u43 43),Z1411,Z2446,Z3688⟩,⟨Z735,(R u34 Z1726 34),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u18 Z986 18),(R u34 Z1911 34),Z3071,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,(R Z2006 u111 111),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,Z1285,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3540⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2604,Z3762⟩,⟨(R (R u80 Z826 80) u96 96),(R Z1795 u97 97),Z2795,Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z2034,Z3327⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),Z2285,Z3595⟩,⟨Z646,Z1508,Z2653,Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1850 u108 108),(R (R Z2910 u119 119) u128 128),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1189 23),Z2057,Z3397⟩,⟨(R Z509 u66 66),(R u95 Z1379 95),Z2336,Z3639⟩,⟨Z669,(R Z1628 u31 31),Z2693,Z3832⟩,⟨Z952,Z1888,Z2969,Z3949⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,Z1239,(R u107 Z2106 107),Z3488⟩,⟨(R u107 Z548 107),Z1429,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3706⟩,⟨(R u80 Z751 80),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3875⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R Z3092 u59 59),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2011,(R u63 Z3270 63)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,(R u18 Z1293 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3559⟩,⟨Z622,(R u95 Z1475 95),(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨Z830,(R u34 Z1802 34),Z2872,Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z1130 23),Z2042,Z3337⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1344,(R Z2300 u61 61),Z3604⟩,⟨Z652,(R Z1526 u62 62),Z2665,Z3809⟩,⟨(R u82 Z906 82),Z1860,(R (R Z2934 u59 59) u61 61),Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1197,Z2064,Z3424⟩,⟨Z513,Z1395,(R Z2354 u62 62),Z3651⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),Z3839⟩,⟨(R Z966 u87 87),Z1898,Z2994,Z3955⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4093,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1248,(R u34 Z2119 34),Z3495⟩,⟨(R u107 Z556 107),(R Z1441 u96 96),Z2512,Z3737⟩,⟨(R u95 Z767 95),Z1765,Z2753,Z3883⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z3112,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z2017,(R u63 Z3274 63)⟩,⟨⟨(R u80 Z387 80),Z4135,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1303 18),Z2239,Z3575⟩,⟨Z630,(R u95 Z1484 95),Z2636,Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R Z2883 u55 55),Z3915⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4046,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2046,Z3353⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2324 u110 110) u111 111),Z3616⟩,⟨Z658,(R u126 Z1545 126),Z2678,Z3817⟩,⟨Z917,Z1874,Z2947,Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4069 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1202,(R Z2086 u43 43),Z3456⟩,⟨Z520,Z1403,(R u63 Z2396 63),Z3670⟩,⟨(R u80 Z700 80),(R u34 Z1714 34),Z2719,Z3849⟩,⟨(R u18 Z973 18),(R Z1904 u97 97),(R u126 Z3003 126),Z3959⟩⟩,⟨⟨⟨Z315,Z4104,Z315,Z315⟩,Z1259,(R u34 Z2131 34),Z3505⟩,⟨Z574,(R Z1446 u96 96),(R (R Z2538 u97 97) u114 114),Z3742⟩,⟨(R u80 Z808 80),Z1778,(R Z2779 u62 62),Z3895⟩,⟨(R u23 Z1027 23),Z1965,(R (R Z3121 u108 108) u123 123),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3988 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1043,Z1985,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u23 Z320 23),Z4110,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1277,(R u98 Z2163 98),Z3536⟩,⟨(R u80 Z592 80),Z1464,(R u34 (R u18 Z2561 18) 34),Z3758⟩,⟨(R u80 Z818 80),(R u107 Z1790 107),(R u126 Z2788 126),Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1095 18),Z2028,Z3323⟩,⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),Z2276,Z3591⟩,⟨Z637,Z1502,(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨(R u18 Z887 18),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4053,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1184 23),Z2054,Z3382⟩,⟨(R Z483 u2 2),(R u95 Z1372 95),Z2330,Z3632⟩,⟨Z665,(R u127 (R u95 Z1598 95) 127),Z2690,Z3829⟩,⟨(R u23 Z935 23),Z1882,(R (R Z2964 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4075 u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1233 u87 87) u96 96),Z2096,Z3464⟩,⟨(R u107 Z542 107),Z1412,(R Z2458 u16 16),Z3691⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R Z1729 u2 2) 34),Z2732,Z3864⟩,⟨Z995,(R u34 Z1916 34),Z3085,(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,(R (R Z2008 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨⟨Z335,Z4125,Z335,Z335⟩,Z1286,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3542⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),Z2610,Z3763⟩,⟨(R (R u80 Z827 80) u96 96),Z1799,(R u126 Z2799 126),Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z2039,Z3328⟩,⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),Z2294,Z3596⟩,⟨Z648,Z1512,Z2654,Z3805⟩,⟨(R u82 Z901 82),Z1852,Z2912,Z3926⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1190 23),Z2059,Z3399⟩,⟨(R Z510 u66 66),(R u95 Z1384 95),Z2338,Z3641⟩,⟨Z670,(R (R Z1629 u16 16) u31 31),(R Z2695 u114 114),Z3833⟩,⟨Z953,Z1892,(R Z2990 u62 62),Z3951⟩⟩,⟨⟨⟨Z300,Z4083,Z300,Z300⟩,Z1242,Z2109,Z3489⟩,⟨Z550,Z1430,Z2488,Z3726⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R Z3093 u59 59),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4005,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),Z2013,(R u63 Z3271 63)⟩,⟨⟨(R Z377 u16 16),Z4130,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1297 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3560⟩,⟨Z624,(R u95 Z1476 95),(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2878,Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1132 23),Z2043,Z3339⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1349,(R Z2302 u61 61),Z3613⟩,⟨Z653,(R u126 Z1533 126),Z2670,Z3810⟩,⟨(R u82 Z907 82),Z1866,(R (R Z2935 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1198,Z2070,Z3427⟩,⟨Z515,Z1399,(R u63 Z2385 63),Z3661⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1666 1) 34),Z2700,Z3841⟩,⟨Z970,(R Z1900 u97 97),Z2995,Z3956⟩⟩,⟨⟨⟨Z309,Z4095,Z309,Z309⟩,Z1251,(R u34 Z2122 34),Z3496⟩,⟨(R u107 Z557 107),(R Z1442 u96 96),Z2513,Z3738⟩,⟨(R u80 Z804 80),(R Z1768 u43 43),Z2756,Z3884⟩,⟨Z1021,(R Z1955 u110 110),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z2019,Z3317⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,(R u18 Z1306 18),Z2240,Z3577⟩,⟨Z631,(R u95 Z1485 95),(R (R Z2641 u119 119) u123 123),Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1814 34),(R Z2884 u55 55),Z3916⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2047,Z3357⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3617⟩,⟨Z659,(R u126 Z1546 126),Z2679,Z3823⟩,⟨(R u23 Z922 23),Z1875,Z2948,Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4070 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,(R Z2088 u43 43),Z3458⟩,⟨Z524,Z1404,(R u63 Z2398 63),Z3680⟩,⟨Z703,(R u34 Z1715 34),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R u18 Z981 18),Z1905,(R u126 Z3004 126),Z3961⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4105,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1260,(R u34 Z2132 34),Z3512⟩,⟨Z575,Z1447,(R (R Z2539 u97 97) u114 114),Z3745⟩,⟨(R u80 Z810 80),Z1779,(R u126 Z2781 126),Z3896⟩,⟨Z1032,(R Z1979 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3993,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,Z1988,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z322,Z4111,Z322,Z322⟩,Z1280,(R (R Z2166 u108 108) u110 110),Z3538⟩,⟨(R u80 Z597 80),(R Z1468 u31 31),Z2594,Z3760⟩,⟨(R u80 Z821 80),Z1791,(R u126 Z2793 126),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),Z2029,Z3324⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),Z2281,Z3593⟩,⟨Z638,Z1503,Z2647,Z3799⟩,⟨(R u18 Z890 18),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,(R u23 Z1186 23),Z2055,Z3384⟩,⟨Z486,(R u95 Z1373 95),Z2331,Z3633⟩,⟨Z667,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2691,Z3830⟩,⟨(R u23 Z936 23),Z1886,Z2965,Z3945⟩⟩,⟨⟨⟨Z281,(R Z4076 u96 96),Z281,Z281⟩,Z1235,(R u107 Z2102 107),Z3465⟩,⟨(R u107 Z545 107),Z1413,(R Z2459 u16 16),Z3703⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1735 98),Z2733,Z3866⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z3086,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3999,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1070 u87 87),(R (R Z2009 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z341,Z4127,Z341,Z341⟩,Z1288,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3543⟩,⟨Z620,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R (R u80 Z828 80) u96 96),(R u34 Z1800 34),(R Z2802 u114 114),Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2040,Z3333⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,(R Z2297 u61 61),Z3602⟩,⟨Z650,Z1514,Z2655,Z3806⟩,⟨(R u82 Z902 82),Z1854,Z2932,Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1191 23),Z2060,Z3417⟩,⟨(R Z511 u66 66),(R Z1391 u123 123),Z2342,Z3642⟩,⟨Z671,(R (R Z1630 u16 16) u31 31),(R Z2696 u114 114),Z3835⟩,⟨Z963,Z1893,(R Z2991 u62 62),Z3952⟩⟩,⟨⟨⟨Z302,Z4085,Z302,Z302⟩,Z1245,(R Z2115 u97 97),Z3491⟩,⟨(R u107 Z551 107),Z1436,Z2499,Z3733⟩,⟨(R u95 (R u80 Z756 80) 95),Z1746,(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),(R Z3094 u59 59),Z3973⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R u18 Z1081 18),Z2014,(R u63 Z3272 63)⟩,⟨⟨(R Z378 u16 16),Z4131,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1299 18),Z2235,Z3572⟩,⟨Z626,Z1478,Z2623,Z3784⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R Z2880 u55 55),Z3913⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R u23 Z1135 23),Z2044,Z3341⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1355,Z2320,Z3614⟩,⟨Z654,(R u126 Z1535 126),Z2671,Z3813⟩,⟨(R u82 Z910 82),Z1867,(R (R Z2938 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4065 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1199,Z2074,Z3439⟩,⟨Z517,Z1400,(R u63 Z2390 63),Z3665⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1668 1) 34),Z2706,Z3847⟩,⟨(R u18 Z971 18),(R Z1901 u97 97),(R u126 Z2997 126),Z3957⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4097,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1254,(R u34 Z2125 34),Z3498⟩,⟨(R u107 Z558 107),(R Z1443 u96 96),Z2525,Z3739⟩,⟨(R u80 Z805 80),(R Z1770 u43 43),Z2757,Z3885⟩,⟨Z1023,Z1958,(R (R Z3119 u123 123) u128 128),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z2020,Z3318⟩,⟨⟨Z406,Z4137,Z406,Z406⟩,(R u82 Z1316 82),Z2241,Z3578⟩,⟨Z632,(R Z1498 u125 125),(R (R Z2642 u119 119) u123 123),Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2897,Z3918⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2051,Z3372⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3618⟩,⟨Z660,(R Z1547 u96 96),Z2680,Z3826⟩,⟨(R u23 Z924 23),Z1877,(R (R Z2959 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4071 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,(R u107 Z2091 107),Z3460⟩,⟨Z529,Z1406,(R u63 Z2402 63),Z3684⟩,⟨(R Z722 u110 110),(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),(R u126 Z3010 126),Z3962⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4106,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1265,(R u34 Z2134 34),Z3517⟩,⟨Z581,Z1452,(R u34 (R u18 Z2551 18) 34),Z3747⟩,⟨(R u80 Z812 80),(R u107 Z1780 107),Z2782,Z3897⟩,⟨(R u23 Z1037 23),(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R (R Z2005 u111 111) u119 119),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z330,Z4112,Z330,Z330⟩,Z1282,(R u107 Z2211 107),Z3539⟩,⟨(R Z615 u108 108),(R (R Z1469 u31 31) u61 61),Z2598,Z3761⟩,⟨(R (R u80 Z824 80) u96 96),(R u107 Z1792 107),(R u126 Z2794 126),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),Z2031,Z3325⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),Z2283,Z3594⟩,⟨Z645,Z1506,Z2652,Z3800⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),(R (R Z2909 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1187 23),Z2056,Z3392⟩,⟨Z498,Z1375,Z2333,Z3635⟩,⟨Z668,Z1617,Z2692,Z3831⟩,⟨Z941,Z1887,Z2968,(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z4077 u96 96),Z287,Z287⟩,Z1236,(R u107 Z2103 107),Z3467⟩,⟨(R u107 Z547 107),Z1424,(R Z2460 u16 16),Z3704⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1736 98),Z2736,Z3868⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z3091,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1072 u87 87),(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63)⟩,⟨⟨(R Z347 u87 87),Z4128,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u18 Z1290 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3553⟩,⟨Z621,(R u95 Z1474 95),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1801 34),Z2859,Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2041,Z3335⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1343,(R Z2299 u61 61),Z3603⟩,⟨Z651,(R Z1525 u62 62),Z2656,Z3808⟩,⟨(R u82 Z903 82),Z1855,(R (R Z2933 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1192 23),Z2063,Z3422⟩,⟨Z512,Z1394,Z2344,Z3644⟩,⟨Z680,(R (R Z1631 u16 16) u31 31),(R Z2697 u114 114),Z3837⟩,⟨(R Z964 u87 87),Z1894,(R u126 Z2992 126),Z3953⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4091,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1247,Z2117,Z3493⟩,⟨(R u107 Z554 107),Z1440,Z2511,Z3735⟩,⟨(R u95 (R u80 Z758 80) 95),Z1752,(R (R Z2752 u119 119) u125 125),Z3882⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R Z3096 u59 59),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),Z2016,(R u63 Z3273 63)⟩,⟨⟨(R u80 Z384 80),Z4133,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u18 Z1302 18),Z2236,Z3574⟩,⟨Z628,Z1481,Z2630,Z3786⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1812 34),(R Z2881 u55 55),Z3914⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,(R u23 Z1141 23),Z2045,Z3352⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3615⟩,⟨Z657,(R u126 Z1536 126),Z2673,Z3816⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1872,Z2946,Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4067 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1200,Z2083,Z3451⟩,⟨Z518,Z1401,(R u63 Z2392 63),Z3668⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1669 1) 34),Z2710,Z3848⟩,⟨(R u18 Z972 18),(R Z1903 u97 97),(R u126 Z2998 126),Z3958⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4099,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1256,(R u34 Z2128 34),Z3500⟩,⟨Z559,(R Z1445 u96 96),(R (R Z2537 u97 97) u114 114),Z3741⟩,⟨(R u80 Z807 80),(R u107 Z1777 107),(R Z2778 u62 62),Z3886⟩,⟨(R u23 Z1025 23),Z1962,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z2021,Z3319⟩,⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1319 82),Z2242,Z3579⟩,⟨Z633,Z1500,(R Z2643 u119 119),Z3792⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2898,Z3919⟩⟩,⟨⟨⟨Z185,(R Z4050 u96 96),Z185,Z185⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2052,Z3375⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u95 Z1368 95),(R (R Z2327 u110 110) u125 125),Z3619⟩,⟨Z663,(R u127 (R u95 Z1592 95) 127),Z2681,Z3827⟩,⟨Z926,Z1880,(R (R Z2960 u123 123) u125 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4073 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1229 u87 87) u96 96),(R u107 Z2093 107),Z3462⟩,⟨(R Z534 u43 43),Z1407,Z2435,Z3686⟩,⟨Z724,(R u34 Z1724 34),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),(R Z3015 u114 114),Z3964⟩⟩,⟨⟨⟨Z318,Z4108,Z318,Z318⟩,Z1268,(R u34 Z2135 34),Z3521⟩,⟨(R Z588 u16 16),Z1453,(R u34 (R u18 Z2557 18) 34),Z3749⟩,⟨(R u80 Z814 80),(R u107 Z1781 107),Z2783,Z3898⟩,⟨(R u23 Z1038 23),(R Z1983 u55 55),(R u126 Z3221 126),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
