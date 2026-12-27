import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 90119) (lf 47834057990151) (lf 16443662515) (lf 90119)) (node (lf 172051) (lf 113813011087502) (lf 8658034801) (lf 172051)) (node (lf 127005875298439) (lf 118211594469526) (lf 3318163) (lf 127005875298439)) (node (lf 12416622741) (lf 1908841) (lf 1687630) (lf 12416622741))) (node (node (lf 335881) (lf 7047159881) (lf 139104933028053) (lf 335881)) (node (lf 14429905047) (lf 63227757764691) (lf 3490073) (lf 14429905047)) (node (lf 12550774955) (lf 12765570287955624935450) (lf 3342701) (lf 12550774955)) (node (lf 101167352135846) (lf 1117024664621220008) (lf 136354072559706) (lf 101167352135846))) (node (node (lf 106507) (lf 120410282221707) (lf 136904835801273) (lf 106507)) (node (lf 12550627475) (lf 981902380739747986) (lf 3522871) (lf 12550627475)) (node (lf 11879637135) (lf 8389369941) (lf 3408249) (lf 11879637135)) (node (lf 33539064422427) (lf 139104396091565) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 1225023080049508360) (lf 15906480269) (lf 14020102025498287898684) (lf 1225023080049508360)) (node (lf 10335993998) (lf 52232775721043) (lf 3490127) (lf 10335993998)) (node (lf 133602945179827) (lf 7718363235) (lf 3506559) (lf 133602945179827)) (node (lf 8389107765) (lf 132507057856721) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 1204363) (lf 127008023060679) (lf 16309182643) (lf 1204363)) (node (lf 14228553877) (lf 7583965263) (lf 3285391) (lf 14228553877)) (node (lf 7046832169) (lf 8120901719) (lf 3424615) (lf 7046832169)) (node (lf 9002857885867424759956) (lf 66527500754985) (lf 1966192) (lf 9002857885867424759956))) (node (node (lf 1812062219) (lf 14564335817) (lf 1117027414004367540) (lf 1812062219)) (node (lf 3825393673) (lf 63228026183699) (lf 3195173) (lf 3825393673)) (node (lf 4094009387) (lf 121510733439131) (lf 3441009) (lf 4094009387)) (node (lf 1515577) (lf 1630363545496207434) (lf 1515577) (lf 1515577))) (node (node (lf 1171471) (lf 119860459298954) (lf 136904768684216) (lf 1171471)) (node (lf 14698373275) (lf 1744981) (lf 3473723) (lf 14698373275)) (node (lf 11812552846) (lf 16980353243) (lf 3539321) (lf 11812552846)) (node (lf 11584834534455803985946) (lf 138554371571884) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 82814444134824463330082835) (lf 100949364581849158054887438) (lf 139104664527069) (lf 82814444134824463330082835)) (node (lf 1482925) (lf 12617996333166656897046) (lf 3359063) (lf 1482925)) (node (lf 133602945163411) (lf 1892455) (lf 117659958689846) (lf 133602945163411)) (node (lf 138551150198956) (lf 132506990739632) (lf 138551150198956) (lf 138551150198956)))) (node (node (node (lf 10134610055) (lf 127007486173319) (lf 66528306159669) (lf 10134610055)) (node (lf 3691175943) (lf 14027448521) (lf 3449251) (lf 3691175943)) (node (lf 15637749927) (lf 16711885015) (lf 3211625) (lf 15637749927)) (node (lf 11437233557518980268054) (lf 132506789404873) (lf 119860592590926) (lf 11437233557518980268054))) (node (node (lf 10403045515) (lf 1663051) (lf 13872528070710125199448) (lf 10403045515)) (node (lf 1261056277933637640) (lf 118211795902611) (lf 3211559) (lf 1261056277933637640)) (node (lf 12684992683) (lf 120410684874907) (lf 3391859) (lf 12684992683)) (node (lf 8120639529) (lf 1941613) (lf 8120639529) (lf 8120639529))) (node (node (lf 13892706443) (lf 6241787981) (lf 1990875) (lf 13892706443)) (node (lf 6241624085) (lf 16443416787) (lf 3547567) (lf 6241624085)) (node (lf 7583703081) (lf 6376087639) (lf 3391869) (lf 7583703081)) (node (lf 102816351084699) (lf 909415) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 14161191059) (lf 114912858300615) (lf 1056863) (lf 14161191059)) (node (lf 56628540137479) (lf 119311441748167) (lf 3490135) (lf 56628540137479)) (node (lf 1089973376486105234) (lf 13208364209366475784230) (lf 138550679928886) (lf 1089973376486105234)) (node (lf 178126521466952) (lf 1990771) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 13355901063) (lf 1035945575462789254) (lf 13724936103172250435636) (lf 13355901063)) (node (lf 14429642899) (lf 16174948553) (lf 3383707) (lf 14429642899)) (node (lf 1400875) (lf 1117012018962530504) (lf 3457387) (lf 1400875)) (node (lf 101717107957911) (lf 136905372803273) (lf 138552290541646) (lf 101717107957911))) (node (node (lf 13624369291) (lf 50033081278475) (lf 13872528070709319761976) (lf 13624369291)) (node (lf 6107127827) (lf 133605361377491) (lf 3408183) (lf 6107127827)) (node (lf 15906250925) (lf 1810525) (lf 3178869) (lf 15906250925)) (node (lf 136351858475188) (lf 8389501005) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 13892706439) (lf 14832771277) (lf 2072701) (lf 13892706439)) (node (lf 1279072875734843404) (lf 16443482325) (lf 3359055) (lf 1279072875734843404)) (node (lf 1466419) (lf 1810641) (lf 3383707) (lf 1466419)) (node (lf 846779546229620890) (lf 111225898279995991999184976) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 12013756563) (lf 114363102478534) (lf 778303) (lf 12013756563)) (node (lf 127005875314855) (lf 118761685926086) (lf 3440987) (lf 127005875314855)) (node (lf 12416622771) (lf 127558852821190) (lf 119859250413626) (lf 12416622771)) (node (lf 14228750536) (lf 1666395641519685682) (lf 14228750536) (lf 14228750536))))) (node (node (node (node (lf 141838208024582) (lf 56630151012359) (lf 134706483716307) (lf 141838208024582)) (node (lf 696341) (lf 1712209) (lf 3162371) (lf 696341)) (node (lf 1035927981128999046) (lf 1777753) (lf 3514795) (lf 1035927981128999046)) (node (lf 16443187381) (lf 66528037642343) (lf 1753174) (lf 16443187381))) (node (node (lf 598025) (lf 14027399367) (lf 139104933028021) (lf 598025)) (node (lf 118209782145159) (lf 63228026200147) (lf 3522841) (lf 118209782145159)) (node (lf 11611234443) (lf 12765570287405265141786) (lf 3285391) (lf 11611234443)) (node (lf 101167352135830) (lf 7449976875) (lf 131956831289446) (lf 101167352135830))) (node (node (lf 368653) (lf 120410416439435) (lf 136905574121688) (lf 368653)) (node (lf 14698111123) (lf 1089988771796639890) (lf 3359035) (lf 14698111123)) (node (lf 11476983951) (lf 8389369933) (lf 3424633) (lf 11476983951)) (node (lf 32439015923739) (lf 132507057627309) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 1204243) (lf 8707854109071898132620) (lf 16980549869) (lf 1204243)) (node (lf 160532187676712) (lf 52232775720983) (lf 3539279) (lf 160532187676712)) (node (lf 102816485367955) (lf 1884387) (lf 3539327) (lf 102816485367955)) (node (lf 8389107757) (lf 132507057856689) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 9799024774) (lf 118210990497927) (lf 1099011914909499570) (lf 9799024774)) (node (lf 1237015) (lf 7583965257) (lf 3293443) (lf 1237015)) (node (lf 7046897705) (lf 14564384981) (lf 3457383) (lf 7046897705)) (node (lf 1499191) (lf 66528037642281) (lf 1982578) (lf 1499191))) (node (node (lf 2885902347) (lf 15638077641) (lf 1135041812513849524) (lf 2885902347)) (node (lf 5972877321) (lf 12470404365078758055954) (lf 3260709) (lf 5972877321)) (node (lf 7315234859) (lf 14832853195) (lf 3457393) (lf 7315234859)) (node (lf 3825655849) (lf 1630363545496207402) (lf 3825655849) (lf 3825655849))) (node (node (lf 5301723147) (lf 119860593516682) (lf 2072819) (lf 5301723147)) (node (lf 981886983751221386) (lf 7852433491) (lf 3506491) (lf 981886983751221386)) (node (lf 11812520078) (lf 16980353237) (lf 3187075) (lf 11812520078)) (node (lf 11584834533905444192282) (lf 925807) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 10134659219) (lf 100949364644900102929465358) (lf 139104664395965) (lf 10134659219)) (node (lf 12081004712) (lf 12617969311018801217558) (lf 3408215) (lf 12081004712)) (node (lf 133603213598867) (lf 13208364209916567371846) (lf 119858981978166) (lf 133603213598867)) (node (lf 138551150149804) (lf 132506990543024) (lf 138551150149804) (lf 138551150149804)))) (node (node (node (lf 11208351879) (lf 1035945575865450695) (lf 68727329415253) (lf 11208351879)) (node (lf 5838659591) (lf 132505178595529) (lf 3482023) (lf 5838659591)) (node (lf 12416589993) (lf 136903762043081) (lf 3359083) (lf 12416589993)) (node (lf 11437260579666835849238) (lf 132506789404841) (lf 126457662455886) (lf 11437260579666835849238))) (node (node (lf 11476787339) (lf 50033081294923) (lf 13872528070710125199416) (lf 11476787339)) (node (lf 1261056277933621256) (lf 133605361361107) (lf 3162411) (lf 1261056277933621256)) (node (lf 15906218155) (lf 14698569883) (lf 3424627) (lf 15906218155)) (node (lf 136901614297269) (lf 8389533805) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13892706443) (lf 14027432139) (lf 1990843) (lf 13892706443)) (node (lf 6241624077) (lf 14832836821) (lf 3178821) (lf 6241624077)) (node (lf 16174686381) (lf 6376087631) (lf 3416479) (lf 16174686381)) (node (lf 12550824107) (lf 909391) (lf 12550824107) (lf 12550824107))) (node (node (lf 10403111059) (lf 114912858300559) (lf 1056831) (lf 10403111059)) (node (lf 1324087979945549830) (lf 119311441748119) (lf 3539287) (lf 1324087979945549830)) (node (lf 1482805) (lf 128108608643239) (lf 1523770) (lf 1482805)) (node (lf 1679561) (lf 64329148555347) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13356032135) (lf 1035945575865442438) (lf 139104933028083) (lf 13356032135)) (node (lf 118209782145171) (lf 1080978823360118984) (lf 3375377) (lf 118209782145171)) (node (lf 3959791659) (lf 1794139) (lf 3506539) (lf 3959791659)) (node (lf 101717107859607) (lf 136905372803241) (lf 119861129461846) (lf 101717107859607))) (node (node (lf 13624500363) (lf 5302214667) (lf 136905641238745) (lf 13624500363)) (node (lf 3959644171) (lf 120410953375891) (lf 3424567) (lf 3959644171)) (node (lf 15906349229) (lf 6241869909) (lf 3277173) (lf 15906349229)) (node (lf 136351858475176) (lf 8389500973) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 1695887) (lf 15906513101) (lf 14020102025498824900700) (lf 1695887)) (node (lf 1269911) (lf 16443416725) (lf 3408207) (lf 1269911)) (node (lf 63225878470707) (lf 1777873) (lf 3408255) (lf 63225878470707)) (node (lf 1548349) (lf 111225898279995991999184944) (lf 1548349) (lf 1548349))) (node (node (lf 14161240211) (lf 936862535504150670) (lf 1720445433782452286) (lf 14161240211)) (node (lf 12282290311) (lf 972895731106496662) (lf 3473755) (lf 12282290311)) (node (lf 12685058227) (lf 127558852821158) (lf 126456320278586) (lf 12685058227)) (node (lf 1630279) (lf 1666395090623021106) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1138823) (lf 118211393167559) (lf 134706483585203) (lf 1138823)) (node (lf 12080816274) (lf 5436465229) (lf 3187075) (lf 12080816274)) (node (lf 3825541159) (lf 5973401685) (lf 3359079) (lf 3825541159)) (node (lf 12685058197) (lf 62129454243913) (lf 1785946) (lf 12685058197))) (node (node (lf 13423149193) (lf 14564270279) (lf 136905641074869) (lf 13423149193)) (node (lf 963870385950048390) (lf 63228026216531) (lf 3522845) (lf 963870385950048390)) (node (lf 12550758539) (lf 121510733439179) (lf 3375473) (lf 12550758539)) (node (lf 101167352037526) (lf 7315677259) (lf 133056342933606) (lf 101167352037526))) (node (node (lf 630797) (lf 119860593524939) (lf 136905574121656) (lf 630797)) (node (lf 12550627467) (lf 1089990970819895442) (lf 3391803) (lf 12550627467)) (node (lf 96768433111182) (lf 14832853205) (lf 3449251) (lf 96768433111182)) (node (lf 11584834534455804051498) (lf 138554573168812) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 5570224147) (lf 1695823) (lf 16980549853) (lf 5570224147)) (node (lf 1417385) (lf 52232641470487) (lf 3162451) (lf 1417385)) (node (lf 102816619585683) (lf 16242229475) (lf 1490998) (lf 102816619585683)) (node (lf 103916332548268) (lf 132506789224625) (lf 103916332548268) (lf 103916332548268)))) (node (node (node (lf 1105927) (lf 127008023109831) (lf 2007157) (lf 1105927)) (node (lf 3691175955) (lf 14027448525) (lf 3350935) (lf 3691175955)) (node (lf 11879653543) (lf 136903762043093) (lf 3506535) (lf 11879653543)) (node (lf 11437260579666835947558) (lf 13282196226605859799080) (lf 2031736) (lf 11437260579666835947558))) (node (node (lf 10403029131) (lf 15638143177) (lf 1135043461982617780) (lf 10403029131)) (node (lf 1261038683465875464) (lf 120410953392339) (lf 3309861) (lf 1261038683465875464)) (node (lf 7315365933) (lf 14832853147) (lf 3482023) (lf 7315365933)) (node (lf 8120639543) (lf 1630363545496010794) (lf 8120639543) (lf 8120639543))) (node (node (lf 5301723143) (lf 1679437) (lf 2072795) (lf 5301723143)) (node (lf 4093861909) (lf 14564368595) (lf 3522875) (lf 4093861909)) (node (lf 11409866894) (lf 16980353229) (lf 3219847) (lf 11409866894)) (node (lf 12685107379) (lf 7584211047) (lf 12685107379) (lf 12685107379))) (node (node (lf 10403094675) (lf 100949364644900102929432590) (lf 1139544861982818492) (lf 10403094675)) (node (lf 1368103) (lf 12617996333166656798742) (lf 3424599) (lf 1368103)) (node (lf 837769598330101906) (lf 13208364209916567371814) (lf 131953610063926) (lf 837769598330101906)) (node (lf 4228341815) (lf 132506722107568) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 13355835527) (lf 963883583378350214) (lf 68727329415221) (lf 13355835527)) (node (lf 5838921751) (lf 16174948559) (lf 3514795) (lf 5838921751)) (node (lf 15637815465) (lf 16711885013) (lf 3391851) (lf 15637815465)) (node (lf 11437260579116744491030) (lf 136904835915977) (lf 131955220676686) (lf 11437260579116744491030))) (node (node (lf 13624270987) (lf 5302231115) (lf 13872528070710125068344) (lf 13624270987)) (node (lf 1269787) (lf 120410819158163) (lf 3309867) (lf 1269787)) (node (lf 12685025453) (lf 14698504347) (lf 3506547) (lf 12685025453)) (node (lf 136901614297257) (lf 7584194637) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1171591) (lf 14832738507) (lf 1794235) (lf 1171591)) (node (lf 1279072873453092876) (lf 16443449557) (lf 3293509) (lf 1279072873453092876)) (node (lf 16174686377) (lf 6376054863) (lf 3441021) (lf 16174686377)) (node (lf 12550824091) (lf 7449927759) (lf 12550824091) (lf 12550824091))) (node (node (lf 12013723795) (lf 114912858267791) (lf 909407) (lf 12013723795)) (node (lf 12282306727) (lf 119311441649815) (lf 3359067) (lf 12282306727)) (node (lf 7852204085) (lf 128108608413863) (lf 113262180548666) (lf 7852204085)) (node (lf 1745097) (lf 1666395641519816786) (lf 1745097) (lf 1745097)))) (node (node (node (lf 7305658333200028598407) (lf 4899528713) (lf 136905641320661) (lf 7305658333200028598407)) (node (lf 12282159239) (lf 1728595) (lf 3522833) (lf 12282159239)) (node (lf 3959775243) (lf 12765570287955625001034) (lf 3539307) (lf 3959775243)) (node (lf 100617327796375) (lf 1080992019110232232) (lf 126458467762266) (lf 100617327796375))) (node (node (lf 7453250302387237781643) (lf 120410416455883) (lf 136905641238713) (lf 7453250302387237781643)) (node (lf 6107127819) (lf 133605092909203) (lf 3473719) (lf 6107127819)) (node (lf 11879669927) (lf 6241869901) (lf 3309941) (lf 11879669927)) (node (lf 136351858458792) (lf 13429788193594314162220) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 5435940877) (lf 14027432077) (lf 14020102025498824900668) (lf 5435940877)) (node (lf 1269903) (lf 9003002018649834406036) (lf 3440975) (lf 1269903)) (node (lf 102816619602099) (lf 14765719760) (lf 3441023) (lf 102816619602099)) (node (lf 4094124077) (lf 111225898279995991998988336) (lf 4094124077) (lf 4094124077))) (node (node (lf 14161436819) (lf 114363102478478) (lf 8658067577) (lf 14161436819)) (node (lf 15503646887) (lf 118761685926038) (lf 3490139) (lf 15503646887)) (node (lf 16443154611) (lf 127558852591782) (lf 133053390143546) (lf 16443154611)) (node (lf 56630151028807) (lf 16443662563) (lf 56630151028807) (lf 56630151028807))))) (node (node (node (node (lf 1204359) (lf 127007486189767) (lf 16309313715) (lf 1204359)) (node (lf 14228299922) (lf 5436465225) (lf 3260675) (lf 14228299922)) (node (lf 7046766631) (lf 5973401673) (lf 3408231) (lf 7046766631)) (node (lf 16443220149) (lf 66527500755017) (lf 1884262) (lf 16443220149))) (node (node (lf 1138699) (lf 15638012103) (lf 1135043461982863572) (lf 1138699)) (node (lf 5972877333) (lf 63227757748243) (lf 3178789) (lf 5972877333)) (node (lf 102266125508746) (lf 14832853203) (lf 3408241) (lf 102266125508746)) (node (lf 100617260679318) (lf 7315480619) (lf 133057014022256) (lf 100617260679318))) (node (node (lf 11543879818) (lf 113263389532298) (lf 136905573990584) (lf 11543879818)) (node (lf 14698111115) (lf 1089990970954113170) (lf 3440955) (lf 14698111115)) (node (lf 11812552870) (lf 14832853197) (lf 3506553) (lf 11812552870)) (node (lf 11584834534455804051482) (lf 131957301805228) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 3422773267) (lf 100949364644900102929465414) (lf 16980484317) (lf 3422773267)) (node (lf 1482921) (lf 12617996333166656897094) (lf 3277139) (lf 1482921)) (node (lf 133603213631667) (lf 1982691) (lf 113261912113206) (lf 133603213631667)) (node (lf 138551150198964) (lf 132506990739664) (lf 138551150198964) (lf 138551150198964)))) (node (node (node (lf 2617434119) (lf 118211393151111) (lf 68727597867123) (lf 2617434119)) (node (lf 5838659603) (lf 132505178595533) (lf 3416479) (lf 5838659603)) (node (lf 12416524455) (lf 14564384969) (lf 3539303) (lf 12416524455)) (node (lf 11437260579666835947542) (lf 136905372803303) (lf 2064508) (lf 11437260579666835947542))) (node (node (lf 11476770955) (lf 15638012041) (lf 2039929) (lf 11476770955)) (node (lf 1261056277933637652) (lf 133605092925651) (lf 3326245) (lf 1261056277933637652)) (node (lf 11879686315) (lf 14698569931) (lf 3359091) (lf 11879686315)) (node (lf 8120639541) (lf 1630363544824922154) (lf 8120639541) (lf 8120639541))) (node (node (lf 1171595) (lf 6241755211) (lf 2072763) (lf 1171595)) (node (lf 6241345549) (lf 14832804051) (lf 3162431) (lf 6241345549)) (node (lf 1450033) (lf 1135028616763703500) (lf 3375485) (lf 1450033)) (node (lf 12685107371) (lf 7584211023) (lf 12685107371) (lf 12685107371))) (node (node (lf 12013707411) (lf 100949364644899552838074382) (lf 1056879) (lf 12013707411)) (node (lf 56628540153895) (lf 12617996332616565440534) (lf 3473751) (lf 56628540153895)) (node (lf 1089971177462849682) (lf 13208364209916567142438) (lf 136351656640566) (lf 1089971177462849682)) (node (lf 174826577150006) (lf 1085497268139327664) (lf 174826577150006) (lf 174826577150006)))) (node (node (node (lf 11208417415) (lf 1035941177416278150) (lf 13724918087124272185396) (lf 11208417415)) (node (lf 12282159251) (lf 16174948557) (lf 3547567) (lf 12282159251)) (node (lf 15637881001) (lf 16711885001) (lf 3441003) (lf 15637881001)) (node (lf 101717107957927) (lf 136904835915945) (lf 133054732320846) (lf 101717107957927))) (node (node (lf 11476885643) (lf 6107553867) (lf 13872496542763149099064) (lf 11476885643)) (node (lf 3959644179) (lf 133604958691475) (lf 3359031) (lf 3959644179)) (node (lf 11879686285) (lf 990912328639266970) (lf 3539315) (lf 11879686285)) (node (lf 101717040857256) (lf 7584194605) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 13892706439) (lf 15906480331) (lf 138554707230906) (lf 13892706439)) (node (lf 1279072875734843412) (lf 14564368533) (lf 3342661) (lf 1279072875734843412)) (node (lf 131953275011240) (lf 1810649) (lf 3359103) (lf 131953275011240)) (node (lf 12550758555) (lf 1974385) (lf 12550758555) (lf 12550758555))) (node (node (lf 14161207443) (lf 113813078204559) (lf 909375) (lf 14161207443)) (node (lf 15503532199) (lf 118211661586583) (lf 3391835) (lf 15503532199)) (node (lf 7852171285) (lf 127008828350631) (lf 117660227125306) (lf 7852171285)) (node (lf 1745101) (lf 1666395641519816754) (lf 1745101) (lf 1745101)))) (node (node (node (lf 73735) (lf 7047094345) (lf 136905641320629) (lf 73735)) (node (lf 14429642887) (lf 50033618231379) (lf 3522835) (lf 14429642887)) (node (lf 1342104577746755594) (lf 12765570287955625000986) (lf 3178861) (lf 1342104577746755594)) (node (lf 828762948696850582) (lf 1117020816129196200) (lf 133055537627226) (lf 828762948696850582))) (node (node (lf 1155085) (lf 113813212455051) (lf 136905641107641) (lf 1155085)) (node (lf 6107389979) (lf 1089990970954121427) (lf 3506487) (lf 6107389979)) (node (lf 11879669903) (lf 8389369947) (lf 3375481) (lf 11879669903)) (node (lf 1531963) (lf 139104396091597) (lf 1531963) (lf 1531963))) (node (node (lf 1225005487863463944) (lf 15906611405) (lf 14020102025498824769596) (lf 1225005487863463944)) (node (lf 1237135) (lf 1761367) (lf 3457359) (lf 1237135)) (node (lf 100617462112403) (lf 1859683) (lf 3473791) (lf 100617462112403)) (node (lf 8389107771) (lf 111225898279995991730552880) (lf 8389107771) (lf 8389107771))) (node (node (lf 7748434236364146507923) (lf 114363102445710) (lf 8658067569) (lf 7748434236364146507923)) (node (lf 15503515783) (lf 118761685827734) (lf 3539291) (lf 15503515783)) (node (lf 12685090997) (lf 127008761233574) (lf 136351925076026) (lf 12685090997)) (node (lf 56630687948871) (lf 16443662547) (lf 56630687948871) (lf 56630687948871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a61e683cf0b25 0x9f22d5c22903f1 0x14122d6c2810446 0x15142a145058ab2) (w 0x150c2a285288b5f 0x10c22d9c3df0b63 0x155c23d45b58706 0x156429f45b78932)) (q (w 0x12442a184348b73 0x16f62ac85568b77 0x12b22dfc5050a7d 0x7c407184d50a02) (w 0x142e249850a895b 0x16f429f45c186e2 0x12da2e1c47b0b7b 0x4441d045c58b72))) (q (q (w 0x1726008827e8b8f 0x9fc2e5c2530b55 0x7e411f800a8b9b 0x14922e7c205041e) (w 0x155e2ab85d18ab2 0x16d22a3c4950a8d 0x158423d45b38b66 0x11ec24b85628ac3)) (q (w 0xf2c1e885a28b6b 0x17362e682808ba7 0xe7a2eac0a101c1 0x10b22ebc22706ea) (w 0x96c1f4442d8306 0x8a417f45d987da 0xa3c0fc45db8446 0xfa22eec223042e)))) (q (q (q (w 0x5e40b645df82a6 0x16141a4858e82db 0x178e1c783e88bc3 0xdea2f2c2cd0b95) (w 0x161c1c785e781fa 0x17a62c685890aca 0x153a2f5c04f0015 0x14b426f45ed8932)) (q (w 0x138628184e089bf 0x13d22f7c4910975 0x125426544f58ab2 0x17c62a984c48997) (w 0x153a265c4cb09f9 0xa440fc45f389ea 0x17de10682788beb 0x11ea2fac3470be9))) (q (q (w 0x16d4260455d8aba 0xd341a581f88b6b 0x17ee14681f88bf3 0x31c00545fd8b02) (w 0xd542cd85ff8186 0x156425b459b86a6 0x180e2e281928c03 0x12fa2a3c5470869)) (q (w 0x15142764495892a 0x18162ac84e889db 0x151c27846078a7e 0x182627684dc8a8f) (w 0x1542305c0fd034d 0x16c070460d8aa6 0x18461a281f88c1f 0x7c2309c05b0291))))) (q (q (q (q (w 0x1234257461589a6 0x13a4176448d81c6 0x185e1ef8588895f 0x2a30cc2bb05f9) (w 0x304005461b80a2 0x38230fc0c50c3b 0x188e0628621809e 0x160230dc61b0b01)) (q (w 0x17c425c462580b6 0x18a60ca81c70c4f 0x13da315c55909b1 0x18b627584f78aa6) (w 0xd72317c47d0b19 0xe642fc81f9052e 0x111c22486318842 0x18d620d84428c67))) (q (q (w 0xdf231bc4810b19 0x13ba31cc0f70726 0x18f61b7863b8a16 0x151426e463f85da) (w 0x190e304826c8c83 0x14c11f828d04f9 0xdf2322c00b03f2 0x3f40a6464781fa)) (q (w 0x9f410c803b0c93 0x532325c05304fe 0xa942c5464d824a 0x1154229864f8b0a) (w 0x194e1c1836e8ca3 0x160c06183510b09 0x190a2cdc59b0c36 0x16042c382ed07aa)))) (q (q (q (w 0xac417e46438b06 0xfa4115839e8cab 0x10040b8465787d6 0x5940d1465982fa) (w 0x14ae249852a8cb7 0x144a32ec40f0869 0x16c421c45138ab2 0x197e108827e8b63)) (q (w 0x6e60dd80e70371 0x14ca0ddc4c50389 0x94c12446618a8a 0x199613f82810cc7) (w 0x14da333c5590a5d 0x17b42974537892e 0x56c0ef83f708be 0x12442aa45ed88e2))) (q (q (w 0x2a334c54308be 0x19b604f866b8132 0x129c337c54b0905 0x14c2338c0e30006) (w 0xb8c0c746738aa6 0x123c29f84b9086a 0x11c429785310932 0x171421a42e388f2)) (q (w 0xfe417282e1031e 0xb8623c847105c6 0xb8e29885530a0d 0xb9624284830005) (w 0x2a241c2230431 0x19de04e8675812e 0x149a2aac5bb0aa9 0x6413f45bb8c1a)))))) (q (q (q (q (q (w 0x103c0d682e08cf3 0x19ee20783f885c3 0x120e140848304f9 0x52c33ec12f024d) (w 0xa4c0fc467f829a 0x11e40ad81ca8d03 0x125e24b84cc8d07 0x382266c40f08bd)) (q (w 0x174426c46858116 0x16c62d883de8ba3 0x1462313c6270319 0xebc264852d8a5a) (w 0x4e40a446838d06 0x4d40a446878266 0x4340a446898262 0x532346c1030d17))) (q (q (w 0x1a4633f868f806e 0x1452349c15b038d 0xe441f345158aa6 0x1a5e1c0836a8d2b) (w 0xd722fac3450be9 0xecc2304699852a 0x1a7602b82808d37 0x7e41a282b5066d)) (q (w 0x166c30d8291051a 0x1604140827900ae 0x160c1a8858506aa 0xad407e80a48b37) (w 0x7d410c80e1066e 0x16042cd82750036 0x160c1a8858506aa 0x1a7c166835c8d3f)))) (q (q (q (w 0x166c00d85ff066e 0x1a7e2c183510b0a 0x1a7c16180770c1d 0x17fc1aa8581066e) (w 0x1614228859b0036 0x9f22cdc58306a2 0x7e4148869f80b6 0x16042cd8345068e)) (q (w 0x160c1a8858506aa 0x1a860d6858c8b37 0x7e418a82e10b19 0x8f4138820706ba) (w 0xd542c083510b0a 0x15c00b80e0840f 0xf94141861685c3 0x81c1bc827f0702))) (q (q (w 0x5240a7810d0206 0x149426281c50232 0x12e40ef8499091e 0x3840458195096e) (w 0x11c42b2815b00b6 0xcac076847908ea 0xd9c2c584550ae6 0xb84226858f08a2)) (q (w 0x166c1a88585066a 0x12de2c183550b02 0x1fc0c082d70111 0x131604b860e85af) (w 0xcd4170800b096e 0x16042c2859b0486 0x12de2c1835506a2 0x5fc22b814303b1))))) (q (q (q (q (w 0x43c0de807b057a 0x7e40d18301047a 0xc44185830f0136 0x9dc01a835d0016) (w 0xc2c0fc427384e6 0x166e18082fd040a 0xd8c205861f08ad 0xc44185842d066a)) (q (w 0x1ec18082fd041a 0x68c07080390016 0x9ce25b80a104e6 0xbf4351c225042d) (w 0x3f4353c3010d4b 0x38401a800b0576 0xd4c2c280a10bfe 0xc02354c4b70b02))) (q (q (w 0x1e403e80e104ee 0x186c01c80e08d57 0x28413986ab0016 0x9ce25b86a904ca) (w 0x1ab6187820505fd 0xb3c1ae827105fd 0x1ab42cd81f9059a 0x5fc0c1846c8d5f)) (q (w 0x1aac0d1810f037a 0xd74139800b0622 0xa3412a8257047e 0x12dc35480a10d5e) (w 0x172c009827e84e7 0x6c17f8301059a 0x1aa61398017096e 0x1614198c33101c1)))) (q (q (q (w 0x1aa42c046ab86a6 0x5c00d83010d56 0x9ce25b82730026 0xbf2354c3b307b9) (w 0x17aa355c33706ae 0x17fc07086ab0576 0x12dc1a985850142 0x1422355c0fb04e6)) (q (w 0x183c2c045458a8a 0xa34312827c8d63 0x1aac2c082730b36 0x68a359c4b70142) (w 0x110c07481bd02e2 0xb4414a839d02ae 0x52413e830b055e 0x1ab413980f50c8a))) (q (q (w 0x2c01b861f0b02 0x3ec359807b0c36 0x191625b80a10d56 0x191435ac20d0501) (w 0x9cc25b807b0c36 0x1acc355858101f6 0x160425b80a10c1e 0xa442fe42738d56)) (q (w 0xbc41ae45fd8b02 0x1aae1a381f88c8b 0x6b41c186030865 0x112416e858d081a) (w 0x39c0878111010a 0x26410685870206 0x11c42cd82f90116 0x9cc2b280ed08f2))))))) (q (q (q (q (q (q (w 0x1a2a301c4b70616 0xd6430146b3806e 0x9942fe82950b12 0x6c17d4603851a) (w 0x17f41858603002e 0xc02301c265096e 0x7e235bc0170036 0x180c34f46b985a6)) (q (w 0x1aee1b085c08c07 0x8240ca8587097a 0xbf417c808b03f6 0x3b423c8475061e) (w 0x18441398565096e 0x11541a3857302b6 0x17fc22883370b16 0x16041a985850d6e))) (q (q (w 0x9cc2b284b70c06 0x130429b83fa8c07 0x22c2c3819506c2 0x88c11585db06f2) (w 0x159425b80ed08f2 0x1ab42c0453784e6 0x1614162835300ee 0xd740ad85368c23)) (q (w 0x184422a83270ae6 0x9cc2b2858b06ce 0x14de25b830f053a 0x16042fe820504f1) (w 0x161415c85368c23 0x180c25b861106a6 0x38400985ea8a6f 0x17aa308c4b705e6)))) (q (q (q (w 0x38417f85eb802a 0x123c0dd46ad896e 0x65401e84b90232 0x1ab4045866d01be) (w 0x18441ae825d03be 0x14dc0fc80ed08f2 0x163c19383330576 0x11542b9815b089a)) (q (w 0xae42c582730aca 0x1a7a0ddc4b70c06 0x16141a985810bfa 0x15c30d41bb8376) (w 0x1acc07045378b02 0x83417b800b0206 0x160429b82810036 0xab4158858506a6))) (q (q (w 0x180c13984b70376 0x38430f81268377 0x12dc0a4803b0cda 0x40c072810d0376) (w 0x6c13984b7041a 0x18462ff80e08c07 0x110c2c6461b8036 0xfe4356c40d081e)) (q (w 0x121c24484e70556 0x1374134804d0006 0x123c24880b70a62 0x77c25c84bb0c52) (w 0x15cc141815b032a 0x11541ae858b0b1e 0xb241a28451089a 0x1a34104837503f2))))) (q (q (q (q (w 0xbd4013803b0482 0x161430d808b0cda 0x11d4301858106a6 0x12dc16f80ed08f2) (w 0x6ec11882730aca 0x1a9205bc01b03f6 0xd400582bb04ee 0x16e426c44878036)) (q (w 0x103c13484350913 0x16242c5858f0512 0x95c1f38451089a 0x16342e581f9035a) (w 0xbf418183110616 0xaec243820906ea 0x2c1a985850cda 0x12413b80350b02))) (q (q (w 0x11c40fd801b016e 0x9cc2b284b708ea 0xc0205bc1bb0462 0x2dc25b82bb0132) (w 0x16141a98624890f 0x6ec01a800b090e 0x12ee06180e0890f 0x17f4158830b05f5)) (q (w 0x16141a9858104fe 0x2dc25b866d0976 0xd7217dc00b090e 0xc9434683790456) (w 0xec17c82b906ce 0xc3c05b8273090e 0x6ec1a98585096e 0xa4413f432585f6)))) (q (q (q (w 0x121c05b83250b02 0x139e0748156864b 0xe842238149036e 0xb441b383790222) (w 0xc2c34682f9055e 0x99413f85fd052a 0x121c05b8273096e 0x6ec17d83250076)) (q (w 0xab418582f884e7 0xd4c2c2824103f2 0xbec19280b7096e 0x9cc2c042fb8376) (w 0x179417f427385f6 0x6ec25b86b705f7 0x9fc1398017016e 0x2de1398013016e))) (q (q (w 0x6ec25b83310d6d 0x161413980170026 0x2de05b858106a6 0xe7a0ddc1190299) (w 0x9ce1f383eb022a 0xeb41d883b30b12 0x72426484930a32 0xc9623c847503be)) (q (w 0x160a198c3350491 0x32c1a8807b0602 0xe419a84878b0a 0xcc601c8330896f) (w 0x15942c583610d05 0x8342c381a70896 0x32c1a880790b06 0x2dc23a823d0b0a)))))) (q (q (q (q (q (w 0x15cc01c80b50462 0x16e619a824a8a63 0xe425b83310a62 0xc2c18781f8896f) (w 0x2dc0dd84b68a63 0x6b40d28564896f 0xe42dc45cb8352 0xc440dd83248b73)) (q (w 0x1ec2c182fd041a 0x1614065848706a2 0x7cc12985b9047a 0xe405a8231016e) (w 0xcc425b858f0ae6 0xe4064824a864b 0x3042e7827e8497 0xd440fb82530b06))) (q (q (w 0x92c06485850492 0x92e0708039064a 0x92a192c31703f1 0x3940de433180b6) (w 0x12de02a800a890f 0x92c01a83010576 0xd542c183530b0a 0x15922dcc3310b02)) (q (w 0x173e0ac815b034e 0x121427282ab07f2 0xa1c1a081f109a6 0x14bc2a8826908be) (w 0x150424c848f09b2 0x103c0ef84350a7e 0x172c2c5858f0ae6 0x1634228844d08aa)))) (q (q (q (w 0xc0c2988311049a 0x2c03182bb05fa 0x11c42dc81fb002a 0x12411880b708ea) (w 0xd4c2c2824b006a 0xcc42c083550b06 0x9a629882fe8497 0xd8424c852f07e9)) (q (w 0xdfc21a85870a7e 0x11342c78367081e 0x162c05b84710b96 0xc442c68303053a) (w 0xaae18082b905fe 0xae619b869d0bfd 0xa042fe82b50a6d 0xae415ac58104f2))) (q (q (w 0xaac2c183550b02 0x16c14042ab8496 0xd4c2c0824b0663 0x7e2155c2ab0b0a) (w 0xc042ed8341859e 0x160413c82ab04b2 0xd1c13444858496 0xaac24283530b0a)) (q (w 0x17f402d827a84d3 0xd442c08585068a 0xaac134858306aa 0x60c21542698496) (w 0x17fa13dc4430892 0x9a4125827d002a 0x173c0e342ab8b0a 0x10d429f84990986))))) (q (q (q (q (w 0x162c2c7840f03be 0x1144226858d0b96 0x11c417e83030622 0x1914242c0b708f2) (w 0x16140648573016a 0x16041aa858304d2 0xd14355448f8556 0x17fc105848f0987)) (q (w 0xaac2c083550b06 0xbf2105c58504d2 0x7e41348225064e 0x1552155c345068e) (w 0x163422f85cb0612 0x11442c5827b0d5a 0xd2419c80b708e2 0x160c1348227044a))) (q (q (w 0x11542b981df0556 0x17841a2834703f2 0xd5435842ab8b0a 0xcdc1ae82f10b06) (w 0x92c2c2820b0556 0x1a7c2c0420b84d2 0x92c10583530557 0x123e18484348417)) (q (w 0x9a413a868f0015 0xac4070820b016e 0x9d42fe820f0b36 0x82c2c0828d04d2) (w 0x864002867e89b3 0x8442ff44e5816e 0x161407080c909ca 0x9d426c858306a2)))) (q (q (q (w 0x9a410582230b02 0x15cc199848489b3 0xd4c2c280b50192 0xcce26c83550b06) (w 0xcdc07082bb0bd5 0xd542c285830666 0x9a412584d906a6 0x161a105c20b06b2)) (q (w 0x111c2c6424b86c2 0x15cc1b085ec84d3 0xce42c586ad08aa 0x161c228831b0bc2) (w 0xc9c17c82270412 0x7e429880a10aca 0xcce1058345068e 0x532242c66d0415))) (q (q (w 0x2dc19b803b006a 0x532199c4850666 0x121419980370062 0x6ec0e24333816e) (w 0x14cc24884c7090b 0x15940ad81df07f6 0x161c1b080a101be 0x163c1b3857306fe)) (q (w 0x2dc23c844d08aa 0xbdc14e84510b16 0x6da199c3330416 0xec0a644c78226) (w 0x14dc05b827d09b3 0x1604105866d0132 0x1396199858506a6 0x14be1c0840d0885)))))))) (q (q (q (q (q (q (q (w 0x110c22381170739 0xa0405b84d88a67 0x82c04c85370cda 0xccc2c283530b02) (w 0x44c08a844889b3 0x52c0a6812302ae 0x10ca2dcc0b70aab 0x124416e8543081a)) (q (w 0x39c2948359010a 0x48c0a7815707be 0x6b41c1814b029a 0x11d423885b90b1a) (w 0x17f41418537016e 0xd4c2c082950b12 0x136417b820d0b0e 0x159427285fd0616))) (q (q (w 0x1604050866d0132 0x82c199858506a6 0x124629683ac8667 0xcac05b820706fd) (w 0x56c226858f06ce 0x11542b984510b16 0x160412186770aca 0x160c1a8858506aa)) (q (w 0x1212103c3330416 0x11e428c84930992 0x6ec1d74485816e 0x81c2c38361090a) (w 0x15cc0ad80df03be 0x113422a858b0b1e 0x8c405b847508a2 0x160412186770aca)))) (q (q (q (w 0x160c1a8858506aa 0x16320ddc3330416 0x13a417583090aaa 0xecc1ec85250932) (w 0xa541bd85890702 0x9f410c800b0506 0x7d416681fb0032 0x1dc16182b50a6e)) (q (w 0x2dc23a8471053a 0xd542c0820b0116 0x163c22883670376 0x160c1a88585089a) (w 0x642ff40b78666 0x9f2103c3370572 0x81c1a285fd01be 0x16042c281bb016e))) (q (q (w 0xccc2c1835506a2 0xa442fd40b78416 0xc33784d28377 0x8c00f820783e2) (w 0x2bc05880830102 0x8e14c81f8803f 0x111a041c2250429 0xd92057c443022e)) (q (w 0x57c0d140b186ee 0x11ec2de84348417 0x13dc2ad42b5881e 0xbae23d831d0573) (w 0x8ce1198239040d 0x8e6115822306f9 0xf22199c31105f9 0x70c1fd437784be))))) (q (q (q (q (w 0xecc1d44471875e 0xe3c1f644758796 0xc9618a8324890b 0xdda011c2970045) (w 0x124e1f683e70272 0x53224cc20d0601 0xc413e44d38d16 0x16d40c744d98072)) (q (w 0x125624a84f089cb 0x157c23d44e9831e 0x14a62ad847a8a33 0x156a257c559095d) (w 0x150e23d85510aa6 0xd7226bc4d703e1 0x14407045518506 0x13c628184f08aa7))) (q (q (w 0x72c2acc4970ac5 0x1344260455b88f6 0x2540d684e48983 0xbe400c82fc8abf) (w 0x9f400a82788b6b 0xbe22dec2950b73 0x8622e5c5b5042e 0x14ca2dcc2790b72)) (q (w 0xc441ae45cf8622 0x17ae16885328bcb 0x17b612f825b06b9 0xdaa2abc55708f5) (w 0x1dc0d145fb8706 0xdec08784488c07 0x3e41bd461b872e 0x116a337c3970c8b)))) (q (q (q (w 0x852341c3d90b76 0x1a2e1bc837b0036 0xdfa108c21106fd 0xf622e3c3790b8e) (w 0xe3c221468d8702 0x1a96088839c8d3b 0x13540f846ab8892 0xdc4083838c83e3)) (q (w 0xc442e5438d86d6 0x13f628184fc89ab 0xa6a2acc55908f5 0x150421846b183ee) (w 0x15662ac81c68a83 0xc7a284c6410a11 0x99a15cc47b0572 0x83417c464183fe))) (q (q (w 0x1af61c783e68d67 0x190a314c1ed0c51 0x13c2aa4643816e 0xe24580028aab) (w 0x38a034c49f00d1 0x12a4071448b894e 0x38e25580e2893f 0x11ea0f7c4cf03dd)) (q (w 0x140c250447b8ac6 0x1276268849c8943 0x1292251c4d10945 0x134403444a589a2) (w 0x129e2a584b280d3 0x127a0f7c54b03dd 0x148c071449f8a9a 0xe280800281c7)))))) (q (q (q (q (q (w 0x175a0f8c50103e1 0x1432544a98222 0xf4411b86408957 0x133e27b84da8967) (w 0x4e4072839f07d9 0x140613984d18792 0xbaa281c4f70a51 0xefc13942eb846e)) (q (w 0xe1c1c484ac8a47 0x15362ab83dc8a97 0xba20e0c1c10759 0x16e22b1c4350c0e) (w 0x182413745d7847a 0x192e31683228c83 0x9fc13c80350491 0xfb409c83c88d7f))) (q (q (w 0x17cc19046c187ce 0xcfc05f84610be7 0x107434e46c383be 0x155e2ab83d88d8b) (w 0x1172363c0770581 0xdf2364c3dd0b76 0x25c0d146cb81da 0xe3c24946cd82d2)) (q (w 0x15361d9854c8d9f 0x1372368c3150d89 0x9b2369c3f50cc2 0x1b561ea804d0406) (w 0x141a36bc4cf0639 0x2542b146d98c1a 0xc7427e850c8ac7 0x1b6e11b81ff06d6)))) (q (q (q (w 0xc741fa83a508b5 0x137c13746dd8c1a 0x1b6e1e886da8dbf 0xd4002821904fd) (w 0x99a371c2490dc3 0x1b961e783d90ba2 0x158a373c0130015 0x19a421a4563835a)) (q (w 0xea429684ee8cd3 0x8dc0ff836105ce 0xe3c34546e9854a 0x1bb633084f88dd7) (w 0xbe2377c38107cd 0x1bc618e81fb053a 0x1482175c3d305d5 0x1dc1624521891a))) (q (q (w 0x824379c2ff05f2 0x8241c883788deb 0x82610483788def 0x1be6113822307cd) (w 0x93e128824f04cd 0xbfa128c257048d 0x89c1bd46fb83f6 0x1bbc1b546fd86fe)) (q (w 0x1c0603c81a28dff 0xd72381c1ff05cd 0x88c3794705869e 0x7d437a470783ea) (w 0x7cc0fa834e8deb 0x7cc1c886c08e13 0x6940bc81708723 0x274080870b834e))))) (q (q (q (q (w 0x6a418184468203 0x1c3e1cc81f88e1b 0x1c46189830d03f1 0x1a2a104c3950411) (w 0x9ea389c379044a 0xe3c34e871585b2 0xb4c12c85aa8e2f 0x7d41cc827a84b3)) (q (w 0x108c0d984448b57 0x7d4115827a8e33 0x122c253811e8e37 0x1c760b281a6894f) (w 0x10aa38fc1b3088d 0x9542f24721830e 0xa94381472384a6 0x1c9619d82068e07))) (q (q (w 0x1c7a393c28307d5 0x8341bc471f883e 0x9e411285b88e53 0x83c2e482fe8e57) (w 0x7d42108532841f 0x1cb616881f88b93 0x7e2397c0b501c1 0x81437947318842)) (q (w 0xcc13e473383ea 0x1cde14e83008e6b 0x3be1c480ef06d9 0x7c60f8853d082d) (w 0xdf21c4c2550d71 0x26c17e44178702 0x95c1f3453d857a 0x1a0614786808d73)))) (q (q (q (w 0x1afa39cc2bd05f9 0x95c268473b840a 0x1cf635c86c089a3 0x1b02268c4d104e5) (w 0x7cc22886bf044e 0x9541a0473f8526 0x1d060fd82ec8683 0x110a2e1c5c30871)) (q (w 0xe3c3944743872a 0x1d1e08e83ae8e8b 0x198a3a4c2cd0589 0x8b42e346638072) (w 0x13c429a474b86f2 0x1d3e15282e88e9b 0xf7a3a8c2a505cd 0xa942b147538706))) (q (q (w 0x18b41774755881e 0x132c0e44757863a 0x1d6616183368997 0x1d6e11b86d70965) (w 0xde2314c15b0c51 0xa34192475d871e 0x1d860c384448ebf 0x6840d2809702e1)) (q (w 0x11dc23986c88ec7 0x16ce1c185b28d93 0x19a6239840f0cd1 0x11cc1c581b10871) (w 0xe2e05f831e8363 0x1d9600b80770015 0x9b22b3c3d30acd 0xf2c35447678c56))))))) (q (q (q (q (q (q (w 0xdcc1f2814a8d53 0x1da60a9814886e7 0xa02343c68707d1 0xa5413e476b80a6) (w 0x15b61e5856c8edb 0x5323b7c2cd0581 0x11723b8c4d30206 0xa5434f47738746)) (q (w 0x1dde09381468eeb 0x1a7a3bcc44f024d 0x3dc1bd477b84ae 0x1dfe02d827e8efb) (w 0x1c0a363c2cd0d8d 0x1c0a320c1ff0c82 0xb9a325c2a50c96 0xdba316c3230c5a))) (q (q (w 0x16fe1c184390b7e 0x51a3c0c1110205 0x3b40a6478381ee 0x1bfe28586fe8f0b) (w 0xfd238ac7150885 0x5f40b742e385c6 0xbe43b282fe8f0f 0x3940a986568f13)) (q (w 0x1e361f281488f17 0xbfa25dc0990975 0x1d4005478f8e92 0x1e4e19a83308f23) (w 0xbec13f47958036 0x1e5e15d86a685f7 0x19fa123c247066d 0x3f40d2479981f6)))) (q (q (q (w 0x83401d87708f37 0x9f23cec27f04fa 0x17762ee827304ae 0xdfa0e3c627038d) (w 0x1e3c1804627841a 0x1e860ad83f88f3f 0x6323d1c67307f1 0xbec24c47a582b6)) (q (w 0x173217dc20d0d6a 0xbfa178c2cd05e2 0x6da24cc22d044e 0x1e9e22380af02fe) (w 0x1a8a235c46b0e41 0x1a8e18082fd002a 0xdfa3d4c3030df5 0x3823d5c013002a))) (q (q (w 0x2923d6c0c300ee 0x3823d7c0050012 0x2743c847b18cee 0x9fa3d9c1a50342) (w 0x1ed614986c1044e 0x8623dbc38f06f5 0x95412447b98526 0x1ef611382188f77)) (q (w 0x5323dfc2250431 0xd6c22447c183ae 0x10402186708f87 0x10e1b083f68083) (w 0xf7a3e2c39907cd 0xc25a47c78512 0x133c1354003823e 0x4940278148823f))))) (q (q (q (q (w 0x51c01886e6896b 0x114c0b744cf8292 0x49400546e783b2 0xca416782c48f93) (w 0x8dc2f9869a8653 0x3aa2f9c47908e6 0x96c1e447cb8242 0x16123e6c3e907da)) (q (w 0x30407047cf88aa 0x1f4e11b85848fa3 0x12da3eac04f096d 0x54c0a3814b0246) (w 0x1f5e2298572896f 0x15ca3ecc0c50015 0x159407f81ed0c3e 0x5a41b347db81fa))) (q (q (w 0x15943ea837f034e 0x11542b947dd83da 0x1f8637e82148fbf 0x160a3f1c40f0b15) (w 0x51a3f2c58703fe 0xdfa3f3c113021e 0x1f843ee47e983f6 0x170427d47eb8b0e)) (q (w 0x1fbe16782c08fdb 0x5123f8c3c10f15 0x5320a2c113021e 0x1540a547f381f6) (w 0x1fde18881bc8feb 0x85c2cd830b0bb9 0x177618082fd044a 0x16342ee85bf0b11)))) (q (q (q (w 0x11cc2c380eb0366 0x43c07681a908ee 0xc040fd82fd0606 0x1e40d380fd00f6) (w 0x3a43fb45bf8142 0x1e40d3810f0b7e 0x284005807b05fa 0x177607e86a28b7f)) (q (w 0x1b0a2dfc0dd0b7d 0x112c2c787f9846e 0xd6c1ab82630762 0xb14298847908e6) (w 0x1c123fdc585059a 0x7d411182c50896 0x1fec17f821703e6 0xe400485810ae6))) (q (q (w 0x1a9c2df80c7005a 0x6ea382c0a101fa 0x55c07481bd0bd6 0x133c1ad829505fa) (w 0x3f438284d90b5a 0xc401c80370012 0x53408780a10b7e 0x16fe2df8031006e)) (q (w 0xd74221846504f5 0xbfc10b87070932 0xe7a2f5c1bd0fee 0x8c1f647058932) (w 0x1fee1b3837a8fef 0x1e0a3fec36106e1 0x6f40728113024e 0x1e0e07e81a702f2)))))) (q (q (q (q (q (w 0x18ac3ffc23704d5 0xa241c184390a7e 0x50438287f70b12 0x1f42c281a7021e) (w 0x1e0c35185870576 0xc0c18583110b1a 0x6a423c847708e6 0x16c2c0804f0092)) (q (w 0xdba351c0a10baa 0xc7c1c184fb0a16 0xd743fb83390b12 0x1c1605f847908ee) (w 0x1c142c681b30bd5 0x161c10b87070932 0x3b408780fd0282 0x1f40fd8585034e))) (q (q (w 0x14f414e82bb0562 0x15cc35182fd05fe 0x175402d804f0016 0x69a2dfc0a10b7e) (w 0x1a8e0de80fb02f2 0x1c16089810f0fe9 0x1407d80550cfd 0x1a3c07045bf8b7e)) (q (w 0x7b42b2468f809e 0x49a400c5730feb 0x7a401c14b009e 0x8dc133401f8122) (w 0x20162df88008123 0x6dc0bc817f03b1 0x6c3c74807828a 0x324229814d0d6e)))) (q (q (q (w 0x5fc2f546b781c2 0x76415882bd0576 0x43c07e81430bba 0x17ae0038165034e) (w 0x38216bc2d705f9 0x202604f878f80aa 0x2c04c81d305ad 0xb5e40281251012)) (q (w 0xc44405c0af036d 0x2014227842b0372 0xa241d986e4901b 0x16142c78589046e) (w 0x85c34e847908e6 0xbfc1c0849903f6 0x60c31283110886 0x7ec36f84fa8933))) (q (q (w 0x12640dc46df863a 0x201422a844f101a 0x50c0d3805b0132 0xac403e809901c2) (w 0x202400582d7057a 0x69a16bc805024a 0x75c16b449981f6 0x175440342d7900a)) (q (w 0x1872372c0c5009e 0x5fc0ec80db0d6e 0x1f540a281b702f2 0x51640282d70dca) (w 0x51400580550fe5 0x51640282d70dca 0x6e230ec5dd0e39 0x16c17e861d0622))))) (q (q (q (q (w 0x26440280c101c2 0x17ac0db461d828a 0x1f40ec817f0fce 0x264070805b0c3a) (w 0x201416b81450182 0x17ae0e981a6828b 0x11e423b86d704dd 0x1ade229879e8c3b)) (q (w 0xc2423c84730ea9 0x76403a86e68daf 0x1d5602a814c8dcb 0x52a3cfc2890b11) (w 0x1fea3f9c7ab01fe 0x5c0a547fb88a6 0x1a92402c7910022 0x201e2228447045a))) (q (q (w 0x10ac16a81f50d55 0x200c3f346ab900e 0x1f9e089810f01ca 0x1826173860904cd) (w 0xe460fa80230721 0xc82401c02306b9 0x14241b54809846e 0xb8e171836a901b)) (q (w 0xb143798007042d 0x11fc1d98556901f 0x45c11683a08aaf 0xe5c1bd48118882) (w 0x158e18485629027 0x7a240ac39503f1 0x1afa0f3c1e701d2 0x7a62dc821904aa)))) (q (q (q (w 0x17061b085c10a31 0x15fa40bc2a50ead 0xc242b748198612 0xe2e152838a9037) (w 0x2076002801b0f11 0x7240fc22b0741 0x7602a809d01f6 0x5f4202807d02e1)) (q (w 0x19660df8658880b 0xdbc28386730085 0x38402d858103fe 0x196436680790b16) (w 0x56407680fd0b0e 0x103423b81a3034a 0x20860ce814c8cb3 0x27404b800b0246))) (q (q (w 0x200c11586a49047 0x9fc2c046a586ba 0x153c282836f03fe 0x1a9419c835908be) (w 0x106c20e858f03be 0xe04206847708e6 0x10aa412c58701da 0x209e22382d908ca)) (q (w 0x1e36115878d0739 0x20943c6882706b9 0x208c0d080fd0f7a 0x2c06f80eb0246) (w 0xe0432c809d012e 0x19662c184470892 0x153c282836106d9 0x161c352833908be))))))))) (q (q (q (q (q (q (q (q (w 0x6840ef80ed01fa 0x5f4212858b0b1e 0x11cc32c871f0846 0xe04223840d08ee) (w 0x15543d946598892 0x112432c80f50736 0x2c25b85548cb3 0x3ac411c097013a)) (q (w 0x2a412c1b50366 0x89c117801d0d1e 0x38403c84b7073a 0x6cc0758825034e) (w 0xe64261422f836a 0x8dc1ae85890b0a 0x9b413782830512 0xd841b5850d09c2))) (q (q (w 0x7fc0b4858b0702 0x16c06f8581034e 0x161c11780490faa 0x19642c1847908ee) (w 0x37c10a87dc845f 0x155433f805500b6 0x6fc117838f072a 0xdec1fe8366845f)) (q (w 0xd7411b85fc87fb 0x2fc23284210646 0x11e40df858508ae 0xecc2ef85888d1f) (w 0x163c0ef845d0762 0x13f42a7868f089a 0x11cc1fa85350cce 0x1b221fac58b081a)))) (q (q (q (w 0x53c0a985890766 0x16c06e82468a6b 0xa0c29a814b009e 0x9ec0ef835d03ee) (w 0x1614226858f0e2a 0xd841fa829d054a 0xff42c3858b081a 0x7d435843f58886)) (q (w 0x1c5413d835d07fb 0xa9436984b28a6b 0x160a2efc36108f2 0x208c0d343f587ea) (w 0x8bc22183f50802 0x19640da81b301d6 0x17f4118869e845f 0xecc2f986c30b02))) (q (q (w 0x11442c280bf067e 0x77c23c8473083a 0x8643c980e087eb 0x14d40fa805b08ae) (w 0x6fc2c483f504f6 0x1243b3427b8b1e 0x11740a481ff0a9e 0xa541d881330b02)) (q (w 0x54c1f683e90506 0x11cc2c781df04f6 0x161c2c1847908ee 0x177c2fe427b881a) (w 0x162c1ae85850506 0x106c2328421089a 0x160c206843d04f6 0xcc42c043f58b0e))))) (q (q (q (q (w 0xc8c11882370803 0xa941b6850d09fa 0x16142c58361017e 0x11e423b844d0896) (w 0x8ac14a839c8a6b 0xb722f9c05b04fe 0x48c005807b00da 0x1a94024878d01c2)) (q (w 0x11dc141835904da 0xa940f8466788f2 0x16140bb8045063e 0x2d419680d701b2) (w 0xfac3cf40458672 0x384024814104da 0x117c23083b1008a 0x1834333835d0672))) (q (q (w 0x141c25284e109fa 0x7fc1b7850f0a1a 0x163c0ef85f30b02 0x110c1c087bd0a6a) (w 0x11e423b847307ea 0x161c076858d0b06 0x3f40cd80fb008b 0x6d40d980eb045e)) (q (w 0xc14183858d0cb2 0x1fd418185830612 0x55c34c821681af 0x5c416280e903ea) (w 0xdc26784090652 0x1f5400585d5018e 0x1f407a80fd01f6 0xbfc17e81a3034a)))) (q (q (q (w 0xc0c06b80a10b7e 0x68206bc7f5037e 0x89c2e5417782fa 0x1b641b641f185f2) (w 0xca60198146845f 0x7dc1a583c708d9 0x117e029879c865b 0xfea194c3290295)) (q (w 0x16fe152874f0e9a 0x17ce08a81110295 0x199e092866b01c1 0x9fa335c61f0ba9) (w 0x1ed2347c7bd0f1a 0x75c33346a583e6 0x16c22b866b0ee2 0xabc344813908da))) (q (q (w 0x6ec2cd82d102ae 0x16c14a828d06b2 0x7cc12485ac8ccf 0x1b261cd87cc8d63) (w 0x38232dc0970cb5 0x1b663e8800b018a 0x8dc1b087ed0645 0xbba3a6c47908ee)) (q (w 0xd8415283710c76 0x1b1a31dc47908ee 0xb6423546c785e6 0x1aa623f86a888d7) (w 0x1332149c2930f89 0x11fc34d44cd88fa 0x1d3e1a8874e8d37 0x12ca24cc0a30931)))))) (q (q (q (q (q (w 0x8a438344b386a6 0x1c0e1a987028e0f 0x4023b3c3cf0f8d 0x1422f4101800e) (w 0x1b2607286c888bf 0x1a0a15ac47d0569 0x7cc2eb468388fe 0x192e1a9864a8baf)) (q (w 0x1d5a316c3510c59 0xf54320475786a2 0x155e1e585568c83 0x18222e0c3d10b81) (w 0xd5436d460986aa 0x1d461a887508db7 0x1ada189c3130e65 0xd4c17546b788aa))) (q (q (w 0x19061aa864085d7 0x1992399c3550eb5 0xd4440b475b80b6 0x1ba61aa86e88f1b) (w 0xf1a347c4d30d1d 0x3ec38543c78266 0x1d4420785468f27 0x134100826c8a8f)) (q (w 0x19fa100c47908ee 0xdd43c0479d81fe 0x4cc093479f8036 0x1a7c0a4803b0f6b) (w 0xca43da47c780b6 0x1ba42c147b5828e 0x68c22581450b16 0x1f463fa80d708ee)))) (q (q (q (w 0x1f443f6c44d0b09 0x1fd4005809702be 0x14d42c147d18b02 0x52401b85d50436) (w 0x161c07d80ed009e 0xec43e887f501fa 0x161c1f683810f8e 0xf0407a80eb01fa)) (q (w 0xa0c1f587b501f6 0x62210dc1bf0fea 0xe7c043843b03ce 0x7dc2f6819b033a) (w 0xf2407580e103e6 0x13c0a48133006e 0x1ed407a80fd0012 0xe7c0d981a2810f))) (q (q (w 0xf2407581f302be 0x1e24022865883cf 0x85c21783250592 0x3d407e839f03f2) (w 0x1fd407d800b012e 0xd8411784cc8593 0xce4366858b03be 0xe64401858d037a)) (q (w 0xf0c16481f5045a 0x2c04b81e701d2 0x3ec2c38287010e 0x160407680fd01ea) (w 0xfac1c087c70f6a 0xa0c3fa847707da 0x21e10d858f037e 0x10d20f3c0970415))))) (q (q (q (q (w 0x8dc320420b8fc6 0x86e024805b0b02 0x1604117c4e10965 0x1ef41b6875b0a1a) (w 0x161c16f84770702 0x1c1b083e90b0a 0x161c0a580ed0012 0x102c03d80e08593)) (q (w 0x6f41f4843d0a6b 0x1e2604b86cd02d2 0x1e242c586110591 0x49c1b180e90266) (w 0x52c0a480fd01ea 0x2400381bf010e 0xfa2164c7f5012e 0xdac07683810f6a))) (q (q (w 0x13742a2836106e2 0x21c024847704da 0xb2402d858103fe 0x1fda3c4c479037e) (w 0x60c0de841d087a 0x1b340b4840b0fce 0xb9c14e87890b16 0x7fc13684dd09da)) (q (w 0x11e423b858706c6 0x12404387f501ae 0x6fc164805b0b02 0x5a41b386fc8f13) (w 0x3f43ee81a7042a 0xb7c164805b0f12 0xb263fa8097000e 0x3f4070805b0d4d)))) (q (q (q (w 0x68c3d9807d00f2 0x25c1648583028a 0xb263fa80070012 0x16141c0844d0f99) (w 0x137c28584b306de 0x38404582ed09de 0x35c23c847703fe 0x3f42c380ed010e)) (q (w 0xdc2ea85830246 0x5240a580fb0016 0x21e16487d50fea 0x1e2634f87b90661) (w 0x17543c480870b01 0x3ec00580370076 0x1f540a5814901fa 0x1a9a043c7f50592))) (q (q (w 0x5140d1800b00fa 0x1ee614e86a68593 0xbfa3e3c0df0349 0x3f440347d1842e) (w 0x1f743e3814a8fbb 0x107c09180ea8f8f 0x3d407d87dd0016 0x1b343ea814b0292)) (q (w 0x3ac0a2827a8fc7 0x10f420d81b50366 0x66c07d80fd087e 0x9ee3fa80870fc6) (w 0x1f5404b8169034d 0x102a40bc14b100f 0xb9c1b8829d06be 0x9b426e84ed0a8a))))))) (q (q (q (q (q (q (w 0x16c2c081ff0512 0x35c23c84770092 0xd8c29a800a9047 0x9ec41181490246) (w 0x160c07581970336 0x1f8c0a281b3036a 0x3ec07680870b12 0x1fd440b80fd0b0e)) (q (w 0x3ac091800a84f7 0x1ff229ac16102d2 0x7fc13684dd0a8a 0x3f40a285870b06) (w 0x11dc0d381a301da 0x1f5404b804908f2 0x16c2c082890fea 0x163c1d983aa8fc7))) (q (q (w 0x161426d844d0a2a 0x7fc1b0821b04da 0x12406b847908ee 0x1ff602d85810512) (w 0x51c08c83670fd6 0x1f1c0a281970b06 0x1fd404b805500b6 0x162413d858b0fc6)) (q (w 0x16123e3c7d5010e 0x177422685830bbe 0x3f40cb85870d56 0x16c2c08289012e) (w 0x1f8c03e87f502be 0x17763ea85890b16 0xd9c1bd87fd0b0d 0x4640a2843d0b06)))) (q (q (q (w 0x1fd40af81470ec6 0x162413d858b0fc6 0x1f1c0df87d5010e 0x21c3e3840d0bba) (w 0xa943a645dd84f6 0x38405a85ff0b0a 0x161c0ff80fb01da 0x13ba2efc7f501fa)) (q (w 0x177c04582ed0d76 0x35c23c847703fe 0x161c076827b0b16 0x1fd42ee814b01fa) (w 0x175401b82c884f7 0x99413d85830142 0x52c07d80fd0292 0x86213dc7f50bba))) (q (q (w 0xb5c2efc75b0d62 0x17fc00580790346 0x3ec07e80e1006e 0xec24142d78fea) (w 0xb5c04b80a10016 0x3f40a4827b0b02 0x1fd42ee814b01f6 0xb5e3ee81a484f7)) (q (w 0x2743d987050d45 0x31c061800b01f6 0xdc00545dd8fea 0x3ec358c4cf0d57) (w 0x5140d181a500f2 0x52407d86aa8d77 0x1aae03c87d50296 0x16043bf86630661))))) (q (q (q (q (w 0x14141b781fb03fe 0x161c1c184390a7e 0x68c07687db0352 0x11dc23985dd034e) (w 0x160c355858d01ae 0x9ec04385890d76 0xdc26746638fea 0x27404b86b08d57)) (q (w 0x18fa331c7f50cc6 0x100231fc47908ee 0xe0c31f81fb03fe 0x3b407e803b0b0e) (w 0x1f54005814b0292 0x27405080970b06 0x16343fa80d70116 0x100613d80870b12))) (q (q (w 0x692358c66301c2 0x1ac402787f50f06 0x1aee0df827b0802 0x5d4054804100c1) (w 0x10c421c81b10126 0x138c26e849d0b5e 0x160c0ff826d0c86 0x11cc2c382c90706)) (q (w 0x1fd406b847908ee 0x10630785810512 0x18c02080fd0d75 0x1243ea8055009e) (w 0x163433184010d62 0x9ec04387f50b12 0xdec37e83a08083 0x21e0f380ea80c7)))) (q (q (q (w 0xa042d685d50431 0x194a054c03b006e 0x17fc2ea41b188ee 0xb24166804f058a) (w 0x3ec05086a705fe 0xe3c22241e781fa 0xe8607d800a84f7 0x66c0a644018f66)) (q (w 0x136401d860f0cc7 0x27435146b18d3e 0x21c20046a38fea 0x1bf63cc800a8d77) (w 0x6f414f842f0089 0x864074862d044a 0x51407e81570b06 0x68c0d38585021e))) (q (q (w 0x1bf400380790186 0x7ec118860f016a 0x16c3bf869f0cee 0x6fc144828b0b02) (w 0xf5c02087f501ae 0x11242c640458506 0x3b4112863f0706 0x160c25585870d1e)) (q (w 0x1754324814d0116 0x13640fd803b0c1e 0x16043bf869f0d62 0xa0c3fa80d70512) (w 0x116022804f000a 0x19e203cc2a50c59 0x5f40d1428b80b2 0x77c266417d888a)))))) (q (q (q (q (q (w 0xce41c585e0853f 0x11dc23985b28717 0x114020814f01ae 0x3ec04e819e8b67) (w 0x11dc23985b0833f 0x114020814f01ae 0x1fd40df86fc8b63 0xcfc34d45e18faa)) (q (w 0x1834063858503be 0x198c07045278a4e 0x10fc1fa46638fea 0xe2c3a7846d0116) (w 0x16142c7844b0b16 0x13d433180c70a4e 0x35c23c85250c0a 0x17840028139026a))) (q (q (w 0x3ac09787d50c92 0x10408987f50366 0x1d321c5c1450b06 0x120c152858103fe) (w 0x2d406380390b0a 0x161c2f080050cc6 0x3b40a285830c92 0x162c3ea812f029a)) (q (w 0x1fd40d980eb0896 0x163a1fac0410226 0x53c1fa85278d52 0xe2e1c58041008a) (w 0x18ac22685250a4d 0x7fc10d826d0b0a 0x53c06b847908ee 0x160402480450082)))) (q (q (q (w 0x160c1b387eb00b6 0xdfa10dc58b00b6 0x51410d43f58fc2 0x25c0d38169000e) (w 0xe2c0df80090cfe 0x112c293421b8fea 0x1e4315858b0a4a 0x53c06b82370966)) (q (w 0x149e0ff80450082 0x161429385df0b01 0x161c07080b50186 0x25c10d814101fa) (w 0x160c1c580070012 0x1043fa81450b1a 0xe2e04b87008437 0x149e20086770c1e))) (q (q (w 0x2842ea866709b1 0x16c00280a909a6 0x89422445e18a4e 0x8fc3e186bf0dc2) (w 0x2a42f084830d1e 0x160402d8527000a 0xb5a2f0c0410fea 0x1aa4045858f0836)) (q (w 0x13b4292858b05da 0x182426e862b054a 0x11e423b81ff0966 0x1040a787f501ae) (w 0xb5e11b804507ae 0x3ec35384050fb9 0x6fc05081a3034a 0x160a202c3d70fea))))) (q (q (q (q (w 0x1784132840505ae 0x191a16bc58506d2 0x145c08a84ed0e82 0xd7c1b383af0a6a) (w 0x11dc132823707ea 0x3f402080d708f2 0x101608c85830fea 0x160434f835b0cb1)) (q (w 0x13c324803b080a 0x1ecc045809d0142 0x161c07e879b0342 0xb5e3fa858505ae) (w 0x48c202c66f02ad 0x120c228864906ce 0x1406382430baa 0x106e2c0805b0a4e))) (q (q (w 0x11440ab80e70ec5 0xb5c0df813d025e 0x149e3fa804107ae 0xf7413383a506e1) (w 0x13bc29584df0a16 0x384076808b05da 0x11cc02780c7029a 0x53c06b847908ee)) (q (w 0xf760ff80450082 0x5042ff809701c1 0x10022f0c7b30016 0x161a2f0c5e1000e) (w 0x106c293864907ba 0x31c2ea858307ae 0x10416b85e1009e 0x86e10d858d0fea)))) (q (q (q (w 0xa7416bc2370645 0x16040ff85830602 0x161420080390662 0x38405a85dd0716) (w 0x13d428281b103f6 0x5041c183df0a4a 0x1e6c0d2858701da 0x1fd423c847708e6)) (q (w 0x10bc0228041029e 0x3f42c341b18436 0x16c40bc8383034e 0x6c40d48113037a) (w 0x86c21780410fea 0x44c27381bc8363 0x86c21783d70082 0x14d41b380628717))) (q (q (w 0x5c4203837a87bb 0x6fc1ee80e7022a 0xe2c0d083d70082 0x1f5410d842f029a) (w 0x1fd40d88097013a 0x7fc257852482e3 0x2a41c1858107be 0x11cc0a681710b0e)) (q (w 0x53c06b847908ee 0x86c04580450082 0x25c04e800b0faa 0x1fd40d880a10b06) (w 0x5c6205858a8153 0xdb414e83f306be 0x1494302850505d2 0x16cc1c1840d07be)))))))) (q (q (q (q (q (q (q (w 0x3b407e819d0b0e 0x11dc23985830152 0x1040a780d708f2 0x284045821b008a) (w 0x19d2022c7f50362 0x5e40d981a70d46 0x54c07587f50f66 0x104022858902aa)) (q (w 0xfd41f2869e8153 0x1dd42c441b186f6 0x2a4027814d0076 0x6fe3fa80fd008a) (w 0xf9411c82150c8d 0xec434a421b81fa 0xbb4277852d0756 0x11e423b81fb042a))) (q (q (w 0x160c022858901ae 0xeba11cc7f50baa 0x1614289838b846e 0xe0421c84510a7e) (w 0x11dc23982390c8e 0x6c41af811901ae 0x6cc2c681a90076 0x6fc10d85810116)) (q (w 0x54c0758179034e 0x53401b85d502aa 0x3f40548005009e 0x1fd402080450b12) (w 0x6c41b381610342 0x53401d80370baa 0x3ac0548005009e 0x3f42c4815302aa)))) (q (q (q (w 0x6fe02280410fea 0x86e1f382610d81 0x161410d82830965 0x13bc26f844b08a2) (w 0x18fc01e82ed0702 0x68c076813d0116 0x1b340b0800b0342 0x54c07580d708f2)) (q (w 0x16040ff804102aa 0x161c02285890f12 0x1fd42ea8583037e 0xeec226858e8437) (w 0x80407984b1093e 0x8dc1f385850506 0x4641d583af0762 0x3b40838381029a))) (q (q (w 0x142c296837106d6 0x11dc17684ef09be 0x5cc0f680d708f2 0x16240aa815301d6) (w 0x160c0ff8041008a 0x161c1b087f50baa 0x162c34280f3837e 0x16243c485810436)) (q (w 0x1fd42ea81bf008a 0x12cc141850083db 0xb042c281f503ee 0x137c205844b08a2) (w 0xbb407984ef0b16 0xd8c070808b012e 0x16040ff80d708f2 0x160c0df85870f12))))) (q (q (q (q (w 0x6cc0c181790baa 0x54c07587f503da 0x104022858902aa 0x91412986b883db) (w 0x18fc2c5838108a2 0x35c13281ff01e6 0x17542c180450b12 0xec0a680ed0116)) (q (w 0x161c0f680e10cee 0x1622079c7f5037e 0x12aa100c045052a 0x162c22582010e7e) (w 0x1142c487f50c76 0x1dfa10dc5850b06 0x90c10d81fb052a 0x53407680f30b02))) (q (q (w 0x38404586770076 0x161c3fa85d503da 0x3ce0228589037e 0x177c0f6c1450345) (w 0x2c33b815f0186 0x1fd42c0820109b2 0x5540a980eb037e 0x3cc02080450b12)) (q (w 0x60c1b1840a8403 0x1e210dc15f0d9a 0x86a03cc0d7046e 0x7fc03c858b00f6) (w 0xb2406185830b0a 0x6fc2c387f50016 0x16240aa815301d6 0x3cc05a8041008a)))) (q (q (q (w 0x18b203dc20104ca 0xd8c11b840b053a 0x7b40c1858303fe 0x1fd406b81610346) (w 0x54c07581bf0b0e 0x104022858902aa 0x79c0fa821681af 0x79e3fa82c7058a)) (q (w 0x160a03cc1ff00f1 0x162c0f380790d4e 0x31c0a6858501ae 0x161c03d8009006e) (w 0x99407980b5037e 0x1e607980db0402 0x50404b815f034d 0x3ac3fa80790faa))) (q (q (w 0x1142c4815502a6 0x3ec05440418082 0x1063fa8041000a 0x1160a584a904fd) (w 0x3aa03cc0fd00c5 0xb44215407b82ba 0x35e14485968153 0x129a079c2890d05)) (q (w 0x206c2b441298252 0x1a6c2dd86a8837f 0x806184874e83cf 0x86e11582290891) (w 0x68a11cc2a50db5 0x3f40d042618136 0x11f42a184cc8583 0xf76050879a8593)))))) (q (q (q (q (q (w 0x52c33f803b0361 0x3f41fa805b0c92 0x63a0d8c3670202 0x16c022418f82b6) (w 0x8e61b08238808b 0x1ba21f9c3610b39 0x1043d2441b87a2 0x2461e980908857)) (q (w 0x10b223cc0410ab1 0xa943d042d585aa 0x7fc1ea826c885b 0x121e0748486894f) (w 0x12ae23f82890a99 0x842257c4cb0641 0x17cc031421181fe 0x14b41d544b186f6))) (q (q (w 0x140602981488997 0x19fa282c7ab07e9 0x90c3b2452780b2 0x150e121827c8a6b) (w 0x1f322a6c0f71025 0x3aa2acc5e30266 0x16c60aa856982a6 0x1d6a2d9c0b50c1d)) (q (w 0x5343b880050036 0x11841d383208b77 0x11863688022874f 0x16da2ebc28d0bad) (w 0x4c3c045dd8082 0x18160dd835c8bc3 0x1fda20cc2cb0831 0x104349463b8732)))) (q (q (q (w 0x196623484428c7f 0xf6a331c25f03f1 0x1040e343db8766 0xfdc20c83fa838f) (w 0xfb41e1870e8833 0xca4402466787d6 0x19be07e879b0342 0x1dda33cc36107f5)) (q (w 0x1a1607a86838652 0x108c1ce822d088d 0x45c32246938e32 0x148629083bc8c8b) (w 0x1a8e0bd817f0341 0xdf2358c0f50ec5 0x3b40a546b983f6 0xfb2366c14f0092))) (q (q (w 0x4d42f146e98736 0x1640a6413b8276 0xf4c1e585948dfb 0x1ae607686b88e03) (w 0x161a128c03b04a1 0x1c162c085850966 0x1d8a387c0bf0b21 0xe3c224473f81f2)) (q (w 0x1d3600282168e83 0x112223cc15b08f1 0x3b43f446978d2e 0x1d9615082068ec7) (w 0x3aa3bbc3bf0d79 0x1c3c2ba4781825e 0x66c17b837e8e1f 0x8343a582fe8f07))))) (q (q (q (q (w 0x1bd429a85f68f33 0x1d2c2e3881f0d66 0x14d6031820d0e52 0x1cda2fbc0e70e7d) (w 0x83417f46f583f6 0x1cfe1c185c28e6f 0x20a3d0c20d0b99 0xdea041c01905ea)) (q (w 0xbea07cc0f9022a 0x2840f647a580a2 0x72602081c883db 0x7120e5c0410395) (w 0x1040f741c58082 0xd561aa84a683df 0x5f2048c3530121 0x104257417d8366))) (q (q (w 0x12be0fa863a894f 0x1ffa2adc0410ab5 0xf4c255463b86a2 0x17ee1e685fa8957) (w 0x20220c7c041031d 0x8a438d435386a6 0x151e23e85468453 0x3aa1a8c3510b7d)) (q (w 0x19cc36e45bf8266 0xce42a846dd89ee 0xd461b083508e37 0xd522bbc8190aed) (w 0x59400547b38512 0x168c1ea85948f87 0x101c0d045958b52 0xf3439f45a981fa)))) (q (q (q (w 0x3ec027866a8e7f 0x5140b281a50802 0x1ac20b2c0a103da 0x44429a41ed81ce) (w 0x44639486270f32 0x7e214fc33f053d 0xd161a283470722 0x5221a3c3d30b25)) (q (w 0x3d419445358076 0x1ac60b482608cd7 0x1c2a30cc09b0c31 0x16023ccc1a700fa) (w 0x175216bc58505ae 0x112c16a47c7809e 0xb343e842d58816 0x161a3e8c2c503ea))) (q (q (w 0xec39a47dd87a2 0x19e615286788e6b 0x1f862c385c10b15 0x7e23e8c7d10d4d) (w 0x55433547e38a46 0x7cc12b82728cd7 0x1f8a139c6bf04f2 0x51a3f5c1f7051e)) (q (w 0x180a3fac15501ea 0x1f942c0460380fa 0x1ffe35f85908ffb 0x120a1a3c3d1068d) (w 0x982018c0390062 0xa9c3b2403985aa 0x1d9618182fc85ab 0x69c402c01b0cc9))))))) (q (q (q (q (q (w 0x1e3e04e878e9013 0x149a409c23d0649 0xd9c1bf452781f6 0x20662fc835c902f) (w 0xa340dd82af0b35 0xaec3e3800a8b37 0x206e05085ff0d4e 0x1a7a411c4650885)) (q (w 0x1e5a1a0c2fd0682 0x119c36047978136 0x3f41fa482584be 0x10241ba81a6904f) (w 0x1e6a414c2fd05fe 0x1e0c22348119022 0x1e623c1c6b30222 0x19142fb482b81fa))) (q (q (w 0x2403982468bef 0x20b62e2818e848f 0x11a102c2050bf1 0x400f402d805a) (w 0x7e04c87388003 0xabc223816d0815 0x1c8c34f416d883a 0x1bcc11388228e73)) (q (w 0x20c61c78712905f 0x1352086c10d0d91 0x1b2618886c5055e 0xe3c21281b70891) (w 0x186a419c69d0c36 0x4943b8461b86ce 0x15e02b80e0906b 0x1634020847d05d5)))) (q (q (q (w 0x15cc2c285810b1e 0xa74229844b0672 0x1e7c2aa483785fa 0x20dc34e84431052) (w 0xffc0658005042e 0x1c2417e82ff057a 0xffe229844b01b6 0x2a350c6a10ac9)) (q (w 0xbfc07082bd002a 0x20a61ff866d05fa 0x36212ac2550489 0x464252803d007e) (w 0x8dc1a984a709fe 0x16042c780bf03be 0x112c19c85730b0a 0x20a41ff825508a6))) (q (q (w 0xfe414804f016e 0x4600a801105fd 0x163c1d9847f0ff1 0x2dc2c485850b02) (w 0xbfc0088216802b 0x242008c0a10baa 0x8dc31584f50de2 0xd5c01f40d9816e)) (q (w 0xffe05b8502807f 0x2dc05f81df094d 0xd4a281c237094f 0x144c27a82370382) (w 0x144e04f87908383 0x1642378c3d30b01 0x11fc2c447f987a6 0x177605b85dc9053))))) (q (q (q (w 0x162241bc23708e9 0x13942b246378c6e 0xbfa41cc0b70d42 0x4405080cb0e9a) (w 0x32e317858e8023 0xbf417f829d0dbd 0x43c1be462f816e 0xdf6414858e821f)) (q (w 0xb4e16782d30b95 0xae22dbc0b70b6d 0x47c18e42b9816e 0x68a08fc0b7046e) (w 0xb4c40741a38d8e 0x1662169c03f0b96 0x26c00545cb87a6 0xb9a24cc1a70932))) (q (q (w 0x2dc19042e7816e 0xc7e05b831e8643 0xbb218ec0b70639 0x2dc17742ed816e) (w 0xba605b82e885df 0x9aa191c0b70645 0x2dc136426b816e 0x99e05b826684db)) (q (w 0xad2137c0b704dd 0x2dc27242b5816e 0x157e05b855e89cb 0x157223dc0b708f5) (w 0x2dc294455d816e 0x158605b85608a53 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10330573039829757911047),(1,2140020494574620327942),(8,4665494015986939910300881240121490),(10,1135039062124118075),(14,108863933186183),(15,133605160050835),(17,16174973137),(22,11543994509),(24,8486466158036507517062),(28,5030639288877022623496438497558675),(31,1094496220117393614),(32,516155),(33,1666395641519857714),(34,1117020814652858544),(43,113809789468807),(49,9150666051479267508390),(52,130869245464505973024653331),(60,9150666051479267631272),(61,842273747646120104),(65,119310837670039),(67,828762948294213779),(72,1504252308690165830),(84,1135041812513841332),(87,136905573990569),(88,133056142303399),(91,95),(101,16913465473),(107,1089984367172657233),(108,124829560836974808341807183),(113,220455571390504),(119,108203325463027739284398121),(121,309520072839573508968824930383),(124,1040455771018895529),(128,1089998115900416135),(134,1135044011469643943),(135,1044962120432033961),(136,74962330121229603585056975),(143,33248854650184516298727438),(148,2250764014361141116938),(157,1121528813870096557),(162,14429921343),(178,118210050842687),(182,5050921698480637400433887798542482),(184,1099002567986659442),(187,1103483076057931942),(190,1121523862846480534),(199,11437499272096421175318),(207,101167352135815),(209,8043757813267330162866),(216,8929309626193575100599),(220,16644513974),(221,14228791503),(223,1117010367546597430),(224,1022571721894674610489043427387),(226,1414163272303001642),(227,18136064262251954405949466),(228,1414163272302936090),(229,1414162721943142426),(243,4612194975768184848432),(244,569519219266552935536223912070),(246,1089973376754573481),(247,26105864246),(248,8597218685024632193230),(256,12618117945200271351830),(258,1139532216189706439),(259,3099395317538511470598),(260,1121523315976626377),(261,113647955844436297746415672),(263,972895730972352647),(264,127008761307271),(269,136903225057464),(276,1135044011537080521),(279,15827770336038032638031),(281,27506161805062804009533446),(284,34760454700609265621196879),(291,66499000698578074529357971),(293,15435980899),(295,100949364644907249755070534),(296,130305953980587),(298,121510666289355),(300,14832836817),(304,968375087236792467),(307,12322920481182758551622),(308,134154915610744),(309,12322920481182758551566),(310,12322920481182758518798),(311,12322920480632667160590),(313,74962293182698311858643142),(317,1121530463808970936),(325,114363102060679),(329,1121528814205788361),(335,14020088512500852285499),(341,13960298574),(346,37783396492997435614281784),(348,38689684925745548692537370),(352,127005942538418),(356,309521584070634995852744572988),(361,69521389070625237620080840),(362,34759827421229969580310534),(363,12766128796981783052314),(368,113810661916807),(369,287236849790274271574143680582),(370,213856219643910),(371,1540279456911474758),(372,1540279456911474710),(373,4722780864068645937214),(374,1540279456911376406),(375,1540278906820018198),(376,977399330801049742),(381,1040449725315334286),(393,9187568539678377894089),(398,1558296054712647754),(399,1558296054712647706),(400,1558296054712582170),(401,1558295504352788506),(402,16711885004),(404,11812520075),(406,9335151511561802580140),(408,13893189830),(409,136903627784342),(416,66801121495536387415933078),(418,1135039612752470235),(419,15436726383),(424,34760417753075723381653526),(425,1558296054712623130),(426,12322888959833724805134),(441,8892380109250009637006),(443,138554371711148),(446,16913399937),(452,121510599155912),(453,13355938159206903439402),(454,7302553858654636839461814853500998),(456,138554640228553),(464,100616522317962),(467,63145347830456799898220095703066435610),(483,131957301805227),(493,111225898334040836929290288),(494,127008022921399),(505,1035947768780972122),(506,8523413693231168536710),(510,131955691233486),(511,190773858254910),(512,101167351873674),(514,75264487748621817729130668),(523,127006881923177),(524,921139219441970303187357696050),(525,34760602274561305340469327),(533,11437499272096421175334),(534,111829918476942290041921591),(559,968388282986971275),(560,1121529914053157073),(565,134706416558269),(568,7505387856700236711194163241508891),(570,1630371792168960074),(572,316947410733078338533331492890),(573,237503102435390),(577,8486466158039661658246),(578,1121528813870252208),(579,16644513965),(580,3088719),(581,213308745809960),(582,224853617901608),(583,13872528070710125060152),(584,1914090322020352042),(585,1135039612819579088),(586,2810167),(587,3547451),(588,968374537145335946),(590,3547409),(591,216057524879400),(592,3514649),(593,3547417),(594,3547421),(595,4612100399625851592746),(596,136355079839911),(597,4612194976867629383728),(598,3099395317540793450536),(599,136905372541104),(600,9150666051479267491982),(601,12322888962033217830991),(602,12550799499),(603,132502762340498),(605,120410952851598),(608,3547447),(609,14832853192),(610,113811735658643),(611,101717040857265),(613,1914090322020548650),(614,14020088512500852293692),(615,96768433021074),(616,76171477306276165937881288),(617,11409891470),(618,9187514494833246453960),(619,224306009833544),(620,114363102093451),(623,3481935),(624,3514703),(626,38689684790618316605898774),(627,131953543487656),(628,12654745688531666354198),(630,3449175),(632,3514711),(634,3383643),(635,3416411),(638,3514715),(640,113811266027659),(641,4612100399626187137066),(642,8523413693231168536719),(644,2941263),(645,3481959),(649,118209513709706),(650,3416427),(652,1909596618132013118),(656,37480832969660159670714408),(657,76473708761179823231574216),(659,932347389729128583),(660,228707009413182),(661,3481969),(662,3481963),(663,136903694131305),(664,14564384972),(665,9187577558973267247304),(666,111612242542731),(667,9799065678),(670,1094493471136735379),(672,15348267596606889328728),(673,986402681496125579),(674,3449191),(675,309521584070549424160954171448),(677,36573880323514957748928556),(678,136904701657257),(680,14765719633),(681,113809789468811),(682,1121528263107461259),(683,4612194982366194303038),(684,76171514199765414411894955),(685,38689684934735153613586458),(686,230906032668734),(687,38690090835177763229851698),(688,235304079179838),(689,38690090862203210962714679),(691,113261912383542),(692,132503232192680),(694,131953610055734),(699,1117010367815032890),(714,131956832059503),(717,1094492920978464918),(724,1094501718279258295),(725,9298280542513911234761),(726,113813011112078),(727,3449209),(728,16174710961),(729,13892763675),(730,118761685926023),(731,227057741971518),(732,8486466158589753508040),(733,8486484172436829192334),(734,132505044336775),(735,130304208887976),(736,38689869442727530151264294),(737,316949224121852815167011143736),(738,3088695),(739,9150666051479267770566),(740,9335174029561080512725),(741,138552290541679),(742,977397681265098894),(743,9187577558973267239112),(744,3023183),(745,16108011631),(746,118209782169742),(747,1035948325181448397),(748,132506722082992),(749,118211527385238),(750,227057741971515),(751,69521278372141444151459974),(752,1049465169229701263),(753,1121528814205984944),(754,136903963369680),(755,127558852821175),(756,1017879494000427062),(757,842273747109200022),(758,15906570445),(759,3449143),(760,3416379),(761,15637749902),(762,121510733422799),(763,8929264587446643253417),(764,16980353224),(765,13208413754460270772294),(766,14228791374),(767,14698111110),(768,3383607),(769,116010826260627),(770,120960776306895),(771,3088727),(772,272373408220917990300324544582),(773,127005875388566),(774,3416445),(775,13892796566),(776,120406590734470),(777,13892976810),(778,213310893555784),(779,111230030418222497080672304),(780,986407080079843475),(781,1121529363626131625),(782,227808473316528056540720521230),(783,12550627462),(784,10335993995),(785,12550586507),(786,1171534),(787,1040455773166624934),(788,34758831188952051053969430),(789,3383631),(790,27506309415048039130251290),(791,4381532833944430458716821853388814),(792,9335174032310597918936),(793,1139547611097399480),(794,1139547611231748312),(795,16644964481),(796,132506654916777),(797,100949364631393152405200910),(798,12654961887705280593958),(799,11585073225236054728730),(800,284757342233196325944452268046),(801,569517103203079228235150704654),(802,1040455771153162409),(803,127558852591799),(804,127005875323022),(805,284757342233196325944452268058),(806,102815478431883),(807,133055537406035),(808,12550070355),(809,108203325476542386792874022),(810,972895731307430035),(811,9150670557827942449320),(812,9335174027911947329752),(813,102816686727315),(814,113643749973274493660627000),(815,1040445877024571527),(816,3449203),(817,130306960687304),(818,981898531508961418),(819,9187564032779745624237),(820,309521584070553927758970847288),(821,132503433453707),(822,14429642890),(823,127005942538416),(824,1918659564040838266886),(825,3416435),(826,100615448510598),(827,12282159242),(828,13651108585133172252722),(829,13651153631026661179442),(830,102266461053066),(831,102265722617994),(832,132505379938511),(833,102266393952422),(834,837770147817423017),(835,1085495065357688974),(836,12684992654),(837,8560329705974331457736),(838,111229772163807114817273936),(839,70428415458710186940809350),(840,102265722724494),(841,626472924366146514227314466984),(842,1085497268072218825),(843,886440331730425450147913416774),(844,132505916866767),(845,1711436585461579836),(846,1121530463808970968),(847,13960339658),(848,16644489273),(849,103916131229862),(850,1135039611141693582),(851,8486470663288824971398),(852,1657393389933035568),(853,96767426314379),(854,1044953869195321459),(855,968387733030002838),(856,1094492919300546707),(857,1040450275608510671),(858,1040449725315760270),(859,968382784086392978),(860,127558851551271),(861,828762948294213770),(862,1121528814205984976),(863,981899081869263046),(864,1135039612819472588),(865,38690238400127003888533563),(866,9187573055923462799573),(868,75264598474116210959696072),(869,127558852591655),(870,3288653839),(871,9298280541963484373200),(872,1121529914053157077),(873,1508769654561849426),(874,12322888963682015502343),(875,37783396492986990186717239),(876,102814404690054),(877,257522661627190393526674931791),(878,8458081755156015649684280656486482),(880,69521130771167260804972683),(881,569518312424587249826945130696),(882,56826413423925238221193367),(883,56826413423925238221193362),(884,1121528812326486185),(885,75264524642109967228846280),(886,3039579),(887,132506990542953),(888,1687663),(889,8929206035155875692742),(890,118207566995527),(891,1085494518957662409),(892,132506990485703),(893,118761685434439),(894,113810863341703),(895,1052321879881005027065485606982),(896,16107815023),(897,103367400792108542938767439),(898,12323460989012868259920),(899,1089990971021205705),(900,138553297944777),(901,8929061901822569136274),(902,136905572950073),(903,981897980947316763),(904,136903762043084),(905,8560329705974532849870),(906,9298280542513307295960),(907,76171514204273961841959128),(908,1139547610493149365),(909,14496276561),(910,842273746773524627),(911,1121529912375042229),(912,1135041812513849533),(913,136903627743435),(914,28110882955774698757111814),(915,132506990280785),(916,1044962122311327951),(917,8486479672687237652682),(918,134704336044232),(919,10067492891),(920,1139547611365736648),(921,31133234465861664156287055),(922,114363102224523),(923,1040450275608486038),(924,1121514518675579085),(925,8043748804420351656137),(926,1135039612819472587),(927,316949224232528776009641082936),(928,1121528813870317752),(929,1121530463137759433),(930,9187564043226314367183),(931,13355938159205762424843),(932,1089990971155439762),(933,9150666051479267909830),(935,12618090910408166268950),(936,12618090910408166268998),(937,911162559004888583535002779696),(938,11409866887),(939,27808651550416138681237526),(940,599229478014840648822615654546),(941,119860660584586),(942,1121528813870399686),(943,136903761993935),(944,1121523863249158325),(945,127008760193063),(946,118211594076249),(947,13577380161131920351280),(948,132502762373262),(949,113813011087499),(950,132505044336782),(951,981904030141407378),(952,1035927981263011974),(953,114852675792886373787598891),(954,16174932170),(955,9335174030110903369933),(956,139099765039242),(957,130306088231117),(958,127558852821161),(959,13960339654),(960,98967926169768),(961,40546362808845060489775204407403012247),(962,11409670183),(963,1103514961828012178),(964,8892366589103936454790),(965,1117025214578606253),(966,34760011924705551143452694),(967,12282183815),(968,98416425255046),(969,8929061901821495361671),(970,986402129056063623),(971,69521315270132644193656966),(972,8929174493463661822102),(973,127005942538390),(974,1040433778034557063),(975,128106460790951),(976,8523373161384681005198),(977,1878064824006098994),(978,1040449725315334283),(979,1121530462130905270),(980,118207567044679),(981,127008760782983),(982,120410684416142),(983,117659959222411),(984,100615649869962),(985,12322934004626561294350),(986,130304611582118),(987,1121528813870399654),(988,8486470661086043488339),(989,121510666264714),(990,1049465171377447046),(991,1035947225669755014),(992,102815478538382),(993,842273747645841542),(994,1121528814205796553),(995,118209782169739),(996,102815814008966),(997,102816418193576),(998,1135039612819210412),(999,1531994),(1000,599232500292500697545736077446),(1001,14630379595),(1002,1196175),(1003,1990714),(1004,102814740267142),(1005,127004801458239),(1006,1884271),(1007,1794106),(1008,73148498165471405511524390),(1009,76473708761179823500034248),(1010,126458199138375),(1011,12483764393),(1012,127008760971335),(1013,76473708761179823164465352),(1014,2072666),(1015,995415378779332754),(1016,1139547061341700269),(1017,127008761053319),(1018,132503433461929),(1019,132506722140336),(1020,119860592762970),(1021,127558852501670),(1022,126458200178759),(1023,8043717277023331893326),(1024,12483739711),(1025,132505916866772),(1026,8043712753078981705863),(1027,133602945056911),(1028,539804425791900911100079718535),(1029,9187577545776107536564),(1030,12359813982525927997510),(1031,4908912642396202648349303235002568),(1032,8855486621101919232150),(1033,1121516718302814411),(1034,1121524415823773900),(1035,133056410730662),(1036,139102718132424),(1037,8486488680436113793158),(1038,118761685573767),(1039,1117024664621293736),(1040,824257149509230734),(1041,1139547610493460696),(1042,1085497817895248080),(1043,8523413693231168675974),(1045,8929264579200306045078),(1046,13909362977973501091862),(1047,5132066197011603266104679483474121),(1048,75264524642109967430238414),(1049,75264524642109967363121334),(1050,8486344547101800751238),(1051,13356005721448121065551),(1052,74960116007471068712681494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158a28cc0b70a31 0x2dc2ad4563816e 0x1b0e05b86c28ab7 0x93a363c0b70da9) (w 0x2dc2ab424f816e 0x170605b85c08aaf 0x12aa164c0b70591 0x2dc1d344ab816e)) (q (w 0x11e605b8478874f 0x170a36ac0b70e7d 0x2dc36e45c3816e 0x1b7e05b87e08dbb) (w 0x196205bc0b705ad 0x95c37142d78732 0x1cfe14a83eb0b72 0x522169c4c305a5))) (q (q (w 0x13c4176474d8092 0xdac04a850d0fc3 0x11bc3fe85650b0e 0x98c09b802c9053) (w 0x13a4174402d87d6 0x160c2b2809508e6 0x11bc31e82e689d3 0x68e0d1840a8c7b)) (q (w 0x13a427781c30921 0x102c14e82e70c5a 0xec407581790366 0x1fdc1f381390226) (w 0xc0c23781a90882 0x70e01183110b06 0x464253c33f094d 0xdbc02480ed029a)))) (q (q (q (w 0x13bc26f850b04de 0x13a6237809505da 0x3ac333c1530ccd 0x13a42b281a302c2) (w 0x70c22283810736 0xc0c2c087fd046e 0x8c2c283110b06 0x1bf20e1c58706c6)) (q (w 0x19f43bf82190036 0x70c395873f0dc2 0x15cc0118311062e 0x64c35c82ec8387) (w 0x147428b84c109da 0x20c411b835f0752 0x159404a869f0b02 0xec41e180eb0366))) (q (q (w 0x1fdc39e81a90226 0x70c1c7827b0d7a 0x114c181847308de 0x11442c283110b06) (w 0x112c2c783250046 0xe3c39e869e8387 0xf0c0aa80ea888b 0x8c19287f707ce)) (q (w 0x70e0e1843b083e 0x11bc0ff880d04dd 0x70e0e1880289d3 0x145e0e1831506b9) (w 0xb74205806f0109 0x147626f84b280df 0x3b41b7822f0a19 0x13bc177808b034e))))) (q (q (q (q (w 0x1bc14e84090a3a 0xe04237871f06c6 0x161c0ff841d0886 0x1474277406f862a) (w 0x60416e829d05de 0x1bc2b281b7012a 0x7fc1418447015e 0x160c2c086d10b0e)) (q (w 0x1a64364841d0a2e 0x162c0e1831503ea 0x1bc228858480df 0x1074331406f8b16) (w 0xfba0c0c44307ce 0x16e42c041c3898e 0x8be25385030462 0x7a42dc80050f75))) (q (q (w 0xdbc024878483d3 0x13ec26f850b04de 0x4643fe823706a6 0x163c2b980bf045e) (w 0x8be2c0858708de 0x604367838103d2 0x1bc19c858b08a6 0xe6424941e98b0a)) (q (w 0x8ba0f4c06f03d2 0xf9c1c0858508a6 0xe242c583390e56 0xc9412f86bd062e) (w 0x5b20f4c1e900de 0x7c050845306c6 0xe3c39186af069e 0xfc18887090302)))) (q (q (q (w 0x1a7c03781e90b16 0x1bc0f4858b007e 0x3aa00fc06f06b2 0x12bc3e281130272) (w 0x110c224841f0532 0x7c26183170732 0x112c00fc06f0b16 0x4c081406f8b16)) (q (w 0x17840a440138292 0x84056416d828e 0x60c05440ad8356 0x6da0c0c69d0e82) (w 0x4343fd41ab8306 0xd9c419410d871e 0x8be14b877683d3 0x101212fc0a10681))) (q (q (w 0x111a1a0c12f06ce 0x19221a7c1b302ee 0xd0607e83290682 0x19520afc15f04c1) (w 0xe6439642618136 0x7b21f7c449088e 0x4e424244058226 0x13c3b444098d7a)) (q (w 0x131e3068528895f 0x55a28bc0090d55 0x18b408982310b7a 0x4840e881fb033e) (w 0x3ec37e814b0eb6 0x188c30780b50c3e 0x15cc0b285830b0a 0x1c920cfc05b0082)))))) (q (q (q (q (q (w 0xa4143804d0172 0x244137824f016e 0x13bc27584df09ee 0x99423b82ef0eae) (w 0xa60ff831b046e 0x25418381ef0c29 0x22c07080b50c5a 0xa0c055806083a3)) (q (w 0xb9c067830306ba 0x127427b84ed016e 0x9bc27184db09ba 0xcf419d81d10092) (w 0xc6c19c826508ee 0x7be227858e8157 0xa40ff82370155 0xa1418281d08157))) (q (q (w 0x13e402484ed05ce 0x2ac18e861d0e66 0xa60ff82370052 0x35430e805d04cd) (w 0xbbc04780a70466 0x13e425284df09da 0x11dc18f84ff09f6 0x99a02ec307060a)) (q (w 0x174381408f8aa2 0xa9418f84f909da 0x160c2c085870ffa 0x1043e0857280bb) (w 0x2d4006805d0fb6 0x362c2858b01ba 0xc8a02ec0410fad 0xc8a053c4db09ee)))) (q (q (q (w 0xa9401440ab8dda 0x1944014858481ab 0xa6020857308aa 0x163a0e8c0d50b01) (w 0x177c0e84233881e 0x93e2c282df0b0e 0xe041c783db0b11 0x11cc0a5837b029e)) (q (w 0x1d7c13e430588ee 0x16241d983ad0462 0xdd409e84430f9a 0x13bc295852d060a) (w 0x11dc33281fb05de 0x4642c78585054a 0x13f419f831c860f 0x178c2c443db8a36))) (q (q (w 0xf6c1d683b10766 0x16041fa8237027a 0x163c0ec8119060e 0x113c074817f0306) (w 0x11dc127854d036e 0x6e4020857305be 0x162c1b38585054a 0x1c045845308aa)) (q (w 0x37c03a80c10012 0xc1e0208573012e 0x55a1edc0410fbd 0x3ac2c6818704f6) (w 0x134c0a4824f0dae 0x73c344858b0b1e 0x240038453089e 0x1042b985850aca))))) (q (q (q (q (w 0x16041d980f2894b 0x1d043ad83810b12 0xbbc18181fb0892 0xcfc36e84eb05d2) (w 0x15340758189081a 0x93c2c786d70b1a 0xd9c22786510b16 0x12940ec84530242)) (q (w 0x37c18383db0b0a 0x25c03a806b0aca 0x11cc00380090182 0x22c020857308ee) (w 0x13ec295830480eb 0xd9c18e85870b1a 0xfc415280d50dae 0x114c2c54097846e))) (q (q (w 0x159419f809701e7 0x161402085730faa 0x643ad8581002e 0x15cc0f780750016) (w 0x115416f87af0082 0xd0204bc0410ae6 0x274005827d052a 0x163402e80df00ea)) (q (w 0xb7c41380970612 0x25c02e8367013a 0x120c0148580849f 0x27416f824f0b0e) (w 0xc72127c0df012e 0xa9411b84eb09ee 0xc16045874f067e 0x93c2c5858103de)))) (q (q (q (w 0x15cc02e84550b0a 0x1a3435643078082 0x163c19f86dd0766 0xd6c14a8589089e) (w 0x14ac183827d0506 0x1d3c15284ef09d6 0x11cc12784550b0a 0x1042b9808b08ee)) (q (w 0x93e02e858b01be 0xf640f081090251 0xecc34d86a9075a 0x9fc14182950b12) (w 0x7ec295852d0a9e 0xc743c684fb09ea 0x11cc227858f067e 0x1042b9808b08ee))) (q (q (w 0x25c04e800b004e 0x93c11880df00ea 0x9e02e858b054a 0x1c84181830904d1) (w 0x6742c781d9060a 0x161c1fa844f0336 0x160412280d503ee 0x187c16f831b004e)) (q (w 0x15cc02e83670b16 0x2c127803b0082 0x1f3c03a8097013a 0x15ca013c0410ae6) (w 0x81a03ac0410f9e 0x1843048093043a 0xcf419d83090402 0xc8c05e80cf0172))))))) (q (q (q (q (q (q (w 0x127427b84ed063a 0x9ac27184db09ba 0x18603a82a508ee 0x2f405c8093040d) (w 0xc74191874f0676 0x136c26e84f709da 0x1b742a04097854a 0xde419f840f0702)) (q (w 0x7ec22783670b1e 0x19042c3809704de 0xa14143835d0606 0x11dc23980610506) (w 0xa941f880410ae6 0x8dc03a406180ea 0x254100406180c2 0x2e607e837e812f))) (q (q (w 0x161a05ec1fb0ffa 0x994067c07503a2 0x42607f86d881ab 0x424094c7c101c1) (w 0x18402480d503a3 0x18601380410ae6 0x67c2b286d703dd 0x9c02085730612)) (q (w 0x160403a82a50636 0x994006406180c2 0x3603a831b05be 0x7ec144875d0b11) (w 0x8dc19f861d023e 0x744024805b0b02 0x11dc227858f06ce 0x1d401380410ae6)))) (q (q (q (w 0x187c40287c081ab 0x354067860f00b6 0x9c02085730c46 0x1d415283f10636) (w 0x1602030c0610b1a 0xc6c01481d51012 0x38430f80c500ea 0xa60208573004e)) (q (w 0x22615f808900fd 0x1042b9806101e5 0x2f411b861c80c3 0xce416f860f0b02) (w 0x1d42c582a500c2 0x384024805d06ce 0x103c24740bd804e 0x13e42768096823f))) (q (q (w 0x18419c8237063a 0x160403a82a50aca 0x162c01380bd0c1e 0x25c06a858c812f) (w 0x1d42c582a5019e 0x15cc22980270c1e 0xce400640278082 0x15cc013861f00c2)) (q (w 0x1592006c05d0082 0x7ec17780950052 0xd6432f858704fe 0x13b400685810a6e) (w 0x162c152831f09f2 0x2d4060861f00ba 0x1d40308339004e 0x1ada006c0410ae6))))) (q (q (q (q (w 0x342c1861f013e 0x9e02085730182 0x9c00d809f0251 0x342c1861f01ba) (w 0x160a013c0410ae6 0x1042b9800d02ca 0x3433685828053 0x1634350865c80bb)) (q (w 0x13e418183110b5e 0x163c19f831d0c5e 0xaf411b858b089e 0x38402487d50c4a) (w 0xf6c2c2847708e6 0xa40068583004e 0x18614e80410ae6 0xb3c1bc83e506b9))) (q (q (w 0xd9c16281570206 0x524344814d09a6 0xbdc09281d908a6 0x26406f805d05e6) (w 0x9c1ed8061013e 0x15cc014800d0b06 0xa0c24940618082 0xdd411b80d9011e)) (q (w 0x1acc17c858103f6 0x19a42a783030c56 0x9ec2c686a1099a 0x55c081833f030e) (w 0x134c2c5858f03d6 0x76c0a48689029a 0x4940ec8453089e 0x11dc04f80df00ba)))) (q (q (q (w 0x9c1ed8585028a 0x15cc014800d0b06 0x82a02ec0610082 0x1374229858f0b5e) (w 0x9bc2c686a1089e 0x7ec1818311046e 0xc0417e80490c4a 0x11cc030805d01c2)) (q (w 0x342c1802708ee 0x161401480410ae6 0x1224137405d87b6 0x163c2078237086a) (w 0x1634350844f0b16 0x7ec181831102d6 0xbf402487d50c4a 0x11dc23980e10602))) (q (q (w 0x15cc0068583004e 0xf6c2c280290082 0x2b4246406180ba 0x88419084d7019a) (w 0x10d40f183a50772 0x133422d82a30866 0x183436e853f07ee 0x180425084fd0ce6)) (q (w 0x103c0c884bf0972 0x55c13d858d0d42 0x40c0748173067e 0x1e1c0b7858f01da) (w 0x5240a684d30b16 0x5142398453089e 0x5641ed85850aca 0x37c04c809f0116)))))) (q (q (q (q (q (w 0x160c02e8513024a 0xa40208573001a 0x382014c061001b 0xa403e87d5001a) (w 0xae2006c02700ba 0xa941914027854a 0x1761b086da8053 0x3b42c282a50c79)) (q (w 0xbc161814d066e 0x4dc0238009009e 0xb41f582630702 0xc0c00f83f107ce) (w 0xa5c1888583062a 0xb61be80cb064a 0xbe11882370555 0x1ff2023c2970efd))) (q (q (w 0xb9c0fd80471062 0xfc41b383250606 0x7c1888583054a 0xc72023c0cb06fa) (w 0x11c27584f7005e 0x163c1928297067e 0x7c1888583054a 0xb0a017c0cb06fa)) (q (w 0x25431440478f5a 0x2c07680fb0aca 0x2d406380c30cfe 0x11542b981df066e) (w 0x54c35d882880c3 0xfac1c084410736 0x18412b82410e7a 0xc0c1f88049008e)))) (q (q (q (w 0x130c1888583062a 0xa5c18b802f0b0a 0x163c2c38361064a 0x11e065837d003e) (w 0x8c412b86ef09d1 0x2540be856480c3 0x41c24f40758116 0xdc410f838d0a22)) (q (w 0xeac08d836b08de 0x190c277850b0a5a 0x3ac0b9807505da 0xf5c23785d902aa) (w 0xec41e18573085e 0xd840308455005a 0xa5c2c08587003e 0xdf418183250b06))) (q (q (w 0xc5c01785850986 0x32c18887fd008e 0x21c2ff875880eb 0xe6c4148025003a) (w 0xf0c03a83810882 0xd840238061005a 0xfc42c387fd0426 0x160c18a8303003e)) (q (w 0xbc2c284c30622 0x32c1928297062e 0xc44418858106fa 0xdf400f83f106ce) (w 0x8f434f401d8196 0xa5c0178585003a 0x76065837d064a 0xfc400e87150d31))))) (q (q (q (q (w 0x96065837d003e 0x16e437084c30f75 0x7c1f886990e2e 0x941cc8295003a) (w 0x1612012c37d0196 0xe041cc84c30472 0x942c085830926 0xd7438b85870672)) (q (w 0xdf400e801f07e2 0x1d742c3402d8196 0x32c1be81fb03fe 0xbe01285810b06) (w 0x69c12384b701d5 0x5640ad80ed0aca 0x19cc2a283f706e2 0xa5c23784db09ba))) (q (q (w 0x103438a8361005e 0x7422182d1084a 0x11543f385730046 0xfc41b386eb0b0e) (w 0x940168299003e 0x1a1a023c37d0196 0x9b402480eb02a6 0x11bc22a87e7008e)) (q (w 0xd9c01782830b02 0x1094012801f07e2 0x8c065801d0886 0x242023c37d005a) (w 0x11c2c282a50da6 0x160c00e8443081a 0xd8401782830b02 0xfc41b386eb0b0e)))) (q (q (q (w 0x7c012802d0532 0x1842023c0cb06fa 0x10ac2b280fb0336 0x11540a5857301da) (w 0x24413685850092 0x143c28684c109c2 0x11c1c083e506d6 0xa0c2c0846f0352)) (q (w 0x1bac2c38361005e 0xb414c83f106ce 0x32c1be801f004a 0x30c2008564808f) (w 0x3ac19b815b0246 0x11543a682310ae6 0x1614136826707ee 0x141c15284e10ce6))) (q (q (w 0x10941b582e30a1a 0xe6c1f2840d05b2 0x11241f784470702 0x1bac2c38361008e) (w 0x160c00e846f005e 0xa5c14180250b02 0xd9c01680230532 0x32c1be801f07e2)) (q (w 0x20743e48456804b 0xfc4024814b0e9a 0xf9415882ad003e 0x9401182d10886) (w 0xb61be801d0196 0x4ac03382030005 0xfec1b584710056 0x1514191838b0752)))))))) (q (q (q (q (q (q (q (w 0x137427b85150ce6 0x8dc1b0846f09b6 0xc016826a8007 0x1604141846f046e) (w 0xab42c2829d0b0e 0x135416884430702 0xa5400f83f10b56 0x32c012837d0046)) (q (w 0x2840f4402b803a 0xfc4015818105fa 0x32c00e8025003e 0x2a015c37d0046) (w 0x83c12f809908be 0xfc42d5871705a6 0xb3c17e837d003e 0x32c012802b06ba))) (q (q (w 0x1ce40fc402d803a 0xd7438b82d3005a 0xfc401285ab0056 0xdf4065801d003e) (w 0xd3439d85f8803b 0x7414a86990692 0x9e401a800a803f 0xbfc03b820f04fe)) (q (w 0xd7410281bb05f2 0xcb2012c01d0376 0xae0db87a701d2 0xabc05783670f06) (w 0x1cdc21084470d66 0x7c31b801d0b92 0x113c00e401f804a 0xb6188801e804b)))) (q (q (q (w 0xfac0a0844b102d 0x7e410687a1077e 0xa54185830f0fc6 0x7400f802d0c6e) (w 0x1be434a8272803f 0x1a641a482950bf2 0x1a64233801d0c6e 0x110a016c637003a)) (q (w 0x1cd43bc402f8842 0xf04098846c808f 0x4e009814680c3 0x1a642fc82d70525) (w 0x1d600e802d00cf 0x1dfa043c1570c25 0x17e42328443044e 0x23e016801d06ba))) (q (q (w 0x1084057802b088d 0x1dc415402b803a 0x183a04bc01f058e 0xb74042806b00da) (w 0x113c01581b3012e 0x1724223834b0896 0x17f4016801d0842 0x113403a808f04ca)) (q (w 0x16c2e6402b803a 0xb6015822503ea 0x72036c44d0039 0x4d430940758896) (w 0xc540dd869e811f 0x25e3ba86370056 0x18dc3f582950dc5 0x18b400c85b2815b))))) (q (q (q (q (w 0xc0c3bf81fb0f7e 0x1d7c225858b054a 0x7c2c18231003a 0xac04b806d0b0a) (w 0xb400f801d015a 0x18b2056c09700da 0x15cc057c2a5017e 0x162a012c0250b06)) (q (w 0x7ec01280bd8896 0x161401a829504fe 0x7dc18a82490c6e 0xac181801f003a) (w 0x9604b823100da 0xb4015801f0631 0x49c0434035804a 0x23a043c44f01d2))) (q (q (w 0x11b404380eb0262 0x9dc1bc843b072e 0x8fc12b844b06ce 0x25c0158325045e) (w 0xd600e8035015a 0x17340fd80af0b09 0xc0c2c58573006a 0x25c118806d0056)) (q (w 0x113c2c1844b004a 0x25c1c4801f003a 0xd4a00fc02b005a 0x1bfc277402589fa) (w 0x7fc20d87030762 0x1602015c36108de 0x2542b2402d803e 0x2fc2278572806b)))) (q (q (q (w 0x13ac27b8323010f 0x162c152802d046e 0x1614185858300ea 0x2e2047c01d089a) (w 0x1d442c3803503f6 0xd9c04787030e9e 0x11342c280750b16 0x74185802d0b06)) (q (w 0x60c0bb408f8606 0x25e07e86a308da 0x2b6096812b0391 0x137c1bf81fb04dd) (w 0x18fc0e384c901da 0xd4a057c15b08de 0x127427a805f01a6 0x8421b85490a7e))) (q (q (w 0x4b42368521081a 0x8dc22c80af03b6 0xaa404080688197 0x10dc1728549011a) (w 0x11b41de840d0a3e 0x1a622c81db025a 0x53417a80370c41 0x3b4040c37f0cfe)) (q (w 0x1340258069038e 0x15940ad80cb0092 0xc0c18c86a10b1a 0x15cc00f858107ae) (w 0x1a540fc824d0702 0x54c0758173011e 0xfac0a783e7022a 0x202025c35b003a)))))) (q (q (q (q (q (w 0x71c05780ed0092 0x84059404d82b6 0x344046811d0ce2 0x704000818f0396) (w 0x14fc25184c1092e 0x11b420684370a92 0x56c02681db03ba 0x74237858d0aca)) (q (w 0x160411b85730606 0xe0418c86a1003e 0x23c34a81f9049a 0x4540a980eb02e6) (w 0x12c1ad83eb07ce 0x4540a980eb012e 0x161422783eb07ce 0x61ad801d089a))) (q (q (w 0x7e4298822d0e25 0xefc05f80008097 0x23c00f804b069a 0x11342c2844f0ae6) (w 0xac2c14001803a 0x43f1830f0b0e 0x7422683670b0a 0x162c047835b0606)) (q (w 0x1612000c01f0b02 0x161c00f85810056 0x11342c183671062 0x742c580010622) (w 0x1d41ad8303003e 0xae043801c8003 0xba427584f70646 0x1d42c582a50606)))) (q (q (q (w 0x18dc1888583046e 0x124397404b8002 0x1c4a026c6410c96 0x1342c380351022) (w 0x162c1b3804b0116 0x160c181801f00ea 0x8dc00086370622 0x6016801d0fda)) (q (w 0x37c06d803d0015 0xa7417e85b50132 0x13dc0e583230232 0x24427184db092e) (w 0x15cc05f815b046e 0x7ec2c582830b0a 0x1c1c0fc825d0de6 0xd7400f83fd00da))) (q (q (w 0x74225844f0002 0xfc417403d8aca 0x7c00e85f90696 0xfe31b806d0002) (w 0x1c03e860b042d 0x176c17e844b058a 0xf405083fd05fe 0x7c00e803f06ba)) (q (w 0x40201ec06d0002 0x88c10a8213089e 0x12e07e8816807f 0xa9425983610da5) (w 0x1342978002809b 0x18dc00085870966 0x162c15285890512 0x1b42c2803d0b06))))) (q (q (q (q (w 0xd7401f804a8007 0xfe000801f003a 0xfc2fc83950bcd 0xfe31b801d06ce) (w 0x742fc83951045 0x10b2025c6370002 0x113c2b980bf0156 0x159411b82a5081a)) (q (w 0x1b42c2801d0b16 0x1343d3846c809b 0x74001803f0096 0xf42c186370002) (w 0x43c32381b68007 0x88c10d84430846 0x741ae829b072a 0x42f68637003e))) (q (q (w 0x17e42348742807b 0x18dc000801d007a 0xfe231801c807b 0x110c115846706b9) (w 0xf42e481f9007e 0x400e80030bda 0x952001c0750c6e 0xf6001801f00da)) (q (w 0xc129806d0489 0x401e835d003e 0xf623481c28007 0x1a7401fc1f10885) (w 0x108423288028097 0x400f801d0096 0x24438d83528097 0x12f425f84df09fa)))) (q (q (q (w 0x15942b986a1031e 0x7ec04580a10096 0x113c2c182f905fa 0xa740018001003a) (w 0x10f401e404b854a 0x431980231006 0x202c00e84210846 0xf6000801d0c66)) (q (w 0x72015c02b0095 0x72015c02b017a 0x14241aa404b8fda 0x12a026c74d06d6) (w 0x203c15f402b8056 0xe641f088188097 0x1a432c880280d3 0xbc00e80010006))) (q (q (w 0x74000800300d2 0x1194017880280d3 0x110c00e80010006 0xb1c16e406d8002) (w 0x132008c011010a 0x136237836103fe 0x1d3411b80a70c75 0x1342bd859d017e)) (q (w 0x44130858308de 0x5fc01e81e500c2 0xa0c1f2844f089a 0x17e41ae880308da) (w 0xe041f8801f088e 0x1b4318838f0732 0xc015806f00d2 0x160a008c01d0002))))))) (q (q (q (q (q (q (w 0x161c379838100ba 0xd6434a86f907ce 0xce41a584670bf2 0x11342c280010056) (w 0xc00e844b0b16 0x1a8401a8192803f 0x3b40d884730aca 0x160c0ff858706fe)) (q (w 0x13fc260844b06ce 0xd74141809103f6 0xc8c27d84df003e 0x113c2b980bf046e) (w 0x4001844d0b0a 0xe008801d0056 0x2842b286a1031d 0x7ec00182ff0116))) (q (q (w 0x7c1ae82830122 0x13fc27d84c109be 0x162c05f82370646 0x113422585730b0a) (w 0x740158011089e 0x18d430d40018002 0x401640038736 0x460a985e28003)) (q (w 0x150a00ec2a505dd 0x274385401f80a2 0x19842ae402b800e 0x19c2c0402d87ee) (w 0x1a2c1118378807b 0x17627882ee809b 0x14a2030c4c708b9 0x124428c40698f46)))) (q (q (q (w 0x1be0bf876080db 0x1d622181ab0891 0x18203ec52d0a31 0x52a030c3b308fe) (w 0x20602d875b0952 0x1b2042c4e10ac1 0x2da036c3d3046e 0x21425940878c9e)) (q (w 0x25e3f08560811f 0x1922053c3d503fe 0xf2c2b040ab8f56 0x1f603e83ae815f) (w 0x1ca435a83e50a69 0x2ce02780a108be 0x17c430687730389 0x3941e086568197))) (q (q (w 0x3460ad855a819b 0x2541768495031d 0x1ebc30740d58612 0x113412440d9806e) (w 0x1fd42b4814681b7 0xd8401640dd82ba 0x4060e9814c805b 0x1f0a00ec1ff0039)) (q (w 0x1d7c2e4410f813a 0x49406e412b8376 0x10e021859e81bb 0x376087819d01b9) (w 0x43c028c0510c99 0x33c0534137833a 0xd442c840cf8002 0x33e2c3858b019e))))) (q (q (q (q (w 0x10e1fc82a50085 0x10c339800d0a51 0x4dc0008701081a 0x10e0b3815901ba) (w 0x10c2238303019d 0x22c0cc81370b0e 0x59c2c5815902ce 0x4dc1b3800507ea)) (q (w 0x59c0ce810f0142 0x10e22a80a10b06 0x1d2422382d10589 0x3762308408819f) (w 0x9ea087c28904d9 0x1c7a09bc1b3083e 0x6cc0b0841f0346 0x143d5867e828b))) (q (q (w 0xbb20b2c0fd07ea 0x11543324167812a 0x5be344815682d7 0xc20bbc3250891) (w 0xbd43df4031800a 0x60634280ea82fb 0xc020c8c0430349 0x66610682bd0136)) (q (w 0x160c2c586790b09 0xb42c5419f8b0e 0x682016c0010b0e 0x1c4403341918322) (w 0x686003879680cf 0x43a0d1c123095d 0xf34329410f879e 0x6ae19f8502834b)))) (q (q (q (w 0x47a017c315005d 0x113c086411f88fa 0x70600686de821b 0x3520e1c3490689) (w 0x16c2ef40d5835a 0x32e23780ca838f 0xb2047c3d3011d 0x441c402d801a)) (q (w 0x5f600c817c8397 0x1b520e8c3d30715 0x40e041d58902 0x1861e580608383) (w 0xb20f0c1b30d25 0x340e5402d8fba 0x78e20182f88397 0xb9a0f2c0850f65))) (q (q (w 0xa5439a41e983fe 0xa742fa833683df 0x42ae84ed05de 0x115433f41f1801a) (w 0x80e02d82e10403 0x32402d87950cfd 0x16c10042038406 0x9f44098698840b)) (q (w 0x103c14a81c30b1a 0x1f741e580cb0b12 0x65425c84c108f6 0x162c2c7815b03be) (w 0x340008451089a 0x17fc307808b00b6 0x3b422a85730aca 0x17fc00584c5040a)))))) (q (q (q (q (q (w 0x70e06380cb8406 0x16242c183cb03e1 0x6ec14a8337055a 0x7c3b581fb0bea) (w 0x183c065808b0486 0x1254177401f8386 0x160c1528035032a 0x1e7c05881030e52)) (q (w 0x134c0fd80ed0036 0x3402d8281029a 0x162c2b2815b0b0a 0x32e0aa86e88163) (w 0x102a0e1c82507cd 0x14f40b486b1087e 0xaf40cc83630072 0x1be201cc53d02d2))) (q (q (w 0x6662e985f908ce 0xd341a382950d7d 0x1dfa0f8c1990692 0x7c42ca85f90522) (w 0xf941ce41998332 0x4540ab41f18456 0x14ac30b4203871e 0x1d41c080010a32)) (q (w 0xf740b242059002 0x59607281f1087a 0x3428c84df0e09 0x12c26a82078b06) (w 0x410281650bce 0x113422780e5029e 0x10a40f9828306ce 0x3a4225846d03ee)))) (q (q (q (w 0x4e41ae828d0e02 0x1cc440f404b826a 0x15ca0b2c0e50456 0x171c13880b18162) (w 0xd9c226844f025e 0x12c0b2802f03ea 0xd741fe844b08da 0x36a102c1350272)) (q (w 0x16c0588771000a 0x113c097844d0896 0x8141ae83fd0096 0x10a40db81768163) (w 0x112c07280e90162 0x11b41ae804b02ca 0x81a058c1350272 0xa0c0fc81bb0e0e))) (q (q (w 0x1d4c2c642058002 0x14ac00085890b0e 0x814017800d0a32 0x2c400085e70ba6) (w 0x11b40a7804b02ca 0xa0c2258367089a 0x54c09a813906ba 0xd341a58814805f)) (q (w 0x1afc387404b805e 0x40068027089e 0x6641a4834d0672 0x53c3b34027805e) (w 0x13ec29585a30002 0x9c11b8239063a 0x89c1cc81f10702 0x39419c804b0bf2))))) (q (q (q (q (w 0x1ffa013c2a5005e 0x1464285836b03fe 0x6641a683810002 0x3942fc822703e2) (w 0x9c025859d06c2 0x15e2058c02f0692 0x9c0588041089e 0x15f2013c02f0692)) (q (w 0x13ec19080bf089e 0x137c06b84b28163 0xce413282370162 0xbc1a4859f0b4e) (w 0x2c435f85968163 0x16940178349069a 0xe640f880270896 0x39402585f9044e))) (q (q (w 0x1bcc2c14027805e 0xd2c2fc8227004e 0x208c01783490896 0x137c1374027805e) (w 0x1bc41ff402f8a32 0xea2025c001010e 0x161411b85190a5a 0x4141b640878002)) (q (w 0x96c24240b18216 0x16c2dd40d78bc6 0x42e26c8552820b 0x138418e86f504dd) (w 0x14a42b0833f09ee 0x113c378858f046e 0x384024800d0002 0x4d63e7860f0b02)))) (q (q (q (w 0x3400087e5005d 0xd1c2c28237005f 0x27402b413984ca 0x4040d340578192) (w 0x16407d86650032 0x19fc02bc057000a 0x16602c80fb000a 0x9ca080c0070f25)) (q (w 0x1429341658d02 0x1402988348333 0x7fe07384e683e3 0x45e1bd811700c5) (w 0x117c2f980b3103d 0x78c37b42058e52 0x18d436081f90446 0x35c38886c50d3a))) (q (q (w 0x17ac38541e3871e 0x205c1fa80070032 0x20c03a41f986ce 0x17443b3420786f2) (w 0x4c409d816c8417 0x36410285528263 0x184c04083730a2e 0x1d52022c04500b6)) (q (w 0x4f43e640d981fe 0x83e0d6819282db 0x182a0b3c30902cd 0xec332421382f2) (w 0xe3c2ac42158502 0x86e07e871c842f 0x12141c7827506f1 0xc440138202843b))))))))) (q (q (q (q (q (q (q (q (w 0x80e1b387290222 0x148a10fc0010a31 0x151c2c2422183e6 0x2e413a83ea8447) (w 0x89633780fd022e 0x146426f872704d9 0x45c11286f10b02 0x7ec07e800d0002)) (q (w 0x19bc1b380490172 0x9bc30c87d2844b 0x7ec07e858107ea 0x146426f805b0172) (w 0x10bc22085e90796 0x34000818b044a 0x1eac02485e706d2 0x1ed4005866f06ce))) (q (q (w 0x3f409f80330f56 0x20c1a7422586ce 0xd3a041c0b901fa 0x189c2c180970606) (w 0x10bc2f483cb0106 0xda400680010316 0x3f41b380b903f6 0x17541fa40838116)) (q (w 0x18c1f280978d3e 0xdc01d870b0106 0x19fc3c080050012 0x3f42fb82250296) (w 0x20e0e983670bce 0x115418482230b1d 0x6cc2c1858d089e 0x6a409287cb0932)))) (q (q (q (w 0x89624381268447 0xec1f28033012d 0x179c08b82250652 0xb0400c86450446) (w 0x2e40fd80830c16 0x25e07e858b06ce 0x6cc3c083290ced 0xb04322860b01fa)) (q (w 0x25a08bc3670106 0x88c08b8225006e 0x3f404182c10c8a 0xd9c05c81fb0b16) (w 0x20c02786488107 0x20c1b380ab0cea 0x1894105810e812f 0x182c0bc85b10b12))) (q (q (w 0x1240a780970f36 0x7ec0418649028e 0xd9c2f380b90702 0x201c041c0fd0002) (w 0x44c2d4409781fa 0x4bc041815701f2 0x3f404b814b0c92 0x11443e9807c8157)) (q (w 0x16042ea83f506be 0x1401b81ef0de2 0x2ac08c800d0002 0x20c07e80970c92) (w 0x3ac0b0860b0cee 0x52c09780ab02aa 0x20c07e80970c92 0x20e228858a80fb))))) (q (q (q (q (w 0x18204bc1df0591 0x21404840ab881e 0xd8441b408587a6 0xa9418485a08123) (w 0x592087c2ed05de 0x44e1cf81f5044e 0xc0c188874f0b05 0x9fc1f2881e822f)) (q (w 0x2ac2c4412f86f2 0x542b940ab8b1e 0x5860008560802b 0x109a0b2c41f0b15) (w 0xfc41b3420b87e2 0x896203858a8447 0x10c2113c0010871 0x4219422b8002))) (q (q (w 0x8e6157858a845b 0x162a11ec2b30b15 0xfc415f4241856e 0x91e1f882c2848b) (w 0x1172126c3f1058d 0xfc422b424f8002 0x95620e858a84a7 0xf7a0b4c1690b15)) (q (w 0xfc41b242578002 0x97e00084e484bb 0x1bca131c0010abd 0x1b442c5426987e2) (w 0x9b600085b684d7 0x1572138c00108f5 0x429442758002 0x9e600082ea84ef)))) (q (q (q (w 0x1b0a140c0010ac5 0xfc411442858002 0xa1e00085dc8453 0x1c2a146c3f10625) (w 0xfc4390429187e2 0xa5e1f887148527 0x170214cc3f108d5 0xfc40d8429b8002)) (q (w 0xa8e00083a68363 0x442154c00108f1 0x42e1411187e2 0x7b61f881ec8557) (w 0x1e620e0c3f10381 0x166c2c542af87e2 0xace1f887d08563 0xaa15bc3f10bed))) (q (q (w 0xfc4202402b87e2 0x2261f880888573 0x2a215ec3f10f0d 0x406840a987e2) (w 0x29e00080a681a3 0x23a036c00100d9 0x4dc2c5408f8002 0x67e1f8819e826f)) (q (w 0xb2067c3f1019d 0x3742c5402d87e2 0x1a6000806881bb 0x162a0f2c00103c9) (w 0xfc40254145828a 0xe601c858a8097 0x162a080c3f10201 0xfc40fc41e383c6)))))) (q (q (q (q (q (w 0x2be00080ae83f3 0x212101c3f10405 0x16c17d40018002 0x4a400d86b6810b) (w 0x4a602a809f000e 0x16142c0836103a1 0x940b041d18b0e 0x961e9800d067e)) (q (w 0xafe06081290fb1 0x4d2161c1290015 0x26616182bf0132 0x1a6c37887450b11) (w 0x12e4260860d04e2 0x1e7c06782f8826b 0xc440c980750352 0x33e0768223026a))) (q (q (w 0x163410286f10591 0x16142c7833f019e 0x188c04580090aca 0x34079822309a6) (w 0x1f1c3b88455089e 0x4940a68129057e 0x97a067c099009e 0x2cc35085650de2)) (q (w 0x188c04581ff04f6 0x3411181290ee2 0xaf40ac804f096a 0x1f1c373817901e6) (w 0x33c0ed81d90012 0x26615f8099024a 0xcfc0ef82a30391 0x13f42f880cf817e)))) (q (q (q (w 0x9b40b082770a9e 0x2642b988010253 0x1bc414a845e826b 0x163c2c281ff026a) (w 0x72c1c7820682f3 0x1bc4045815b0446 0x26400f85730106 0x3a40bc81570393)) (q (w 0x5540e4417981ce 0x7c2c084ab0b12 0x7260a780991002 0x162431c81a301d5) (w 0x4d437883cb041a 0x163c0bc81c90b0a 0x16241d9806c826b 0x1a8404181e30b0a))) (q (q (w 0x17bc0ca819302b6 0x1ad4378858104ea 0x52c08c803b01da 0x200404581350292) (w 0x13c04c85730b1e 0x16040128584826b 0x18843d280b5018e 0x1e7209ac58f026a)) (q (w 0x15ca0bcc00b0faa 0xcda094c0990252 0x7ec137823106ae 0xaec024830105fa) (w 0x4a42c280c30976 0x16040b084e102f2 0x4d433680850de2 0x21604c858f1002))))) (q (q (q (q (w 0x2c094c03b0c25 0x15d209ac05b0d6a 0x2cc101417987a6 0x2400287a5026a) (w 0x4d607e81f88167 0x72610f83610995 0x78e1a3800d0b26 0x14b403683f30755)) (q (w 0x4641d8800d043e 0x80e3e3880083f3 0x87c296824b0755 0xcdc0fb82470406) (w 0xddc1e48009006e 0x7e422a844d024e 0x94409981190762 0xec408c81e3068e))) (q (q (w 0xcdc0fb824683c7 0x4cc22683770792 0x1e20fcc0370012 0xbd42df83e3069e) (w 0x2e415b814b0522 0x2411180fd0bce 0x126409a40338066 0x4f410b407981fa)) (q (w 0x5b41bd40b98f6e 0x56c33d858c826b 0x1bc413a86610aca 0x2e42c788010ae6) (w 0x7e419b8033053a 0x9441298377078a 0x4cc01b81e30446 0x161403685808067)))) (q (q (q (w 0x4641d885730082 0x15e2019c033089a 0xca01bc57500da 0x1d941134033824a) (w 0x3840a1858d07ea 0x1a840c4807100d6 0x73c3f981d30372 0x82c13a85af03ae)) (q (w 0x74c03c80b903ee 0xf8c3f9800b0702 0x88c09a83930b7e 0x113c1e483c503c6) (w 0x1bc40998033024e 0x6ac2c04033801a 0x3cc041800d006e 0xde1d881190066))) (q (q (w 0xec401b806d0b31 0xcc05e800d0232 0xce01980830b0a 0xde09b83630289) (w 0x4cc1e4828f0ef5 0x7bc09340418066 0xcc0998041089e 0xf1412d80468083)) (q (w 0x4cc0198041078e 0x10607381e08067 0xb2023c25908d9 0x9d2036c56502b6) (w 0x1602038c74f09da 0x54c1f58079852a 0x64a073c3c107a6 0x33404a810f0ec6))))))) (q (q (q (q (q (q (w 0x9d426084ed02a6 0x11342c180e704e2 0x1a8405e8223001a 0x63c2b940e78316) (w 0x4ce00682710982 0xdfc0fd80010b09 0xd6c37d413581da 0x4d421585790002)) (q (w 0x1a8411181330116 0x3413884c10316 0x3341f580790506 0x113c22683c102a6) (w 0x1bc203cc0e7017a 0x54c3c583e9008a 0x62c22683c100f2 0x1e60918500808b))) (q (q (w 0xf4c10f852d03a1 0x11a066c00d04ca 0x464066803d0876 0x113407280130262) (w 0x62c05e80450022 0x54c1e083e907d6 0x4e05f85848023 0x912022c5f301d5)) (q (w 0x103c1404047859a 0x1a740c180ea819b 0x39e0aa81530e82 0x332001c00300e9) (w 0x16142c78075854a 0x55c1c7858c819b 0x16c0a5837b022a 0x115408741158446)))) (q (q (q (w 0x1a840c984bf09e2 0x15bc30f80e10116 0x3aa098c00d00b6 0x2ba037c1d900de) (w 0x16142c482a500ba 0x1154037813d042e 0x304070808b0f22 0x844006805b0012)) (q (w 0xdd40fd80f70446 0x2be3d7862280df 0x4c403781338016 0x3b4111821103f6) (w 0xf940ff406f822a 0x1140b5877f096a 0x16c111806f06f2 0x19dc10d87c880df))) (q (q (w 0x3f402b864900a2 0x7dc105405180b6 0x11540e782490312 0xdec1f280450d3e) (w 0x88c02d814b0962 0x5840c9856c808b 0x43c27984f10982 0x1d6c04083e903f6)) (q (w 0x4f400684550066 0x1a840dc804501da 0x1c3c8808b085e 0x304070806b0012) (w 0x6fc2a3400980b6 0x7ec066856b0ae2 0x134c0a48455025e 0x16c35082230012))))) (q (q (q (q (w 0x1442c1806f085e 0x4cc11182108013 0xfd2004c0510012 0x15422780090446) (w 0x7640b1800a8067 0x50c02780550c3e 0x22c0388584808b 0xc0c023800b00fe)) (q (w 0x160c30f8701088e 0x5ec22a800d030a 0x11e0bf818704f6 0x163c2c2833f0591) (w 0x34023858d0de2 0x3ac02281db08aa 0x154027803301ee 0x1f3a019c44f0012))) (q (q (w 0x163c2c682c9067e 0x2400681db0de2 0x11e055858c808b 0x17bc11681930add) (w 0x1bc413a40518b5e 0x7d4345838100a2 0x6e40c4840d0416 0x22c005816300d6)) (q (w 0x88c00681090d42 0x14605780ff01da 0x13b422a87e9021d 0x88c006858304ea) (w 0x2d4064804a80af 0x22c02b406b81c2 0x144006858300d6 0x17cc3be40518de2)))) (q (q (q (w 0x114111805101d6 0xce22780330012 0x19442c2833f04f1 0x11542c185810b1e) (w 0x262278009001a 0x402022c1df0b1d 0x115412640518146 0x181c113405781e6)) (q (w 0x17602e816080d7 0x94a022c0450ae5 0xec11187710166 0xbdc156800b0662) (w 0x6ec03b809f0132 0x5c100406f80b6 0x93402d80a50f5e 0x199200bc07700de))) (q (q (w 0x8f405287af0032 0x1dc02d80170472 0x1dc05240178376 0x5c17b877e80df) (w 0x204145806e8103 0xc9c3f74017802e 0x5c050807706ba 0xb34123808280df)) (q (w 0x28403b806f0ede 0xcfc0f3406f802e 0x161405e80450b1e 0x4a2040c589049a) (w 0x1f40408483029e 0x37c0058057003e 0x2840378283052a 0x5e03b8017013a)))))) (q (q (q (q (q (w 0x83a02bc36302e1 0x5c39b406f812a 0x20618880778d66 0x83403b830b0b99) (w 0x1c4206870c812b 0x160a034c06904be 0xabc19b404b8096 0x27e006816080e3)) (q (w 0x64a051c00d04e1 0x340c640a5801a 0x2be00681948157 0x98a059c00d0569) (w 0x3413640cd801a 0x3de006827481bf 0x87a07fc00d04ed 0x342ab4109801a))) (q (q (w 0x456006829a821f 0x12aa094c00d0591 0x340ea412f801a 0x4ce00682aa8263) (w 0x182053c00d014d 0x340474061801a 0x4d600681e4811f 0x2043c00d010d)) (q (w 0x3404b4001801a 0x176006805c812f 0x11a09bc00d0391 0x340374047801a) (w 0x1a6006806880df 0x4da006c00d0095 0xf5409a404b87a2 0x4ae14a812a826b)))) (q (q (q (w 0xca042c18b0109 0xae40ab40338132 0x40e0728102826f 0x130c19b80170c1d) (w 0x90c02985ad018e 0x4c43d481a480a7 0x4c611d8746818f 0x40e09381030cfd)) (q (w 0x4f606b87110d39 0x2ba0a2c2130f35 0x114154414981da 0x58e12a805682c3) (w 0x5ae17f82f10601 0xe0411385c50855 0x189c394830301da 0x6a4063407780ee))) (q (q (w 0xacc157860301da 0xeaa063c0510d4e 0x1db20b6c11b0776 0x5c614a86a509a2) (w 0x57a0bdc2230bcd 0xc0c34b415f8366 0x1c4405482fc82ff 0x7b2054c0d7027a)) (q (w 0x105c09940d7836a 0x1ac0b3413d81da 0x160c2bf8577035a 0x60e3a582f880d7) (w 0x4f2034c2a500d1 0xe14256413d83f6 0x3360668582830b 0x1a8401a882d023d))))) (q (q (q (q (w 0x62c2c780850b06 0x30e061860e823f 0x1a820c3c3110b05 0x2bc08180ed0aaa) (w 0x22c0be8019031e 0x85406880b50c1e 0x16c22681050232 0x174c05184c10316)) (q (w 0x2d40b0410382b6 0x19fc0458148820b 0x41402d80530c1e 0x56c2e980a30982) (w 0x612082c44d0ae6 0x4bc11a810f02a2 0x11d420a84130512 0x1604125806d02da))) (q (q (w 0x14542c3858f0b12 0x113408285d301fe 0x173a082c18b0ae6 0x19e42068583051a) (w 0x40c2b9412f87ee 0x4bc207858c8207 0x163c2c2824b00da 0x174c07b86610b0e)) (q (w 0x56c082818b0206 0xc4401f41038ae6 0x10440fe84ac807f 0xfc2c685fb01de) (w 0xedc1da829d0596 0x21c0cf83fb081a 0x16242c0824b00da 0x56c2a2818b0b0e)))) (q (q (q (w 0x4142e980f70cc2 0x1612043c1030ae6 0x163c2c485810122 0x3c433840918b0e) (w 0x4541b582a7020e 0x5b409883fb082a 0x1604125806d0ffa 0x15140c585870b1e)) (q (w 0x19840ad80ff0a2a 0xd40e540ef81ee 0x60a081c1110b06 0x99c05b81fb053a) (w 0x113411b80bf0512 0x16042c483cb0fda 0x416009800c817f 0x163408180bf0199))) (q (q (w 0x56c04382230316 0x27c27e84e10ae6 0x1a205fc5890796 0x7c2c28069806a) (w 0x56c0c580810b06 0x9a40fd80008103 0xa0c1fe87ed089a 0x82418885f906ba)) (q (w 0x16241e580810b02 0x160c03487ec8003 0x88c0c580bf0002 0xf2c2b9815b010e) (w 0x11402340018b12 0xd72040c00100d3 0xe040268713052e 0x7c2c08289021e)))))))) (q (q (q (q (q (q (w 0x1624042808104a6 0x404382230b1e 0x1361e585888003 0x1612040c0010179) (w 0x40418087819e 0x37c2a7858f0ae6 0x27c27e80a3092e 0x4f40b34001809a)) (q (w 0x136350806f0612 0x21a000c0810001 0x1a84215401f803e 0x62c0a7868301da) (w 0x183a037c4c10ae6 0x17a040c05b0d22 0xb94024848b0042 0x34c08c811d029a))) (q (q (w 0xaa4068835303ba 0x5cc22685850026 0x2040aa858101d6 0x3c04680ed0d06) (w 0x13f40e5842b0116 0x27c24d84c100de 0x56c00882870146 0x42b9818b0d42)) (q (w 0x160c0fd80d4801f 0x1bc403b82950efe 0x88c350800f0fba 0x16342b980010316) (w 0x14e420c400f817a 0x3ac098817305ca 0x1a0c04081550b02 0x3b4078808b00ca)))) (q (q (q (w 0x4422c842b031e 0x145405184c1085e 0x19840ad83fb01fe 0x92c007800101ee) (w 0x712008c5730b0e 0x38c08d804b025a 0x5d420c80b10a76 0x125c01685870496)) (q (w 0x3dc33085450146 0x10bc2b9815b0022 0x2f43ee8459001e 0x8bc19280028023) (w 0x40c58011071e 0x8cc0164003801e 0x3bc2c1400f8b1a 0x62c036840d007e))) (q (q (w 0xfec007829d003e 0x15cc125858f02b6 0x28c24b80df0a9e 0x3dc330809f09fa) (w 0x21c04187dd0006 0x37c2a780a3092e 0xc04f84fd0b1e 0x1632007c7dd0ae6)) (q (w 0x1342c14011823e 0x1304007858d010a 0xc04f84f10146 0xd40c3401f8316) (w 0x10ac05781a90e82 0x88c0ad87b701da 0x1b2c05240218316 0x9ec17681a903f6))))) (q (q (q (q (w 0xc0c2c18165006a 0x39c36785e501d6 0x9ac3e6802302aa 0xe3c0c5802101ba) (w 0x28c260800f003e 0x42b9809f09e2 0x442b9401f8006 0x1aa008c00f0006)) (q (w 0x1db40fd873d0702 0x16c14a827f012a 0x7c007800302f2 0xe8c25340218002) (w 0x16c3b68231050a 0x4378858f0b0a 0x84041801f0006 0xa5422240118022))) (q (q (w 0x4400780010006 0xa2000c01f0de2 0x198404f84fd08e2 0xa9407f851501ee) (w 0x3b40fd81c08007 0x16c050808102d6 0x120c1188002801f 0x16c125800f0b06)) (q (w 0x19dc061800a8007 0x46129800f80a6 0x159200fc0790301 0x9c00f40218002) (w 0x862013c32501b6 0x9f401381f30e46 0x10409580eb04fe 0xaec19940278332)))) (q (q (q (w 0x66c03f40298136 0x14cc0bb82db032e 0xd743028229073a 0x204c19a832f0656) (w 0x2c01484830bae 0x9c12980530cfe 0x1fb2013c0d70332 0x840cc85730006)) (q (w 0x16c01380690ba6 0xac408540038042 0x9e01c80a10016 0x10342c480610b1d) (w 0x53400b819d00ae 0x71c018803b0c1e 0x3c02280270906 0x66400180bd00b6))) (q (q (w 0x89416040038042 0x4dc0ab80f90fce 0x53433f814b0246 0xc01080fd00b6) (w 0x1a3c38c80ea8007 0x120c2ef803b0ed2 0x5e001844d0332 0x3ac11f815f0015)) (q (w 0xc34147866704fa 0x664001801700ce 0xf9c2338698802f 0x19ac085811302fa) (w 0x1db43bf82210492 0xc0cc800f052a 0x42013c05b0042 0x4601080270332)))))) (q (w 0x3c12980170079 0x16c008805901ae 0x3e010800304ca 0x19ac0758153003d) (w 0x118006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523767),(1,16107823290),(4,1040449174217523315),(6,981902380336308250),(7,126457730252915),(8,932347389729472651),(9,14630215707),(10,1135039062124118202),(14,103367400792108542871592982),(16,1523894),(17,16174973137),(18,68725584289818),(21,837770147146031219),(23,8486466104705092763662),(25,9150625494890412605555),(26,12214525975),(27,9187564036076602826866),(33,1121499123834839191),(34,16912957501),(35,1135043461646278716),(40,968376186748067955),(44,13893034119),(46,495443793270063126),(49,9150666051479267508390),(56,4462672391598191393412995985096819),(58,4612231017210325950519),(61,842273747646120104),(62,1892535),(65,1794162),(68,4422095196012588364345445438349427),(71,463920795237351503),(72,109417084915127458962456691),(75,4612231017211601059899),(76,1761467),(79,3506286),(81,3539054),(83,463919145969901590),(84,5111783787106089062127956420378739),(85,1396146674501828646),(86,1414190210337841178),(87,1396146124410372118),(89,4612231017211601027128),(91,1558365331662716954),(92,9298280541963484414123),(94,2072690),(99,3992146486540372919012540509585475953027326055),(101,136905372598441),(107,1121498574078943347),(108,15503540359),(111,3383406),(121,1532018),(123,3440750),(128,837770146072289395),(130,981902380336308283),(132,3473518),(134,1121528813870080169),(137,74962293196215708481609896),(138,63228831383590),(139,12618694462029278437398),(148,4612231017211601059900),(152,13355938159206097969163),(153,544996035031400504),(154,508963388580814862),(156,1035947775424585742),(157,1121528813870096557),(162,127005875413142),(175,1121514516997644435),(177,9187514493733734596722),(180,100617327632498),(183,1080967826297389198),(184,9298276038363789779086),(189,127558852468851),(190,126458401448087),(191,886440330549500559209450381382),(200,1121499123901980838),(208,8486488680436113793171),(209,16174653579),(216,8892371092702154383475),(223,1117010367546597430),(224,126451555287078),(225,132506722214096),(227,8486484176286797348998),(232,13356478657140603379754),(244,12618036865563303231567),(247,132505044082827),(248,1035941726299537547),(270,75264524642109966758838415),(273,1859699),(276,1135044009322422387),(277,1693419988130267224),(288,117112149532786),(293,15435980899),(295,1711436585663037500),(299,13577312605488242360368),(302,15436898419),(304,972895731307700371),(307,12322920481182758551622),(313,74962293182698311858643142),(323,27716862011),(328,6863013045421294633075),(329,1135041810500395123),(332,134705007009907),(335,14020088512500852285499),(343,7785363769252576936051),(345,569518312461471699435135221875),(362,34759827421229969580310534),(409,136903627784342),(419,15436726383),(426,12322888959833724805134),(456,138554640228553),(464,100616522317962),(494,127008022921399),(506,8523413693231168536710),(510,131955691233486),(512,101167351873674),(516,1121528813870252205),(587,3547451),(588,968374537145335946),(608,3547447),(615,96768433021074),(623,3481935),(632,3514711),(638,3514715),(642,8523413693231168536719),(645,3481959),(662,3481963),(677,36573880323514957748928556),(691,113261912383542),(714,131956832059503),(741,138552290541679),(745,16108011631),(751,69521278372141444151459974),(756,1017879494000427062),(759,3449143),(767,14698111110),(775,13892796566),(777,13892976810),(783,12550627462),(785,12550586507),(804,127005875323022),(813,102816686727315),(819,1121528812595183789),(821,132503433453707),(827,12282159242),(831,102265722617994),(832,132505379938511),(836,12684992654),(837,8560329705974331457736),(839,70428415458710186940809350),(844,132505916866767),(848,16644489273),(867,1504258905759932423),(870,3288653839),(882,56826413423925238221193367),(885,75264524642109967228846280),(896,16107815023),(910,842273746773524627),(926,1135039612819472587),(938,11409866887),(941,119860660584586),(948,132502762373262),(952,1035927981263011974),(964,8892366589103936454790),(967,12282183815),(984,100615649869962),(988,8486470661086043488339),(990,1049465171377447046),(992,102815478538382),(993,842273747645841542),(996,102815814008966),(1002,1196175),(1016,1139547061341700269),(1018,132503433461929),(1020,119860592762970),(1022,126458200178759),(1037,8486488680436113793158),(1040,824257149509230734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3aa00bc24102c5 0x5c34086670196 0x5e041803702d2 0x16c00180bd02e1) (w 0x2c01b8010803f 0x7c02c80170106 0x3e0108003001e 0x16c0a681ef0cfd)) (q (w 0x84001800f01fa 0x3f440d82b28007 0xc02880a10522 0x4600181a1001f) (w 0x142c12b86cd06dd 0xe0c14481350a4a 0x16343fe82870212 0xc2b985810b0e))) (q (q (w 0xc2ca80178b06 0x163200fc0210022 0x2840018587018e 0x7c084850b0042) (w 0x165400b80030b2a 0x159200bc5890006 0x17200fc0010022 0x8d407082d50116)) (q (w 0x4d436382670092 0xac1c285ff0512 0x92c076813106d6 0xc2c087fd0382) (w 0x14b428584df0b06 0x7c2b980210212 0x7e2c380030b2a 0x762c0801d0b09)))) (q (q (q (w 0xabc0fd80ed0229 0xc44050833305fe 0x1614144808e804f 0x402014c0030b02) (w 0xa42c1402b813a 0x7c00b8021004e 0x20c00bc5890b0e 0x5c05e8014803f)) (q (w 0x8403e8003003e 0x5e03e8020802b 0x3ec02a81270299 0x2ec0564005800a) (w 0x6bc1c3854b05aa 0x2cc115824f0686 0x163c022840f012e 0x7a404982a1089a))) (q (q (w 0x161c2c18309014e 0xc2c080170022 0x13c405184970a7e 0x15cc143854f013e) (w 0x159a008c0210b1a 0xd1a00fc0030002 0xd1a013c003002e 0x9c00840298006)) (q (w 0x2dc05087b88023 0x163c3f88005001a 0x15cc2c28013053e 0x27c27e80150006) (w 0x4401080df0a9e 0xf740a281bc800b 0x5ec0d883930142 0x8400a80050023))))) (q (q (q (q (w 0x4401440058b1a 0x160028015003e 0x46010802b0bfd 0x98407580230ccd) (w 0x54007831102be 0x3e002802101ae 0x1c200fc0030b01 0xa0c07683810386)) (q (w 0xd5411881c106d6 0x17a401787fd0496 0x541eb80030002 0x142c26f858304ba) (w 0x4407080490212 0x8400f800f085e 0x5fc0534011800a 0x42f487fd0496))) (q (q (w 0x5421783d70006 0x424285858304ba 0x19dc0d180eb0366 0x35c00a80110116) (w 0x7c00780050042 0xc08285728003 0xc1a3800f0002 0x160418001802e)) (q (w 0x4c01280bd0b1d 0xc2b985810b0a 0x3aa000c001000a 0x2001c1a30cd6) (w 0x574000400588aa 0x460648000801f 0x2009c0c50001 0x113c00040158182)))) (q (q (q (w 0x7e0ec8000802f 0x2010c0f30001 0x49400040238242 0xa60e68000804f) (w 0x2015c61f0001 0x1f04000402d8e3a 0xc63728000805f 0x201bc07b0001)) (q (w 0x196c00040398c46 0xf608680008077 0x201fc1910001 0x7c400040418086) (w 0x1163e480008087 0x2025c0990001 0x2400040338066 0x63e180008013))) (q (q (w 0x1360da80f5007d 0x50c07581b3007d 0x183a01fc04d0046 0x177c00d8019005e) (w 0x6e02d80430eb6 0x183c3ad80190bbd 0x66025805b0086 0x2017c1390b01)) (q (w 0x1ec2020c0410072 0x100201fc027007e 0x1ff40e0403b8076 0x12c027814d01da) (w 0x12c02c81c68087 0x6e025801a80a3 0x6c006c0b50019 0x6600280188037)))))) (q (q (q (q (q (w 0x384045801d0b0d 0x1404f84f10b06 0x840258019068e 0x4640e8401d8faa) (w 0xd1c084852d0ee2 0xbe024802e80a7 0x8400e800700a6 0x1e0258019000a)) (q (w 0x12c00380110035 0x1614012858e800f 0x1c01040198b02 0x5c0a18170800f) (w 0x16401380010932 0x4fc1f6401b800e 0x9c00d85df0f7a 0xa54139800700b2))) (q (q (w 0x5040be81a68037 0x5c0e181710d32 0x44c1f68153006e 0x14139801b0fea) (w 0xb200dc295000e 0x19dc02280e10286 0x76003878f004e 0x7c00b81db008d)) (q (w 0x2082012c01d0042 0x940008039009e 0x96003878f003a 0x11402c80170031) (w 0x9400a8011016a 0x440284019800e 0x1d5401540278026 0x4c00a83a10032)))) (q (q (q (w 0x4a200cc007004a 0x76c2c78585067e 0xd1c010801f004b 0x5c002858d0036) (w 0x200dc019003a 0x1e3c00d800f0006 0x32000c019000e 0x440258003804e)) (q (w 0x600380210002 0x24402d816f0c25 0x13401f8017003e 0x842e981090a5a) (w 0x360038001000a 0x3e0008041000d 0x1e2414a868f0e79 0x1da2008c04b00b6))) (q (q (w 0xec0d981eb005e 0x4400f804b000a 0xfc00b800f001a 0x10c00080070f1e) (w 0x5c007800d0022 0x4010878f007e 0x140108003000e 0x133a000c0070096)) (q (w 0x1bac054803100e6 0x54c3b48229043a 0xf407584090276 0x5c01082230172) (w 0xcc01040038002 0x360008023000f 0xc2007c0e9000d 0x4602d860f0d12))))) (q (q (q (q (w 0x56435080ab0ac9 0x3b402381db003e 0x1c0407b85ef00c6 0x4400b80e50446) (w 0x4006804b0012 0x36000800f0042 0x401180d90015 0x1c007c0150026)) (q (w 0xd72003c001001a 0xff418a84470532 0x22c08b8584801b 0x341498089088e) (w 0x1a24027800b036e 0x27c27880050052 0x5c06c80110e02 0x394011800f000e))) (q (q (w 0x4025800901d2 0x159401a80ae800f 0x17bc003801f02b2 0x1c041fa80f701da) (w 0x4406c85830446 0x240748023001e 0x1e01080010096 0x2ac1c081bf0265)) (q (w 0x9400f81590d16 0x28c26083910d42 0x1fe2005c223002e 0x2c2b385cb00ea) (w 0x4400b8583000a 0x51c076858d01d2 0x12c004802302a6 0x24074800f0006)))) (q (w 0x84003804b0002 0x16c11185048007 0x12c00480230c92 0x84000800301fa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h23 h32 h59 h61 h79 h80 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1764,(R u125 Z2945 125),(R u1 Z8 1)⟩,⟨(R u14 (R u12 Z460 12) 14),(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63),(R u14 (R u12 Z460 12) 14)⟩,⟨Z963,(R (R Z2222 u111 111) u123 123),Z3756,Z963⟩,⟨(R u82 Z1328 82),Z2647,(R (R Z4067 u32 32) u96 96),(R u82 Z1328 82)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u34 Z1813 34),Z3003,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u79 Z557 79),Z2067,Z3437,(R u79 Z557 79)⟩,⟨(R u87 Z1051 87),(R Z2300 u61 61),Z3817,(R u87 Z1051 87)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2699 u114 114),Z4131,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1887,Z3117,(R u14 (R u8 Z249 8) 14)⟩,⟨(R u79 Z656 79),(R Z2112 u97 97),Z3579,(R u79 Z656 79)⟩,⟨(R u87 Z1161 87),(R u14 Z2348 14),Z3859,(R u87 Z1161 87)⟩,⟨Z1455,Z2794,Z1455,Z1455⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R u98 Z1950 98),(R Z3201 u61 61),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2171,Z3686,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1265,(R u53 Z2499 53),Z3885,Z1265⟩,⟨(R u14 Z1519 14),Z2897,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1780,(R u125 Z2957 125),(R u65 Z28 65)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u8 Z2021 8),Z3324,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z983 18),(R u12 Z2233 12),Z3787,(R u18 Z983 18)⟩,⟨Z1337,Z2656,(R (R Z4075 u32 32) u96 96),Z1337⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1836 98),(R Z3015 u114 114),(R u1 Z205 1)⟩,⟨(R u12 Z573 12),Z2083,Z3489,(R u12 Z573 12)⟩,⟨(R u18 Z1081 18),Z2309,Z3828,(R u18 Z1081 18)⟩,⟨Z1394,(R (R u53 Z2721 53) u61 61),Z1394,Z1394⟩⟩,⟨⟨Z300,(R (R Z1903 u97 97) u117 117),(R (R Z3122 u123 123) u128 128),Z300⟩,⟨(R u79 Z660 79),Z2117,Z3594,(R u79 Z660 79)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u112 Z2358 112),Z3864,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R Z1471 u61 61),(R (R Z2804 u114 114) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨Z429,Z1981,Z3220,Z429⟩,⟨(R u82 Z910 82),(R Z2193 u59 59),Z3716,(R u82 Z910 82)⟩,⟨Z1277,Z2594,Z4039,Z1277⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z2907 u119 119) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1791,Z2969,(R u65 Z125 65)⟩,⟨(R u12 Z520 12),(R u112 Z2042 112),Z3333,(R u12 Z520 12)⟩,⟨(R u82 Z1000 82),(R u112 Z2255 112),Z3794,(R u82 Z1000 82)⟩,⟨(R Z1365 u59 59),Z2679,Z4104,(R Z1365 u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1852,(R Z3092 u59 59),(R u65 Z231 65)⟩,⟨(R (R u12 Z590 12) u16 16),Z2094,Z3500,(R (R u12 Z590 12) u16 16)⟩,⟨(R u82 Z1107 82),Z2320,Z3835,(R u82 Z1107 82)⟩,⟨(R u12 Z1414 12),Z2753,(R u12 Z1414 12),(R u12 Z1414 12)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1916 34),(R u127 (R u125 Z3162 125) 127),(R u79 Z341 79)⟩,⟨(R u14 Z690 14),(R u98 Z2151 98),Z3620,(R u14 Z690 14)⟩,⟨(R u8 Z1201 8),(R u63 Z2394 63),Z3874,(R u8 Z1201 8)⟩,⟨Z1490,(R u63 (R u53 Z2817 53) 63),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z441 65),Z1985,(R u63 Z3235 63),(R u65 Z441 65)⟩,⟨Z937,Z2198,Z3722,Z937⟩,⟨(R Z1286 u81 81),(R Z2620 u59 59),Z4049,(R Z1286 u81 81)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1796 u97 97),(R Z2991 u50 50),(R u65 Z129 65)⟩,⟨(R u79 Z551 79),(R u112 Z2054 112),Z3341,(R u79 Z551 79)⟩,⟨Z1023,(R Z2273 u76 76),Z3806,Z1023⟩,⟨Z1370,Z2690,Z4113,Z1370⟩⟩,⟨⟨(R u65 Z238 65),Z1867,(R Z3096 u59 59),(R u65 Z238 65)⟩,⟨(R u14 Z625 14),Z2102,Z3574,(R u14 Z625 14)⟩,⟨(R u82 Z1115 82),Z2329,Z3842,(R u82 Z1115 82)⟩,⟨(R (R Z1443 u76 76) u96 96),(R u53 Z2761 53),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u87 Z345 87),(R u98 Z1942 98),Z3177,(R u87 Z345 87)⟩,⟨(R (R u14 Z695 14) u16 16),(R u98 Z2160 98),Z3680,(R (R u14 Z695 14) u16 16)⟩,⟨Z1235,(R u112 (R u80 Z2476 80) 112),Z3881,Z1235⟩,⟨(R Z1494 u95 95),Z2880,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63),(R u65 Z449 65)⟩,⟨Z952,(R (R Z2217 u111 111) u123 123),Z3737,Z952⟩,⟨(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),Z4055,(R u82 Z1316 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1765,Z2946,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u14 (R u12 Z472 12) 14),Z2011,Z3317,(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z967 u81 81),Z2223,Z3763,(R Z967 u81 81)⟩,⟨(R u82 Z1329 82),Z2652,(R (R Z4068 u32 32) u96 96),(R u82 Z1329 82)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R u98 Z1826 98),Z3004,(R u12 (R u8 Z159 8) 12)⟩,⟨Z558,Z2070,Z3439,Z558⟩,⟨(R u87 Z1052 87),(R Z2302 u61 61),Z3823,(R u87 Z1052 87)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u53 Z2704 53),Z4154,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1893,(R (R Z3118 u123 123) u128 128),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u79 Z657 79),(R Z2114 u97 97),Z3589,(R u79 Z657 79)⟩,⟨(R u87 Z1167 87),(R u14 Z2349 14),Z3860,(R u87 Z1167 87)⟩,⟨Z1464,Z2795,Z1464,Z1464⟩⟩,⟨⟨Z406,Z1955,(R u125 Z3208 125),Z406⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2177,Z3688,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1267,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3886,Z1267⟩,⟨(R u14 Z1520 14),Z2898,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1781,(R Z2962 u123 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,(R u8 Z2030 8),Z3325,Z512⟩,⟨(R u18 Z985 18),(R u112 Z2250 112),Z3789,(R u18 Z985 18)⟩,⟨Z1341,Z2665,(R (R Z4076 u32 32) u96 96),Z1341⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1837 98),(R Z3016 u114 114),(R u1 Z211 1)⟩,⟨(R u12 Z574 12),(R Z2086 u33 33),Z3493,(R u12 Z574 12)⟩,⟨(R u18 Z1083 18),(R u125 Z2310 125),Z3829,(R u18 Z1083 18)⟩,⟨(R u12 Z1402 12),(R (R u53 Z2722 53) u61 61),(R u12 Z1402 12),(R u12 Z1402 12)⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z1904 u97 97) u117 117),(R u127 (R u125 Z3151 125) 127),(R u8 Z304 8)⟩,⟨(R Z669 u78 78),(R u34 Z2125 34),Z3595,(R Z669 u78 78)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u112 Z2367 112),Z3866,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R Z1473 u61 61),(R u63 (R u53 Z2808 53) 63),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u65 Z434 65),Z1982,Z3222,(R u65 Z434 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2194 u59 59),Z3718,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1280,(R Z2615 u59 59),Z4040,Z1280⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z2909 u119 119) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1793 u97 97),Z2971,(R u65 Z126 65)⟩,⟨(R u12 Z521 12),Z2043,Z3335,(R u12 Z521 12)⟩,⟨(R u82 Z1007 82),Z2257,Z3801,(R u82 Z1007 82)⟩,⟨(R Z1366 u59 59),Z2680,Z4108,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1854,(R Z3093 u59 59),(R u65 Z232 65)⟩,⟨(R (R u12 Z591 12) u16 16),Z2096,Z3517,(R (R u12 Z591 12) u16 16)⟩,⟨(R u82 Z1109 82),(R u125 Z2321 125),Z3837,(R u82 Z1109 82)⟩,⟨Z1424,(R u53 Z2755 53),Z1424,Z1424⟩⟩,⟨⟨(R u87 Z342 87),(R u98 Z1932 98),(R u127 (R u125 Z3163 125) 127),(R u87 Z342 87)⟩,⟨(R u14 Z691 14),(R u98 Z2154 98),Z3632,(R u14 Z691 14)⟩,⟨(R u87 Z1212 87),(R u63 Z2396 63),Z3875,(R u87 Z1212 87)⟩,⟨(R u125 Z1491 125),(R u63 (R u53 Z2820 53) 63),(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨(R u65 Z443 65),Z1988,(R u63 Z3236 63),(R u65 Z443 65)⟩,⟨(R (R Z938 u17 17) u23 23),Z2200,Z3724,(R (R Z938 u17 17) u23 23)⟩,⟨Z1288,Z2624,(R (R Z4050 u32 32) u96 96),Z1288⟩,⟨(R u98 Z1735 98),Z2920,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1798 u97 97),Z2992,(R u65 Z130 65)⟩,⟨Z554,(R Z2060 u72 72),Z3392,Z554⟩,⟨(R u53 Z1032 53),Z2276,Z3808,(R u53 Z1032 53)⟩,⟨Z1375,Z2691,Z4114,Z1375⟩⟩,⟨⟨(R u65 Z239 65),(R u53 Z1868 53),Z3111,(R u65 Z239 65)⟩,⟨(R u14 Z626 14),Z2103,Z3575,(R u14 Z626 14)⟩,⟨(R u82 Z1120 82),(R u14 Z2336 14),Z3847,(R u82 Z1120 82)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u53 Z2762 53),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R u98 Z1943 98),(R Z3198 u61 61),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2163 98),Z3682,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1248,(R u112 (R u80 Z2479 80) 112),Z3882,Z1248⟩,⟨Z1500,Z2881,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R Z2006 u111 111),(R u63 (R (R Z3247 u59 59) u61 61) 63),(R u65 Z450 65)⟩,⟨(R u87 Z960 87),(R Z2218 u111 111),Z3738,(R u87 Z960 87)⟩,⟨(R u82 Z1319 82),(R (R Z2642 u119 119) u123 123),Z4059,(R u82 Z1319 82)⟩,⟨Z1746,(R (R Z2938 u59 59) u61 61),Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1777,Z2948,(R u65 Z24 65)⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u8 Z2015 8),Z3318,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z972 18),(R u12 Z2227 12),Z3784,(R u18 Z972 18)⟩,⟨(R u82 Z1331 82),Z2653,(R (R Z4069 u32 32) u96 96),(R u82 Z1331 82)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 Z1827 98),Z3007,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R Z562 u76 76),Z2076,Z3458,(R Z562 u76 76)⟩,⟨(R u87 Z1063 87),Z2307,Z3826,(R u87 Z1063 87)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u53 Z2706 53),Z4155,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z1899 u97 97) u117 117),(R (R Z3119 u123 123) u128 128),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u79 Z658 79),(R Z2115 u97 97),Z3591,(R u79 Z658 79)⟩,⟨(R (R u87 Z1176 87) u95 95),(R u112 Z2356 112),Z3861,(R (R u87 Z1176 87) u95 95)⟩,⟨(R Z1469 u61 61),(R (R Z2801 u114 114) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u1 Z421 1),Z1958,(R u125 Z3209 125),(R u1 Z421 1)⟩,⟨(R u82 Z906 82),Z2183,Z3697,(R u82 Z906 82)⟩,⟨Z1273,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4035 u32 32) u96 96),Z1273⟩,⟨(R (R Z1547 u78 78) u96 96),Z2904,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z1789,Z2965,Z88⟩,⟨(R u12 Z515 12),(R u112 Z2039 112),Z3328,(R u12 Z515 12)⟩,⟨(R u82 Z997 82),Z2252,Z3791,(R u82 Z997 82)⟩,⟨(R Z1363 u59 59),(R Z2673 u50 50),(R (R Z4077 u32 32) u96 96),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1839 98),(R Z3017 u114 114),(R u65 Z225 65)⟩,⟨(R (R u12 Z586 12) u16 16),Z2091,Z3495,(R (R u12 Z586 12) u16 16)⟩,⟨(R u18 Z1094 18),(R u125 Z2312 125),Z3830,(R u18 Z1094 18)⟩,⟨(R u12 Z1404 12),(R (R u53 Z2724 53) u61 61),(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u8 Z307 8),Z1905,(R u127 (R u125 Z3153 125) 127),(R u8 Z307 8)⟩,⟨(R u14 Z677 14),(R u98 Z2145 98),Z3596,(R u14 Z677 14)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u112 Z2369 112),Z3868,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R u125 Z1480 125),(R u63 Z2811 63),(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u65 Z437 65),Z1983,(R Z3229 u128 128),(R u65 Z437 65)⟩,⟨Z917,(R Z2195 u59 59),Z3719,Z917⟩,⟨(R Z1282 u81 81),(R Z2616 u59 59),Z4046,(R Z1282 u81 81)⟩,⟨(R u63 Z1566 63),(R (R Z2910 u119 119) u128 128),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1794 u97 97),Z2972,(R u65 Z127 65)⟩,⟨(R u12 Z522 12),(R u112 Z2045 112),Z3337,(R u12 Z522 12)⟩,⟨(R u82 Z1009 82),(R u112 Z2261 112),Z3803,(R u82 Z1009 82)⟩,⟨(R Z1367 u59 59),Z2681,Z4110,(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u53 Z1855 53),(R Z3094 u59 59),(R u65 Z233 65)⟩,⟨Z618,Z2097,Z3524,Z618⟩,⟨(R u82 Z1113 82),(R u125 Z2322 125),Z3840,(R u82 Z1113 82)⟩,⟨Z1429,(R u53 Z2756 53),Z1429,Z1429⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R u98 Z1936 98),(R u127 (R u125 Z3166 125) 127),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R u14 Z693 14) u16 16),(R u98 Z2157 98),Z3639,(R (R u14 Z693 14) u16 16)⟩,⟨(R u87 Z1215 87),(R u63 Z2399 63),Z3876,(R u87 Z1215 87)⟩,⟨(R u125 Z1492 125),(R u63 Z2823 63),(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R u65 Z446 65),Z1991,(R u63 Z3244 63),(R u65 Z446 65)⟩,⟨(R u87 Z948 87),Z2205,Z3733,(R u87 Z948 87)⟩,⟨(R u18 Z1303 18),Z2630,Z4053,(R u18 Z1303 18)⟩,⟨(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨Z139,(R u34 Z1803 34),Z2994,Z139⟩,⟨(R u79 Z555 79),Z2064,Z3399,(R u79 Z555 79)⟩,⟨(R u53 Z1043 53),(R Z2297 u61 61),Z3809,(R u53 Z1043 53)⟩,⟨Z1381,(R Z2696 u114 114),Z4127,Z1381⟩⟩,⟨⟨Z244,Z1880,Z3112,Z244⟩,⟨(R u14 Z627 14),Z2106,Z3577,(R u14 Z627 14)⟩,⟨(R u87 Z1156 87),(R u14 Z2338 14),Z3848,(R u87 Z1156 87)⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z2779 u50 50),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u8 Z357 8),(R u98 Z1944 98),(R Z3199 u61 61),(R u8 Z357 8)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2166,Z3683,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1262,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3883,Z1262⟩,⟨(R u14 Z1508 14),Z2883,(R u14 Z1508 14),(R u14 Z1508 14)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2008 u111 111) u119 119),(R u63 Z3265 63),(R u65 Z452 65)⟩,⟨(R u87 Z961 87),(R (R Z2219 u111 111) u123 123),Z3739,(R u87 Z961 87)⟩,⟨(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),Z4062,(R u82 Z1323 82)⟩,⟨Z1752,(R u125 Z2943 125),Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1778,(R u125 Z2956 125),(R u65 Z25 65)⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u8 Z2018 8),Z3323,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z974 18),(R u12 Z2232 12),Z3786,(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),Z2655,(R (R Z4073 u32 32) u96 96),(R u82 Z1332 82)⟩⟩,⟨⟨Z194,(R u98 Z1828 98),(R Z3012 u114 114),Z194⟩,⟨(R u12 Z569 12),Z2080,Z3488,(R u12 Z569 12)⟩,⟨(R (R Z1074 u81 81) u117 117),(R u125 Z2308 125),Z3827,(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u53 Z2710 53),Z4162,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z1901 u97 97) u117 117),(R (R Z3120 u123 123) u128 128),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u79 Z659 79),(R Z2116 u97 97),Z3593,(R u79 Z659 79)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u112 Z2357 112),Z3863,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R Z1470 u61 61),(R (R Z2802 u114 114) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u1 Z423 1),Z1979,(R u125 Z3211 125),(R u1 Z423 1)⟩,⟨(R u82 Z907 82),(R Z2191 u59 59),Z3703,(R u82 Z907 82)⟩,⟨Z1274,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4038,Z1274⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z2906 u119 119) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1790,Z2966,(R u1 Z102 1)⟩,⟨(R u12 Z516 12),Z2040,Z3331,(R u12 Z516 12)⟩,⟨(R u82 Z998 82),(R u112 Z2254 112),Z3792,(R u82 Z998 82)⟩,⟨(R Z1364 u59 59),Z2678,(R (R Z4078 u32 32) u96 96),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1841 98),Z3071,(R u65 Z226 65)⟩,⟨(R (R u12 Z588 12) u16 16),Z2093,Z3496,(R (R u12 Z588 12) u16 16)⟩,⟨(R u82 Z1103 82),(R u125 Z2319 125),Z3833,(R u82 Z1103 82)⟩,⟨(R u12 Z1410 12),(R (R u53 Z2726 53) u61 61),(R u12 Z1410 12),(R u12 Z1410 12)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u34 Z1910 34),(R u127 (R u125 Z3154 125) 127),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u14 Z680 14),(R u98 Z2148 98),Z3606,(R u14 Z680 14)⟩,⟨Z1182,(R Z2380 u78 78),Z3873,Z1182⟩,⟨(R u125 Z1482 125),(R u63 Z2814 63),(R u125 Z1482 125),(R u125 Z1482 125)⟩⟩,⟨⟨(R u65 Z440 65),Z1984,(R u63 Z3234 63),(R u65 Z440 65)⟩,⟨Z926,(R Z2196 u59 59),Z3721,Z926⟩,⟨(R Z1285 u81 81),(R Z2619 u59 59),Z4048,(R Z1285 u81 81)⟩,⟨(R (R (R Z1574 u15 15) u23 23) u32 32),(R Z2911 u128 128),(R (R (R Z1574 u15 15) u23 23) u32 32),(R (R (R Z1574 u15 15) u23 23) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1795 u97 97),(R Z2989 u50 50),(R u65 Z128 65)⟩,⟨(R u79 Z550 79),(R u112 Z2051 112),Z3339,(R u79 Z550 79)⟩,⟨(R u82 Z1011 82),(R u112 Z2266 112),Z3805,(R u82 Z1011 82)⟩,⟨Z1369,Z2682,Z4111,Z1369⟩⟩,⟨⟨(R u65 Z237 65),(R u53 Z1866 53),(R Z3095 u59 59),(R u65 Z237 65)⟩,⟨(R u14 Z624 14),Z2100,Z3572,(R u14 Z624 14)⟩,⟨(R u82 Z1114 82),(R Z2324 u111 111),Z3841,(R u82 Z1114 82)⟩,⟨(R (R Z1441 u76 76) u96 96),(R u53 Z2757 53),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1937 98),(R u125 (R Z3175 u117 117) 125),(R u79 Z344 79)⟩,⟨(R (R u14 Z694 14) u16 16),(R u98 Z2158 98),Z3641,(R (R u14 Z694 14) u16 16)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u112 (R u80 Z2474 80) 112),Z3880,(R (R Z1234 u72 72) u96 96)⟩,⟨(R u125 Z1493 125),Z2859,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R u65 Z447 65),Z1997,(R u63 Z3245 63),(R u65 Z447 65)⟩,⟨(R u87 Z950 87),Z2211,Z3735,(R u87 Z950 87)⟩,⟨(R u18 Z1308 18),Z2636,Z4054,(R u18 Z1308 18)⟩,⟨(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R u34 Z1811 34),Z2995,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u79 Z556 79),Z2065,Z3410,(R u79 Z556 79)⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z2299 u61 61),Z3810,(R (R Z1044 u17 17) u23 23)⟩,⟨(R Z1388 u95 95),(R Z2697 u114 114),Z4130,(R Z1388 u95 95)⟩⟩,⟨⟨Z247,Z1882,Z3113,Z247⟩,⟨(R u14 Z628 14),(R Z2111 u97 97),Z3578,(R u14 Z628 14)⟩,⟨(R u87 Z1158 87),(R u14 Z2339 14),Z3858,(R u87 Z1158 87)⟩,⟨Z1447,Z2793,Z1447,Z1447⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R u98 Z1948 98),(R Z3200 u61 61),(R (R u8 Z374 8) u16 16)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2170,Z3684,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1264,Z2488,Z3884,Z1264⟩,⟨(R u14 Z1510 14),Z2884,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨Z455,(R (R Z2009 u111 111) u119 119),(R u63 Z3266 63),Z455⟩,⟨(R u87 Z962 87),(R (R Z2221 u111 111) u123 123),Z3741,(R u87 Z962 87)⟩,⟨(R u82 Z1325 82),(R (R Z2646 u119 119) u123 123),Z4063,(R u82 Z1325 82)⟩,⟨Z1763,(R u125 Z2944 125),Z1763,Z1763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
