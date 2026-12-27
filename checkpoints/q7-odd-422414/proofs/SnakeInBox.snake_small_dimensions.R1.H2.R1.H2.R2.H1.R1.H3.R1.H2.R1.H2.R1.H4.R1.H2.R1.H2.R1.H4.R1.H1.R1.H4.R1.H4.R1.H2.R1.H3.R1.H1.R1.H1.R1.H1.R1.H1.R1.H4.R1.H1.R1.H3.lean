import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2542920 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1663051) (lf 14020102025498824900700) (lf 141838208024582)) (node (lf 119859250946186) (lf 14832836821) (lf 3473755) (lf 119859250946186)) (node (lf 26941189349391) (lf 15638257831) (lf 126455514972206) (lf 26941189349391)) (node (lf 8120639543) (lf 1974385) (lf 8120639543) (lf 8120639543))) (node (node (lf 11275411590) (lf 7315497035) (lf 8658067569) (lf 11275411590)) (node (lf 127005875314855) (lf 1777865) (lf 3539307) (lf 127005875314855)) (node (lf 11879702697) (lf 136905372803241) (lf 126456320278586) (lf 11879702697)) (node (lf 103916399648923) (lf 1990771) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 13691617421) (lf 12322848423588720590862) (lf 3162411) (lf 13691617421)) (node (lf 15637881001) (lf 120960977551514) (lf 3375481) (lf 15637881001)) (node (lf 133603213631667) (lf 15906726059) (lf 131956831289446) (lf 133603213631667)) (node (lf 139100906021037) (lf 68727597867123) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14161436819) (lf 1728595) (lf 3440955) (lf 14161436819)) (node (lf 1053944579064430763) (lf 1777873) (lf 3408255) (lf 1053944579064430763)) (node (lf 31339772796967) (lf 139104127393965) (lf 31339772796967) (lf 31339772796967)) (node (lf 13893181639) (lf 1135043461982617780) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 9799024774) (lf 129207314784459) (lf 139104664527069) (lf 9799024774)) (node (lf 160532187676712) (lf 14564352151) (lf 3514795) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 1044962122311188646) (lf 136351119769646) (lf 1360112928808026126)) (node (lf 12416639145) (lf 13577380161132188991568) (lf 12416639145) (lf 12416639145))) (node (node (lf 5033517067) (lf 14832738507) (lf 3350935) (lf 5033517067)) (node (lf 819750800968704134) (lf 16711885001) (lf 3375473) (lf 819750800968704134)) (node (lf 1080961229026328744) (lf 1117024664621465768) (lf 136351925076026) (lf 1080961229026328744)) (node (lf 103366643826858) (lf 1666395641519816754) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 95667109314694) (lf 14027448463) (lf 3457327) (lf 95667109314694)) (node (lf 58827831877675) (lf 8389369933) (lf 3473785) (lf 58827831877675)) (node (lf 1089973376620331187) (lf 1941613) (lf 131957099724906) (lf 1089973376620331187)) (node (lf 1548473) (lf 68727329415221) (lf 1548473) (lf 1548473))) (node (node (lf 12282159251) (lf 14295916691) (lf 3547567) (lf 12282159251)) (node (lf 4094009387) (lf 194620672491619) (lf 3539327) (lf 4094009387)) (node (lf 1396146124410372118) (lf 1135039063399170220) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 13893165191) (lf 13872528070710125068344) (lf 13893165191) (lf 13893165191)))) (node (node (node (lf 4765048839) (lf 120410416439435) (lf 139104597410012) (lf 4765048839)) (node (lf 12081004712) (lf 118761350283414) (lf 3424615) (lf 12081004712)) (node (lf 11745452199) (lf 62129454243881) (lf 119858981978166) (lf 11745452199)) (node (lf 16711622825) (lf 16175177961) (lf 16711622825) (lf 16711622825))) (node (node (lf 11476787339) (lf 14832738445) (lf 3514795) (lf 11476787339)) (node (lf 3825606697) (lf 12765561280206010400794) (lf 3482023) (lf 3825606697)) (node (lf 63225475784723) (lf 1925227) (lf 136353267253326) (lf 63225475784723)) (node (lf 1548349) (lf 134706483716275) (lf 1548349) (lf 1548349))) (node (node (lf 1225023082331226124) (lf 7583965263) (lf 3522869) (lf 1225023082331226124)) (node (lf 102816082665643) (lf 139103053766869) (lf 3375485) (lf 102816082665643)) (node (lf 4094107701) (lf 13429788193594314162220) (lf 133057014022256) (lf 4094107701)) (node (lf 178126521466952) (lf 136905641320629) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1269787) (lf 16309182611) (lf 3211591) (lf 1269787)) (node (lf 15906218155) (lf 57731273482311) (lf 1687630) (lf 15906218155)) (node (lf 100617327796375) (lf 1974447) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047028807) (lf 136904835801273) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 11208417415) (lf 1053955576194228362) (lf 1139544861982818492) (lf 11208417415)) (node (lf 56628540203047) (lf 14094483606) (lf 3359083) (lf 56628540203047)) (node (lf 3288719401) (lf 136905372803303) (lf 133053121708086) (lf 3288719401)) (node (lf 1414163272303001626) (lf 16175145137) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 7453250302387237781643) (lf 52232104534087) (lf 3522845) (lf 7453250302387237781643)) (node (lf 15637749927) (lf 121510733373595) (lf 3424627) (lf 15637749927)) (node (lf 133602945179827) (lf 1630362445917470762) (lf 131956025983066) (lf 133602945179827)) (node (lf 12685107381) (lf 134156727763122) (lf 12685107381) (lf 12685107381))) (node (node (lf 12013723795) (lf 16174948559) (lf 3473719) (lf 12013723795)) (node (lf 102816082649227) (lf 1135028616763703500) (lf 3473789) (lf 102816082649227)) (node (lf 16443154611) (lf 130307900154029) (lf 138554706460786) (lf 16443154611)) (node (lf 14228750536) (lf 139104933028021) (lf 14228750536) (lf 14228750536))) (node (node (lf 120409073868939) (lf 7852499029) (lf 3490127) (lf 120409073868939)) (node (lf 15906218125) (lf 1612345848116068390) (lf 1966192) (lf 15906218125)) (node (lf 100617260679318) (lf 1892559) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564335817) (lf 1121530463204868280) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1138823) (lf 58829979639883) (lf 14020102025498824900668) (lf 1138823)) (node (lf 981886983751221386) (lf 16443449557) (lf 3490139) (lf 981886983751221386)) (node (lf 1360113478899417126) (lf 128108608413863) (lf 128654538260526) (lf 1360113478899417126)) (node (lf 8120639541) (lf 70926084186217) (lf 8120639541) (lf 8120639541))) (node (node (lf 13422895238) (lf 6241787981) (lf 8658034801) (lf 13422895238)) (node (lf 100617059360903) (lf 2040025) (lf 3178861) (lf 100617059360903)) (node (lf 16174686383) (lf 132506789159081) (lf 128655343566906) (lf 16174686383)) (node (lf 103916399583387) (lf 64329148555347) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1171471) (lf 12322848423038629232654) (lf 3359023) (lf 1171471)) (node (lf 8560118009301034123400) (lf 120410617757850) (lf 3408249) (lf 8560118009301034123400)) (node (lf 133602945163411) (lf 130307900137643) (lf 133056342933606) (lf 133602945163411)) (node (lf 16980091061) (lf 66528306159701) (lf 16980091061) (lf 16980091061))) (node (node (lf 172051) (lf 63227623530515) (lf 3473723) (lf 172051)) (node (lf 1053937981860438154) (lf 14765719760) (lf 3441023) (lf 1053937981860438154)) (node (lf 1396146674501828646) (lf 1135039063399416012) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 15503794375) (lf 2039929) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 1105927) (lf 120410282221707) (lf 139104664527037) (lf 1105927)) (node (lf 1417385) (lf 14564253847) (lf 3162467) (lf 1417385)) (node (lf 97318524510375) (lf 1908841) (lf 138550143057966) (lf 97318524510375)) (node (lf 16711622839) (lf 13577380161132188991536) (lf 16711622839) (lf 16711622839))) (node (node (lf 9597722763) (lf 15906480331) (lf 3416479) (lf 9597722763)) (node (lf 1035923583082487942) (lf 12765570287955625001034) (lf 3408241) (lf 1035923583082487942)) (node (lf 1466419) (lf 1080992019110232232) (lf 126457662455886) (lf 1466419)) (node (lf 103366643826842) (lf 1666395641519685682) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113259295359110) (lf 13893198023) (lf 3506479) (lf 113259295359110)) (node (lf 58827831894059) (lf 14832853205) (lf 3539321) (lf 58827831894059)) (node (lf 1089971177462849682) (lf 68727060930667) (lf 133056611369066) (lf 1089971177462849682)) (node (lf 1548465) (lf 68727597867061) (lf 1548465) (lf 1548465))) (node (node (lf 12282159239) (lf 133605361361107) (lf 3195205) (lf 12282159239)) (node (lf 7315267629) (lf 15705358563) (lf 1425454) (lf 7315267629)) (node (lf 101717107957927) (lf 1974507) (lf 101717107957927) (lf 101717107957927)) (node (lf 15503777927) (lf 13872528070709319761976) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 10134610055) (lf 129207314768011) (lf 139104597409980) (lf 10134610055)) (node (lf 1368103) (lf 14497235094) (lf 3457383) (lf 1368103)) (node (lf 792729753094504590) (lf 66527500755017) (lf 126456051843126) (lf 792729753094504590)) (node (lf 1116994424628740264) (lf 16175177937) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 11476885643) (lf 8707854109071898132620) (lf 3547567) (lf 11476885643)) (node (lf 7046832169) (lf 12765570287405265141786) (lf 3539313) (lf 7046832169)) (node (lf 63225878470707) (lf 59930565173291) (lf 138552290541646) (lf 63225878470707)) (node (lf 4094124085) (lf 134706483585203) (lf 4094124085) (lf 4094124085))) (node (node (lf 1225023082331226120) (lf 7583965257) (lf 3359031) (lf 1225023082331226120)) (node (lf 102815948431499) (lf 139103053766861) (lf 3391869) (lf 102815948431499)) (node (lf 93091568025198314593337364) (lf 139104396091627) (lf 136355548954736) (lf 93091568025198314593337364)) (node (lf 1679561) (lf 139104664576213) (lf 1679561) (lf 1679561))) (node (node (lf 3959644179) (lf 133605361344659) (lf 3359055) (lf 3959644179)) (node (lf 12685025453) (lf 56631493189671) (lf 1785946) (lf 12685025453)) (node (lf 101167352135846) (lf 1925351) (lf 101167352135846) (lf 101167352135846)) (node (lf 14027399367) (lf 136905574121688) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355901063) (lf 1053962173263995018) (lf 1056863) (lf 13355901063)) (node (lf 56628003266567) (lf 1777753) (lf 3391851) (lf 56628003266567)) (node (lf 7583703087) (lf 136904835915977) (lf 136351656640566) (lf 7583703087)) (node (lf 1414163272302936090) (lf 132507057856721) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 106507) (lf 43435743043599) (lf 3178789) (lf 106507)) (node (lf 12416589993) (lf 120960977617098) (lf 3473779) (lf 12416589993)) (node (lf 102816485367955) (lf 1630362445917274154) (lf 133055537627226) (lf 102816485367955)) (node (lf 12685107373) (lf 1099011914909499570) (lf 12685107373) (lf 12685107373))) (node (node (lf 14161207443) (lf 16174948557) (lf 3522871) (lf 14161207443)) (node (lf 129205167055019) (lf 6376087631) (lf 3539325) (lf 129205167055019)) (node (lf 12685090997) (lf 139104396091597) (lf 138555109113976) (lf 12685090997)) (node (lf 1630279) (lf 1135043461982863540) (lf 1630279) (lf 1630279))) (node (node (lf 102264984453258) (lf 14564368595) (lf 3539279) (lf 102264984453258)) (node (lf 8707709976289488486540) (lf 1612345298024710182) (lf 1982578) (lf 8707709976289488486540)) (node (lf 1515577) (lf 1892527) (lf 1515577) (lf 1515577)) (node (lf 15638077641) (lf 136904768684216) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1204359) (lf 120410416455883) (lf 14020102025498824769596) (lf 1204359)) (node (lf 1279072875734843412) (lf 16443482325) (lf 3539291) (lf 1279072875734843412)) (node (lf 1360113478899417102) (lf 15504007367) (lf 131953073193006) (lf 1360113478899417102)) (node (lf 12416639157) (lf 62129722695729) (lf 12416639157) (lf 12416639157))) (node (node (lf 1138699) (lf 7315628109) (lf 3162371) (lf 1138699)) (node (lf 127005875364007) (lf 16711885001) (lf 3244397) (lf 127005875364007)) (node (lf 16174686381) (lf 136904835670185) (lf 131953878499386) (lf 16174686381)) (node (lf 102816351084699) (lf 63228563054643) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 5301985295) (lf 114912858300615) (lf 3408175) (lf 5301985295)) (node (lf 1400875) (lf 1810525) (lf 3424633) (lf 1400875)) (node (lf 133603213598867) (lf 15772442795) (lf 136354877866086) (lf 133603213598867)) (node (lf 16980091053) (lf 66528306159669) (lf 16980091053) (lf 16980091053))) (node (node (lf 434197) (lf 14698586323) (lf 3506491) (lf 434197)) (node (lf 1417261) (lf 1859683) (lf 3473791) (lf 1417261)) (node (lf 1396146674501828630) (lf 1135039063399415980) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 13490512007) (lf 13872528070710125199448) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 2617368583) (lf 129206375243915) (lf 139104664395965) (lf 2617368583)) (node (lf 1482921) (lf 14161600663) (lf 3359079) (lf 1482921)) (node (lf 11879702699) (lf 66528037642343) (lf 102266795671606) (lf 11879702699)) (node (lf 136901614297257) (lf 13577380161132188794928) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13624254603) (lf 15906513101) (lf 3449251) (lf 13624254603)) (node (lf 3288670247) (lf 12765570287955625000986) (lf 3441009) (lf 3288670247)) (node (lf 63225610018867) (lf 1117020816129196200) (lf 131955220676686) (lf 63225610018867)) (node (lf 103366643761306) (lf 1666395090623021106) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 113261375774858) (lf 936862535504150670) (lf 3522863) (lf 113261375774858)) (node (lf 58827026554891) (lf 14832853197) (lf 3187075) (lf 58827026554891)) (node (lf 1089973376486105234) (lf 68726792478797) (lf 136355146301546) (lf 1089973376486105234)) (node (lf 1515697) (lf 139104933028083) (lf 1515697) (lf 1515697))) (node (node (lf 100065692762246) (lf 16309248211) (lf 3227973) (lf 100065692762246)) (node (lf 11879686315) (lf 16242229475) (lf 1490998) (lf 11879686315)) (node (lf 101717107957911) (lf 1974503) (lf 101717107957911) (lf 101717107957911)) (node (lf 1035941177416278150) (lf 136905641238713) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 11208351879) (lf 1053962173398221003) (lf 139104597278908) (lf 11208351879)) (node (lf 56628003282983) (lf 118761350283414) (lf 3539303) (lf 56628003282983)) (node (lf 1450033) (lf 66527500754985) (lf 128655075131446) (lf 1450033)) (node (lf 1531963) (lf 16175177905) (lf 1531963) (lf 1531963))) (node (node (lf 13624369291) (lf 1695823) (lf 3383707) (lf 13624369291)) (node (lf 11879653543) (lf 121510733439179) (lf 3359091) (lf 11879653543)) (node (lf 63225610002451) (lf 59930564976683) (lf 126458467762266) (lf 63225610002451)) (node (lf 8389107771) (lf 134156727894226) (lf 8389107771) (lf 8389107771))) (node (node (lf 5570453523) (lf 14027448525) (lf 3408183) (lf 5570453523)) (node (lf 129205167038635) (lf 16980353237) (lf 3416479) (lf 129205167038635)) (node (lf 12416622771) (lf 139104127639757) (lf 138554572243056) (lf 12416622771)) (node (lf 1745097) (lf 139104664576181) (lf 1745097) (lf 1745097))) (node (node (lf 6107389979) (lf 1089990970819895442) (lf 3408207) (lf 6107389979)) (node (lf 15906250925) (lf 1612345848116297798) (lf 1884262) (lf 15906250925)) (node (lf 101167352135830) (lf 1925327) (lf 101167352135830) (lf 101167352135830)) (node (lf 14564270279) (lf 136905574121656) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 13356032135) (lf 1679437) (lf 25636634718) (lf 13356032135)) (node (lf 100617059377319) (lf 8120901717) (lf 3441003) (lf 100617059377319)) (node (lf 7583703085) (lf 136904835915945) (lf 138550679928886) (lf 7583703085)) (node (lf 1414162721943142426) (lf 132507057660081) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 368653) (lf 12322848423588720623686) (lf 3309861) (lf 368653)) (node (lf 15637815465) (lf 990912328639266970) (lf 3539315) (lf 15637815465)) (node (lf 133603213615283) (lf 1630361895557480490) (lf 136354072559706) (lf 133603213615283)) (node (lf 16980091067) (lf 133605831098546) (lf 16980091067) (lf 16980091067))) (node (node (lf 12013756563) (lf 16174948553) (lf 3359035) (lf 12013756563)) (node (lf 129205167022219) (lf 1810649) (lf 3359103) (lf 129205167022219)) (node (lf 16443187381) (lf 139104396091565) (lf 16443187381) (lf 16443187381)) (node (lf 56630151012359) (lf 1117027414004367540) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 119857170497674) (lf 14832804051) (lf 3359067) (lf 119857170497674)) (node (lf 1433647) (lf 15638257891) (lf 2031736) (lf 1433647)) (node (lf 3825655861) (lf 1695919) (lf 3825655861) (lf 3825655861)) (node (lf 15638143177) (lf 2072701) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1204363) (lf 113813212455051) (lf 14020102025498287898684) (lf 1204363)) (node (lf 1279072875734843404) (lf 14564352199) (lf 3318163) (lf 1279072875734843404)) (node (lf 1360113478899384334) (lf 15504007335) (lf 133052584837166) (lf 1360113478899384334)) (node (lf 136901614297269) (lf 62129454063665) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 5033287691) (lf 14027432139) (lf 3187075) (lf 5033287691)) (node (lf 127005875298439) (lf 16711885013) (lf 3342701) (lf 127005875298439)) (node (lf 16174686377) (lf 1117024664621465800) (lf 133053390143546) (lf 16174686377)) (node (lf 846779546229620890) (lf 1666395641519816786) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 113811198697611) (lf 14027448519) (lf 3440943) (lf 113811198697611)) (node (lf 58827026571307) (lf 8389369947) (lf 3449251) (lf 58827026571307)) (node (lf 837769598330101906) (lf 1062978719843958954) (lf 138553901154406) (lf 837769598330101906)) (node (lf 1135011022429913260) (lf 68727329415253) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 1237015) (lf 16309199059) (lf 3522875) (lf 1237015)) (node (lf 3288703019) (lf 63229100089443) (lf 3506559) (lf 3288703019)) (node (lf 1396146674501730326) (lf 1080994218401956012) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15503843527) (lf 13872528070710125199416) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 4764852231) (lf 129207314800843) (lf 139104127525053) (lf 4764852231)) (node (lf 1482925) (lf 14497235142) (lf 3408231) (lf 1482925)) (node (lf 11879702695) (lf 62129454243913) (lf 113261912113206) (lf 11879702695)) (node (lf 16711622837) (lf 13577380161131920359472) (lf 16711622837) (lf 16711622837))) (node (node (lf 10403045515) (lf 15906611405) (lf 3482023) (lf 10403045515)) (node (lf 3825541159) (lf 12765570287955624935450) (lf 3457393) (lf 3825541159)) (node (lf 63225878454323) (lf 1117024664621220008) (lf 133054732320846) (lf 63225878454323)) (node (lf 102816283967642) (lf 134706483716307) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 113261375774854) (lf 1712209) (lf 3391797) (lf 113261375774854)) (node (lf 10994520702001000833034) (lf 16980353243) (lf 3219847) (lf 10994520702001000833034)) (node (lf 4094074931) (lf 68726792478765) (lf 138554169589866) (lf 4094074931)) (node (lf 12617973936) (lf 136905641320661) (lf 12617973936) (lf 12617973936))) (node (node (lf 5973155849) (lf 14698569875) (lf 3293509) (lf 5973155849)) (node (lf 12684992683) (lf 16242262243) (lf 1523770) (lf 12684992683)) (node (lf 101717107859607) (lf 1974479) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436416071) (lf 136905641107641) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 13355835527) (lf 981897982156300426) (lf 139104060407996) (lf 13355835527)) (node (lf 56628540153895) (lf 14497136790) (lf 3342697) (lf 56628540153895)) (node (lf 3288719405) (lf 13282196226605859799080) (lf 131953610063926) (lf 3288719405)) (node (lf 1414163272303001642) (lf 16175145169) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 13624500363) (lf 44535523139655) (lf 3522833) (lf 13624500363)) (node (lf 12416524455) (lf 121510733439131) (lf 3391859) (lf 12416524455)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 128657491050586) (lf 102816619602099)) (node (lf 8389107765) (lf 134156727894194) (lf 8389107765) (lf 8389107765))) (node (node (lf 10403111059) (lf 14027448521) (lf 3424567) (lf 10403111059)) (node (lf 129204227498123) (lf 16980353229) (lf 3441021) (lf 129204227498123)) (node (lf 12685058227) (lf 139104127639725) (lf 136355683172466) (lf 12685058227)) (node (lf 1745101) (lf 139104933028053) (lf 1745101) (lf 1745101))) (node (node (lf 120409073868947) (lf 6241820755) (lf 3457359) (lf 120409073868947)) (node (lf 15906349229) (lf 1612345848116297766) (lf 1917034) (lf 15906349229)) (node (lf 101167352037526) (lf 1925295) (lf 101167352037526) (lf 101167352037526)) (node (lf 15638012103) (lf 136905573990584) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 335881) (lf 6241755211) (lf 8658067577) (lf 335881)) (node (lf 100616656707719) (lf 1777877) (lf 3457387) (lf 100616656707719)) (node (lf 11879702701) (lf 136905372803273) (lf 119859250413626) (lf 11879702701)) (node (lf 103916399648939) (lf 1085497268139327664) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 112711552835723) (lf 12322848423588720623630) (lf 3326245) (lf 112711552835723)) (node (lf 12416524425) (lf 120960977617050) (lf 3252619) (lf 12416524425)) (node (lf 102816619585683) (lf 15906726091) (lf 128658296356966) (lf 102816619585683)) (node (lf 139100906021045) (lf 2007157) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14161240211) (lf 1080978823360118984) (lf 3391803) (lf 14161240211)) (node (lf 837765199746654346) (lf 1810641) (lf 3383707) (lf 837765199746654346)) (node (lf 16443220149) (lf 132507057627309) (lf 16443220149) (lf 16443220149)) (node (lf 1468216364308684806) (lf 1135041812513849524) (lf 1468216364308684806) (lf 1468216364308684806))) (node (node (lf 119859250946194) (lf 16443416787) (lf 3391835) (lf 119859250946194)) (node (lf 26941189349415) (lf 128108608643271) (lf 2064508) (lf 26941189349415)) (node (lf 66524279136309) (lf 1080992568866095278) (lf 66524279136309) (lf 66524279136309)) (node (lf 8560262142083443769480) (lf 68727329366077) (lf 8560262142083443769480) (lf 8560262142083443769480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7622aec26d051d 0x137c246455f83f2 0x15862638446891b 0x12b22b1c4c70989) (w 0x110a262c4c5098e 0xc341f2444389be 0x10d426e841c8acb 0x15a626f84dc8acf)) (q (w 0x159417a848d0981 0x137c22e456b861a 0x11bc243843c88bb 0x124a2b6c1d10112) (w 0x15c617d856f885e 0x13022b9c0b702e9 0x15d620e85698ad2 0xaea107c20f0575))) (q (q (w 0x89c2af457784da 0x15e626f84a88abf 0x1741de44dd89ba 0x15f604c81028af7) (w 0x10722bfc4430951 0x32c08244e789ce 0x160e27584ef0b03 0xf822c2c1450011)) (q (w 0x7e414b458782ba 0x13141c5458983e6 0xd2c186858b87d6 0x104a2c7c41f0b1b) (w 0x41a2c8c0ef01e2 0x10d42684593888e 0x11de25884768b2b 0x112c23cc48908f1)))) (q (q (q (w 0x165e21684568897 0x119223ec4df08f9 0x135422f44318862 0x10c6218848288cb) (w 0x107223ec47d09a1 0xb540ec44e389c6 0x10bc224459985ae 0x204003807e8b37)) (q (w 0x20612a81d880ff 0x13922cec4df08a5 0x112620e84490962 0x10cc226459f820e) (w 0x168616981d8889b 0x2422d1c4d509a5 0x47c04845a58172 0x224214843e8b4f))) (q (q (w 0x10fe1e683f68853 0x6ec0e780ed0351 0xfec1e885a48b53 0x6f40d545a587ee) (w 0x16b613782928b57 0xeda2d7c123039d 0x135423f45b1879a 0x16ce20f84fe88ff)) (q (w 0x115a2dac3cd07e5 0xa8c1fd45618ac2 0x16e610882ba8b6f 0x13da2ddc30d05f1) (w 0x16fe27d85bd85ce 0x17060dc81370351 0xda2257c42f095d 0x137c24c45c3845a))))) (q (q (q (q (w 0x66a2e2c4c10933 0x64a2e3c1b50196 0x12e22e4c08b011e 0x118623084b9898e) (w 0x12f226fc4df0969 0x135422a45cb8866 0x4ac0d445cd896e 0x12d22e7c1b1018a)) (q (w 0x165620284b58b2a 0x17460aa815b0355 0xf9c20085a30985 0x4242b081628ba7) (w 0x10ec26684248bab 0x3342ebc0890002 0xf0427e40cd818e 0x12de26a84b68bb3))) (q (q (w 0x13fa2edc4df0981 0x109400045d98bb2 0x168c2554001884e 0x109e1e083aa884b) (w 0x117c2eec4d50889 0x177e0e381ce88bf 0x178629480cb0a11 0x672148c1db0521)) (q (w 0x10cc23345e38266 0x119e04c82fa8867 0x116222ec45d09a1 0x17341d545e5885e) (w 0x179e2bf81068b9b 0x11ca2f4c30d07d5 0xefc20844738af2 0xb4616885a08af3)))) (q (q (q (w 0xafa2d0c28307b9 0x12c424f45eb80ee 0x17962f284928bdb 0x105c208815f07b9) (w 0x17c609981988bdf 0x126a2f9c0cb0675 0x17de22a85f589aa 0xd9a2fcc189039d)) (q (w 0x10cc0cb439d873a 0x15fe2bf81048bf7 0x58a2eec5dd0935 0xa1420b45fd8132) (w 0x180612c82e28bff 0x17a2301c1bd0829 0xd2c20345e98836 0x78414f81d88c0b))) (q (q (w 0xa5a303c2990526 0xbea304c2a103c2 0x126c248833d0472 0x1114223842b085a) (w 0x10ae17380cb0212 0xe3224dc26d0585 0x131c248460b8696 0x131e2b980aa8923)) (q (w 0x7622b9c2cd03b1 0x74126460d8502 0x172c1d6460f802a 0x15c14945cb88b6) (w 0xbdc199838a8c23 0xa840ec46138206 0x7a414c4615853e 0x89c0f981d88c2f)))))) (q (q (q (q (q (w 0x76230cc2e3052e 0x176c1f4461b8552 0x187e30a82e28c3b 0xf041f485db0755) (w 0x188e13e81d88c43 0xfcc1fd815d07bd 0x15ce16585728c4b 0x12a2122c245051d)) (q (w 0xefc1f946278b3a 0x13441c584010616 0x184a314c41b0952 0x10bc25484470926) (w 0x115c22c8435085a 0x604186816708a6 0xcaa216c0990836 0x10be1f983f70182))) (q (q (w 0x20221ac5ed0675 0x131c0bc408184ae 0x115e13e828e88a7 0xbaa249c247051d) (w 0xf82309c37b06ee 0x762315c40d02be 0x5040bc462d84ba 0x18c60dd81ac8c5f)) (q (w 0x662319c2830821 0x82416046358866 0xa141da463785a6 0x18ee13582bf0c73) (w 0xfda31ec2cf0829 0xafa31fc3f30182 0x1ea320c2c30452 0xef2321c05d0342)))) (q (q (q (w 0x15a41f446458282 0x191e1e08569883a 0xaac324c47f09c1 0xa8c149464b883a) (w 0xaec01a82188c9b 0xecc1ee464f857e 0xd2c19b465182b2 0x186e153861a8ca7)) (q (w 0xfea316c25b0c59 0x12c42404655839a 0x80c19e82ab093e 0x5640af81a8893f) (w 0x195e0a083b68963 0x19661df812b0771 0x107232dc0b50155 0x1354270465d89c2))) (q (q (w 0x1004269c41d09a6 0x197e268840289c3 0xfca330c24f05c5 0x10cc274439b8736) (w 0x199626283888cc7 0xa4a22dc46908b5 0xa3a00dc28f0036 0xa3a333c01b03da)) (q (w 0x6341fd46698536 0x19b6151842e8cd7 0xb8a337c2a305c5 0x15d42b246718536) (w 0x19d600c80aa8ce7 0x19d233bc17302ea 0x19d60b98175011a 0x19e6117822d05c5))))) (q (q (q (q (w 0xe6c171467b83b2 0xfae2ba83ea8737 0xbd226ec4dd0839 0x6240b9467d861a) (w 0x11b623681d08cff 0x1a061c484250801 0xfca341c31907e5 0xf34208468584fe)) (q (w 0x82416682ba8d0f 0x1a2e05c832a8d13 0xf82237c46f03a1 0x1a361da83bd02b2) (w 0x120a347c2a30ccd 0x1e416144838912 0x198e331841c8913 0x5ca348c29f0ccd))) (q (q (w 0x198c0cc46938126 0x1a5616a84108cc7 0x192620e86490559 0xbda34bc1e7051d) (w 0x62c1fb46998126 0x18ae142862a8d37 0x15aa2b2c4230ac9 0x10ec044456b8846)) (q (w 0x22621e80888877 0x54a21ec44f02a5 0x11ac0e8415388a2 0x113e274841c83a3) (w 0x10f220ec4e50839 0x11a421b443d89aa 0x10e62348438886f 0x122a0a9c46902a5)))) (q (q (q (w 0x13342204451899a 0x74626781d08883 0x11ba234c4bf08d9 0x9fc328446b890e) (w 0xe76116839c88db 0xfca237c22905c5 0x1641494487872e 0x12fe101864a8917)) (q (w 0xc4e18983150ad9 0x114a266c03301c5 0x1f2267c00500b6 0x38a26ac1ab0066) (w 0x17c0d781ab01de 0x13741c640ef800e 0x13a613e863889cb 0x18e61db827f0779))) (q (q (w 0x192e20a80f706cd 0x11f415746518d2a 0x6d41638075080e 0x1a761e786828d2b) (w 0xee234fc4250805 0x8b433746a184c2 0x1a960de84168d47 0x15da272c34b09c9)) (q (w 0x2d40b946a7844e 0x1aae11382ba8d53 0x1a9e16686a70cdd 0x1012356c1eb0531) (w 0x11f415646af8b46 0x63c0c8809088fb 0x11f623e84048d63 0x90a357c6af0cb9))))))) (q (q (q (q (q (q (w 0x97c17146b388ee 0x1ade03382968d6b 0xb9c2b285c50ca5 0x99433345c58782) (w 0x1aee02b80088d73 0x104235ec4dd0711 0x1afe1eb864b8c96 0x1b060bd83bf07ed)) (q (w 0x133a361c18b07f5 0x6e40d644cf80c2 0xa62363c14b0d8b 0x8b42f746c983b6) (w 0x76c130828e8d97 0x1b3e02182428d9b 0xaaa368c1c30121 0x10a425346d38406))) (q (q (w 0xa061408632894f 0x17ba319c1db0d9d 0xd2c20042818502 0xa3c02d82748d9f) (w 0x1b5e0fb86d5852e 0xa0c36cc2670769 0x1b661e986d88db7 0x86236ec3d5076d)) (q (w 0x1ac35646df8456 0x1b8e0ed82968dc3 0x87e112821f066d 0xa3a112c429092d) (w 0xf04367442983c6 0x1e410982c0892f 0x6bc0e080e28d9f 0x1b9e0de81ac8dcb)))) (q (q (q (w 0x19d61f085870ce9 0x52a374c1eb052d 0x1b1c0d746eb82ae 0x1bb60f282968d8f) (w 0x3ba377c1e503b1 0x3b426640ef80c2 0x7cc36a46f18356 0x5040b946f383aa)) (q (w 0x1bde0c581ce8deb 0x53237cc35b0821 0x1bee0bc817702aa 0x1ba206fc03301bd) (w 0xa1431246fd80d6 0x75418f86248dff 0x1c0e1ef83f68e03 0x6405b816f0151))) (q (q (w 0xfd2054c2970612 0xfea0b7c3d9030e 0x105a382c1e30152 0x1052383c3570382) (w 0xd1a384c3d9037e 0x18dc1aa84170346 0x1740a546378412 0x102c385c1a9035a)) (q (w 0xdcc176470d8682 0x7540fd86248e1f 0x10ec22080ce8e23 0x138c25c83a6819f) (w 0x1c4e09f81788883 0x19aa38ac15f07bd 0x6441fd4717863a 0x89c114866e8e33))))) (q (q (q (q (w 0xcac04683de8e37 0x9ce13983bc8e3b 0x1c7e117822b0575 0x186a343c2d30d0d) (w 0x6aa390c26d0e3e 0x1c8434347238282 0xd7420946878c36 0x1c9626e838e8e43)) (q (w 0x19da393c1bb039d 0xc03647298282 0x1cb605e832a8e57 0x1cbe0ea83d7085d) (w 0x83a398c3570825 0x762399c28504fe 0x4b41d446bf8d7e 0xd542f747358792))) (q (q (w 0x78436a473783b2 0xf04202473983aa 0x7460e884708e77 0xbda238c1c50da1) (w 0xf9a04bc315012e 0x8a4306416182c2 0x9c40348292862b 0x504263862e8da3)) (q (w 0x1cfe0ab81468e7b 0x188a3a0c145035d 0x16c34b46238452 0xeaa0f3c1e7052e) (w 0xd6c2f74743877e 0x75c1b3474583ae 0x784138828e8e8f 0x10c6218819a8e93)))) (q (q (q (w 0x1cda3a5c1e1051d 0x10c12647378b32 0x1d3e09581728e9b 0xfda3a8c7390b31) (w 0xaa42cc475387b2 0x1d5e1ea84148eab 0x66a3acc2a10b31 0x4cc31a475b8866)) (q (w 0x1d7607a84128c6b 0xf7a3afc115039d 0x1d8e1fa87618506 0x1d9600c805b0011) (w 0x223b3c0db035d 0x6d420347698066 0x1db616a84168ed7 0x1dbe160805f0575))) (q (q (w 0xeda3b8c1450355 0xa5a3b9c13d07a2 0x1740d44775802e 0x46c0824777835a) (w 0x1dee03a85c68ef3 0x6d42e3845d0c09 0x1bfe37f83f288bb 0x1c76312871d085d)) (q (w 0xe323bec1590295 0xa5a3bfc4a90692 0xbea3b2c28f0eca 0xce217dc1670bca) (w 0x17b41c582f701fe 0x3fe20d84af0ade 0x15fa2f2c44d0209 0x51a2bfc60b0196)))))) (q (q (q (q (q (w 0x1e061de83b502b2 0x7b22bdc2710af5 0xa64149878383ea 0xef23c3c26f0f0b) (w 0x5641de478984da 0xef23c5c26d076a 0x1e36136878b028e 0x1b1a3c7c1cd0225)) (q (w 0x86415e479181b2 0x1e5622f819a8f27 0x7a430b827b052d 0x117e22f81968f2f) (w 0x177419d4799820a 0x7622eec1050677 0x5340ba479b83c6 0x1bec055808d016e))) (q (q (w 0x26c04a85d6816f 0x1e7e17383a68f3b 0xe2a230c4610755 0xfdc18583bf0d3e) (w 0x7440ef469f87f6 0x77e226810283a3 0x1c9a3d0c13302c5 0x7dc14b47a3824a)) (q (w 0x7241fb47a583fa 0x1ea620687148f4f 0x3e607880f90071 0x12e40b286c10755) (w 0x4cc22f46c18b2e 0xa4c00b87828f57 0x8bc1a347838532 0xda23d6c2090582)))) (q (q (q (w 0x5437d436981ee 0x117c08447af816e 0x1b8e14d86e288bf 0xb02372c6e50355) (w 0x3d41b347b1858a 0x1ed60e784130f67 0x40c0cb80930e9d 0x105a3a7c44d0866)) (q (w 0x3ec04847b786c2 0x1eee1a584028f73 0xee01d803d0bad 0x104a01ec2e70751) (w 0x11427847bd837a 0x1f06128838e8f7f 0x73a3e1c4490211 0x2642cf47c5833e))) (q (q (w 0x1f1e16682c08b3f 0x17f427547c98412 0x1f2e13683b48bfb 0x3ea3e6c4210711) (w 0xda40d640fb8376 0x17ee2fd844e86d3 0x9d22d3c1210b4d 0xf723e7c2b704fa)) (q (w 0x161a3e8c413050a 0x6a23e9c3b70c72 0x1f4438347d582b6 0x1c2a383c1c106ae) (w 0x17fc1ee47d18382 0x8bc1b883668bff 0x164420a841301c6 0x1f560aa87d48faf))))) (q (q (q (q (w 0x104a1edc5ff07b5 0x184c1db45ff86c2 0x1a5610186948fb3 0x1f6e33785b505b1) (w 0xea3eec7a50659 0x80c11e401f803e 0x1f8613887848fbf 0x8623c7c1a50f1d)) (q (w 0x120210cc2c30c82 0x1ace15581db0d66 0x7623f1c0a302f1 0x52c0d5426984d2) (w 0xf0429d47e58ba2 0x1f9e1ca84128a77 0x1fa61b5836d05d5 0xd9a3f5c3cd0825))) (q (q (w 0xefc35047ed845e 0x74c0ea82d88d43 0x1fc61a584f68fdf 0x1fb620987ed0829) (w 0x1fce149801b00d9 0xfdc3fac1fd0d15 0x1a2c1fd47f787ea 0x1fdc1ef828303aa)) (q (w 0x1fee186838a8ff3 0x105a3fec1bd039d 0xd403d47ff8b32 0xe7c1b6832c9003) (w 0xf640df8412865b 0x20160c783f69007 0xb8a403c1910ff9 0xe6c20c48098c5a)))) (q (q (q (w 0xf64402439b8b32 0x203610184f29017 0x13da407c203055d 0x7b2408c34b06ea) (w 0x204e13a86d5000a 0x1af6210834b0d79 0xfc406081fd065d 0x20560658338865f)) (q (w 0xef240bc2c5082d 0x62c393481984e2 0x20760c581729037 0x207e1b783790655) (w 0x15c617385710839 0x5641d980610299 0x7540eb825e9043 0x1894412c2e31047))) (q (q (w 0x208414948278dfe 0x20a60c5869b02ea 0x199a415c4b50805 0x73a416c28f03ee) (w 0x532417c11f038a 0x20c60bb817300b2 0x75c16a83670831 0x1b3636682b29067)) (q (w 0x494048423d847a 0x7dc1fd4835824e 0xb3430a4837851e 0xe7607a839c9073) (w 0x1f3a3d4c2850f51 0x108430547cf80be 0x1cee20f873a8c17 0x1f8a302c4210c09)))))))) (q (q (q (q (q (q (q (w 0x7e437947e380d6 0x1c1e04787068de7 0x117241bc2a5106d 0x108c339445d8842) (w 0x191e20f86468ce7 0x1a0224fc2db093d 0x108434f46818842 0x134001804e8d3f)) (q (w 0x13e1528738809b 0x18da24bc423092d 0x1c3c8463785a6 0x12fe16d84be8f23) (w 0x1f6a2bfc4210afd 0x3c41b347db8546 0x20f60ae81ce9077 0x20fe0de81b907c1))) (q (q (w 0xeda420c5c90e4d 0x1bea421c63907c2 0x1403d48458146 0xb9c17b48478006) (w 0x6140e181ce9093 0x21360c281ce9097 0x2aa427c61b0d35 0x5da055c14d000a)) (q (w 0xa241da48518026 0x2156034800890a7 0x215e2a3830d0ab5 0x7540eb827d0d69) (w 0x216618c83f48d6b 0x216e1fa815902e9 0xc2c18683f509f9 0x150c186855690bb)))) (q (q (q (w 0x21860c2809090bf 0xeea431c2030679 0x9fc1494865877e 0x21a61b784f090cf) (w 0x1912435c1251035 0x6aa436c7e90512 0x13340d5486f80ae 0x21c60dc808f0b82)) (q (w 0x17e2439c2cf0d49 0x5043e945f9824e 0x21de170839e90eb 0x21e642180a105d5) (w 0x54a43dc36d09e9 0xf6c390415380ca 0x19941f3487d86ba 0x1ca405a86f48ccb))) (q (q (w 0x44c0b581a88e53 0x21fe09b809082d7 0x220608885c10121 0xf7a441c11f0e4d) (w 0x12d41d6488584fe 0x14ba443c60505ce 0xf042a8452f84a2 0xb1c29e48898aaa)) (q (w 0x170408581ce9117 0x3a4067410b8372 0x14641e0851a81d3 0x223610286148a33) (w 0x223e0c88121039d 0x1ddc0d6803500f9 0x224e142871c9123 0xea44ac30d07cd))))) (q (q (q (q (w 0x21c042806300ca 0x18e136801a8077 0x1222042c3bf0f95 0x109430540878426) (w 0x12263878346884b 0x5d2387c1410351 0x640ba489780d2 0x5d244cc1410dea)) (q (w 0x6600c809f10fe 0x104a44dc37309ed 0x1f3c20a489d87b6 0x7d4306489f88da) (w 0x10540fac2930532 0x35438787068c1b 0xde427847078376 0x22743a383dc9143))) (q (q (w 0xae444847478fda 0x5600a88508573 0x21460fd81f907f5 0x22460a0813707bd) (w 0x228e3a380f51139 0x5d40bb80a110fd 0x229e25a873a914b 0x134e20f84d30e75)) (q (w 0x134415686a10809 0x1a8627385670906 0x22a62df830d05ed 0xc843b1c7630d85) (w 0xfd43b083fa9157 0x22be0998164915b 0x6aa415c82b0751 0x1e5408248b1837e)))) (q (q (q (w 0x984230819c8f2b 0x118616082bb00e2 0x143a459c1890121 0x1602287c52b0132) (w 0xfea19dc0cb0676 0xe641ca841705ba 0x7140484399839e 0x22de2388398916b)) (q (w 0x21da45cc3cd07e9 0xc841fa83fb0816 0xe661cc88b7024e 0xfc41cd48778392) (w 0xe7a1f8c3ed063e 0xfc420b81cd05be 0x20221f8c39910ee 0x186c1f983d70812))) (q (q (w 0xe6a43bc3f106b6 0x21dc1f6831f0392 0xe641f8835b0c36 0x20542fb81628733) (w 0xe6e09982e70132 0x13c21f8c1bd0351 0x15843d045f785b6 0x13d427d80990206)) (q (w 0x414225823e8ac3 0x77e0ef844e8897 0x9b432081f5057d 0x7dc0fe855c90ef) (w 0x7cc0fc855c916f 0x24108882c9177 0x15741dc82ff00b2 0xc5414284e900c6)))))) (q (q (q (q (q (w 0x21dc24d88b703b2 0xc5613682bf0c82 0x1b7224dc4210839 0x35438748bd827a) (w 0x230600c8176917f 0x1ee238cc31d0e31 0x1c3a461c0310056 0x37a462c1bb01a6)) (q (w 0x37e1a3863706ee 0x18de210825109c9 0xf9a218c431055d 0x17b419c45758aea) (w 0x23261a5849b118f 0xbda3adc75b089d 0xcd415748cb8626 0xefc23e42af880e))) (q (q (w 0xf44402433584c2 0x20161a4881688fb 0xb8a2bac30d0ae9 0xf3420a48178102) (w 0x233e2118894919b 0x182a2fdc0cb0bf5 0x114417448d18236 0xb4420a42e98876)) (q (w 0x114606581968877 0x1fe2464c2e71191 0x104a469c7f702b2 0x1cb246ac15d02b6) (w 0x1cb621f88b903fa 0xf6419581fd07ed 0x4e436e416f82de 0x129e253835091af)))) (q (q (q (w 0x56e0ab815b02e5 0x20c22f9c2030be5 0x32c3ca48d9813a 0x76419283fa8f2b) (w 0x2376142889091b7 0x1dda3d4c7a907ed 0x1b7a46fc00701c6 0x198a1a1c0370686)) (q (w 0x28441846df8256 0x238e18c83fa91c3 0x1f2472c87f0ced 0x22c2473c003000a) (w 0x242458c09110fe 0xf5c1fb48e982b2 0x17862f0854c91d7 0x198a476c89107ed))) (q (q (w 0x26427a48ef8266 0x23ce1e883f691e3 0x236a47ac13d0355 0x17c0d548db8e5e) (w 0xf461e883f491ef 0x212247cc0ed0121 0x49c04848fb8132 0x23fe0de874711fb)) (q (w 0x1532480c1c510f9 0x240e29f8549112a 0x241604781c30fd9 0xa52483c11b09f1) (w 0x241c0834295875e 0xeda485c44d1213 0x23c094490d82be 0x15fc27c490f811a))))) (q (q (q (q (w 0x117a488c4ef09fe 0x4940e7445f8196 0x24560c387529227 0x207a0adc15b1061) (w 0x23c480481f83fa 0x22fe0dd88be9203 0x193a36dc6db0d19 0x161e2c381d7050a)) (q (w 0x1a6c1fa82a50655 0x3d40e749178316 0x35e06b834701ee 0x21e604688790cfd) (w 0xbaa48cc06b0011 0x62c43a891b860e 0x24760a081750c5e 0x245a48fc0691231))) (q (q (w 0xaf248bc37306d6 0x216c3b149218402 0xdd43c2485b8316 0x155432385509247) (w 0x17844648552924b 0x156c2ab85450a9a 0x232604688e08bc3 0x23860c5886b11c9)) (q (w 0x154a438c13710e1 0x7f43814925924a 0x4dc3b1832b03aa 0x22aa381c18b0cee) (w 0x244a455c189011a 0xadc4734913838a 0x1d763ae87ec924f 0x214e1e68853087d)))) (q (q (q (w 0xfaa398c1c50e61 0x2d40e74929861a 0x193a495c1730cee 0x105c1ee836104fe) (w 0x5640a6492d882a 0x1cc248bc677122e 0xf6e0e2835707b6 0x219e2d0886707b9)) (q (w 0x105411581c506cd 0xa2c2d0824d0502 0x62444c8008925f 0x235c3228091099e) (w 0xcc1bf88bf068a 0x6f438781410356 0x1a944938008868b 0x227c433860c917f))) (q (q (w 0x3c40d486e702da 0x1d1c44e87fd06c2 0x2d443f460d9146 0x219e3fe817502ee) (w 0x249e33b81390121 0x3f448387bf0b05 0xdd417588529263 0x4ac3c484f29267)) (q (w 0x6c43ad85fb00ea 0x13dc09380cb039e 0x244c1b587e9124e 0x22fa489c4ef01fa) (w 0x19140d580f100be 0x6f40a088c50e1e 0x22fe07a812880bf 0x57e487815f0ded))))))) (q (q (q (q (q (q (w 0x2316065874f089d 0x249e08d84dd0f81 0x22c05e81c70ded 0x24de3fc8830926b) (w 0x20c2392c30d0e49 0xf2055c6770156 0x24e62a885491112 0x150c29f83c10f75)) (q (w 0x2423ddc5410a8e 0x5041b985a910e2 0x138249dc6f50142 0x1e8c472493d8696) (w 0x24fe108800891cb 0x23424a0c0fd06fd 0xc1c3e948d1895e 0xb6c3ef430782f2))) (q (q (w 0x1f7e1cc89008fa7 0x21ba1edc08f07b5 0x108c3fd486f80b2 0x22ae1cc88aa8ff7) (w 0x21f2328c2d50ca1 0x9ec35a487d811e 0x1ad60c5876284f7 0x203a15cc2b90359)) (q (w 0xf4c32842db85b6 0x7e60fc87108ca3 0x1392085c1850215 0xd5406f44e58842) (w 0x1c9c076863081bf 0x154c49c85408e23 0x203e07880908ec7 0x24060e1890f1099)))) (q (q (q (w 0x7d249cc0ed01c5 0x6243fe49438f9e 0x251e0e48174928b 0x203c07888ff1289) (w 0x23fe0de889d0dce 0xf7417187331045 0x1cce167863d0b42 0x15c02f891b02f1)) (q (w 0x3c435282cf00fa 0x1c3c0d5803301c6 0x200248dc1bd0282 0xef415f82bb0286) (w 0xe2c40884f0928b 0x204627f89070f82 0x24da330c2c50cc1 0x231249bc84f02be))) (q (q (w 0x231627b84ef120e 0x13761a584dd0ff5 0x85a212c425092d 0x134a4a4c48906ea) (w 0x191c42b494b858e 0x6e4048464787d6 0x23405e86b4929b 0x117603a845c8d6b)) (q (w 0x13163fd84c50ac9 0xfae1f5864710bd 0x191e2a381b50f75 0x100c29d82c7080d) (w 0xfae1f589248a77 0x198635e86610c09 0x19da129c25308d5 0x50443a837110f2))))) (q (q (q (q (w 0x2042235c36b05d6 0x137427b485f8952 0x13f427c84f509fe 0x1a6634c817289bb) (w 0x2bc014815101d1 0xcdc19c840307ce 0x12642d1856305ee 0x12a425584ad091a)) (q (w 0xd2c17383c10716 0x14042838503061a 0x2be28285090a16 0x546275890709b9) (w 0x13f42b3830d10bd 0x204226ec4f909ea 0x13e427e84f5061a 0xf9c03783e490bf))) (q (q (w 0x12b421b856300a6 0x1be12887c10966 0x14ea43cc4dd09d5 0x14ee1a586050f62) (w 0x20aa037c30d00dd 0xe2429783c105ce 0x13d2297c34b061a 0x24c3d8c4f91152)) (q (w 0x169c09b882b82e6 0x13da454c4e30922 0xdf409587630a5e 0x197425b84a902e6) (w 0x159c26881b10f76 0x14bc04e80908a5f 0x220c45481cf0372 0x14be43c84ff09fa)))) (q (q (q (w 0xbc0b687750095 0x6ec1be86310352 0xa6c2d3816b01a2 0x24406881bb07d6) (w 0x14bc0bd81850312 0x76c35b404b90f2 0x12e02584fc8377 0x1bd408885c11085)) (q (w 0xbac02588750282 0x2aa025c87906ee 0x1482297c831016a 0x1fc43fd46478c8e) (w 0x159c26884a90c8e 0xf0e1e181d08d6f 0x12dc3b186b709fd 0x12c08a812b0cba))) (q (q (w 0x1ade27184911056 0x18dc37ac37d0a61 0x1adc2ad85530a9a 0xbe20a8c151022a) (w 0x24c0b880610d92 0x1ade0ab8831029a 0x138c248830d1056 0x9dc04988ca8d93)) (q (w 0x4ac097844102e6 0x100c1a6834f05ce 0x15243b1852509a6 0x1eec36485511112) (w 0x138c26884b70922 0x1b260d885670cba 0x138c24886b70d31 0x153c2a3885705ce)))))) (q (q (q (q (q (w 0x15b234cc5590aaa 0x24c17b8311061e 0xf1c10f80c902b6 0x100c20383390792) (w 0xb9c268856f0bda 0x15342b3849b0696 0x155c2a985450a52 0x73c0d886990d92)) (q (w 0x1982064c1510096 0x152c2938151836a 0xfac14d84d10782 0xf1e2b384c107ce) (w 0xf9c1e385d90ab1 0x12c2b384c1061a 0x191a1e3c0c902f6 0x1382203c56709a2))) (q (q (w 0x4bc189834d0592 0x1d8c29283e7053a 0x15442aa88890a92 0x2440728407078e) (w 0x19741f584c1096e 0x6140bd804b0ace 0x15b214ec0c90312 0x100c10f82790792)) (q (w 0x87e18781b50ed6 0x394173834b0622 0x126c2f6856709a2 0xbd411b86f48593) (w 0x17b419b82c90d7a 0x126c1a582e70ade 0x14a42a685e10122 0x155c2ad85530a8a)))) (q (q (q (w 0x3240c28189053a 0x94c04440c98096 0x198414d89290162 0x1af411181c701ca) (w 0xf2c3028279061a 0x2261a581b10806 0x5d41dd82890cc1 0x100c1df80890272)) (q (w 0x1fec08a81cf0362 0x13fc27b830d0696 0xbac2b384a909a2 0x14d2044c0c90096) (w 0x100c1df87cb058e 0x22604484f48163 0x2c60da80b10ed5 0x13e2111c0cb0e9d))) (q (q (w 0x12c27740898112 0x134414d815084a7 0x5ec12985671252 0x13fc27b830d0112) (w 0x159c26880b082a3 0x151c290853f0696 0x32402582eb02a2 0x9b41be85868163)) (q (w 0x1e2429c41518f96 0x6d42fd877b0256 0x1d4157875a84a7 0x14140a88539058e) (w 0x15242aa81b504a6 0x159c268844f0866 0x2c4292865d08fe 0x32402582eb0112))))) (q (q (q (q (w 0x100c042888a8113 0x159c26881b50ed6 0x154c2a6834b0a52 0xbac06480890ab6) (w 0xddc275404b8096 0x226487852e810b 0x13e424d84af10bd 0x13fc025837709d6)) (q (w 0x2c616284d28097 0x2362064c30d124d 0x1c443b4151811a 0x18dc278425380ce) (w 0xdcc1bc84f7120e 0x13e427f84eb0096 0x113a025c04b06f6 0x62446442799216))) (q (q (w 0x13c41288910853b 0xb263df84f7120e 0x13dc27982c708b9 0x252c279430f89de) (w 0x6d4188c4ff09f6 0x13e2189c4ff09de 0xb2427c434d861e 0xeee21481d88593)) (q (w 0xc441628079057d 0x17e400481b109a6 0x5d433b889700d6 0x1e418843c789f6) (w 0x34c3ce81a7029e 0x76c0048571004a 0xa4c147801b00d2 0x15a4048829b01ca)))) (q (q (q (w 0x5ec0c281890392 0x4ac02a8261078e 0x17642df83a9074e 0x12dc27a84f709f6) (w 0x12c1b584eb0cba 0x984490405589fe 0x110419e80e580e2 0x10cc17380cb0b8e)) (q (w 0x2c432e85f5089e 0x13d427b8313036a 0x13ec27583c109de 0x154025836b09fe) (w 0x156025836d09fa 0x6d406580750eb5 0x13bc27f84f709e6 0x69e1b787be8163))) (q (q (w 0x2514188c4e90d19 0xbac058831384da 0x12c23584eb06d6 0x156025836d00aa) (w 0x152058c18902a1 0x1832025c04b06e2 0x249a02ac1bd10e2 0x13e427a84f110ba)) (q (w 0x199c0ea83dd09d6 0xfc4373889f0c2a 0x240444e834106aa 0x1541ba81bd039a) (w 0x213445941518096 0xf6c0a887fd078f 0x54602581bd00aa 0xbac02fc05f01c5))))))))) (q (q (q (q (q (q (q (q (w 0xd140d5803306ea 0x6f40a881410e1e 0x61447241518096 0x6f42fc887d0122) (w 0x6ac019805e8797 0xdac0a0870f05d6 0x12c0de81510796 0x228c08685c080bf)) (q (w 0x227c3c1410d837a 0x203c1f8816b02da 0x21340c4889d11fe 0x6f41be810d0ffa) (w 0x436025805f06ee 0x444068867f0121 0x50438782eb0dba 0x17c1b8810d06ee))) (q (q (w 0x22202fc04b037a 0x160c27b4089839a 0x44602f8088821b 0xb54147824705c5) (w 0x5462d083dd04fe 0x18f420a82dd0ea1 0x21340b5c37f02a2 0x2312088c1110096)) (q (w 0x13ac08881b10392 0xf1c0e7411180be 0x17c08883db0112 0x1efc13c40898096) (w 0xdd40e4815b0126 0x22402f84eb0222 0xd240f087fe8113 0x12bc14d87fb051e)))) (q (q (q (w 0x13e427e84f50ce6 0x1d741df837f083a 0x44602581cf022a 0x19da13cc2cf1289) (w 0xecc08843c78d52 0x2240e7875d078e 0x18242cc41118096 0xf2e1db841502da)) (q (w 0x13e427e857509e9 0x9e6136827887b7 0xf6e1df817b07b5 0x92c1b0803f0465) (w 0x181c04085990012 0x24430486170532 0xfe0b681430766 0xdfc08883db0795))) (q (q (w 0x446025808905d6 0x1040bb80391231 0xb5c1a0833f016a 0x1054209812900fe) (w 0xe60e787310c7a 0x13f427a806f09e1 0xefc3df804189f2 0xf1c0a1804d0072)) (q (w 0xdd402581cf022a 0x22402f84eb0222 0x1be39880908073 0x1063df89070081) (w 0x6140c4806f077e 0x13ac08883750072 0x231427540398096 0x13f406484f080df))))) (q (q (q (q (w 0x1bc1ba84f509f2 0x13ac01c81b10392 0x16fc17a403980be 0xb7436a406f861a) (w 0xd24037841903b6 0x18f441981150ff6 0x20bc04881c31096 0x1244257817b077e)) (q (w 0x138c20e89290ce6 0x13d402583770162 0x1be27e805f0072 0x198c044c07509e5) (w 0xedc3f6812b0362 0x19cc0bd83bf105e 0x13d427e84ef1252 0xbac02f806f04f2))) (q (q (w 0x1be025803906ee 0x19f2058c05f09dd 0x13c403a82030d9a 0x32627b84f30b7e) (w 0x208c1c483490bdd 0x32416782e3049e 0x120c24884af06fa 0x2c427384e3083a)) (q (w 0xddc037829b061a 0x13d427e804b0072 0x80c128823c8163 0x13dc27984f100ea) (w 0x13bc27384790906 0x9e41bb837d0536 0xbac02f806f0162 0x13e4025803906ee)))) (q (q (q (w 0x60c032843c8073 0x129c1e2812f0366 0x32c40a833d0442 0x13dc2df81170232) (w 0xdbc3df810d09f6 0xdac275838107fa 0x13bc27a84fd0bea 0x196227865d089a)) (q (w 0x17cc03a880505b5 0x13bc48984f30392 0x120c2fa84f709e2 0x9e41b784e70cba) (w 0x12c1b582eb00ca 0xdc402f84eb0072 0x246c02a40398072 0x12e025803906e6))) (q (q (w 0x13dc27584491261 0x12c01c837306f2 0xd448f82988097 0x9e415f82bb060a) (w 0x112a02fc26d059e 0x241c27982510406 0x1963df84f909e2 0xdb401c837b0095)) (q (w 0x2b407440398072 0xbdc19c8029029e 0xb9c2e284030752 0xc3405785030696) (w 0x130426f8499091a 0x14042b284c30b46 0x141428485070782 0x1be0a188968097)))))) (q (q (q (q (q (w 0xdfa056c0690b59 0xda2057c2130422 0x2bc06e84890f5a 0x1bea057c2ed00f2) (w 0x1c4a058c17900c2 0x22c2064c13f098e 0x22c2074c1ad0382 0x22074c0e901a6)) (q (w 0xbcc1214111827e 0x16240f641178212 0x4a60f981ec8233 0xef20a7c14304e5) (w 0x2da0c1c143099e 0xb6c27841b3899e 0xb9c431423d89ee 0x4be097879c8497))) (q (q (w 0x1ffa139c2a30df9 0x20240ec871d0cf2 0xf6e00286fa86d3 0xda41ed81a102f1) (w 0xadc132801d03ca 0xa8c1498063052e 0x20a1edc27300d6 0x19b2041c0050006)) (q (w 0x9d4337827f090e 0x794041862f0f9e 0xa8c1498297003a 0x1413983db00d6) (w 0x9ce0c589368107 0x7940ec871b0f8d 0xa8c149829704ca 0x13ca041c08300d6)))) (q (q (q (w 0xa5c0f483db8bee 0x20e041806b0546 0x8621f5c8751131 0x9b430b8645108e) (w 0x932203c06b0006 0x76420cc2050f5e 0x7a43cb837d0102 0x10a603580050c12)) (q (w 0xa5c17181e504bd 0x211c16041e58c2a 0x7940eb85ef0456 0x1ac04182cf0852) (w 0x10620f2c2eb080e 0x101c002861504aa 0x1ac0f4829705d6 0x994377441986fa))) (q (q (w 0x10a630a801b052e 0x106442282c909d5 0x101c035800503ca 0xdf402a41e585d6) (w 0x1f8c0d0889e8833 0x8ac160841906fe 0x10a40eb85ef0e3e 0x101c0358083059e)) (q (w 0x163220cc1e505d6 0x13dc27584ff120e 0xeb221ec41b09f2 0x162c08285590666) (w 0x1134186841b0b1e 0x17a426084df0996 0x109c2a744418236 0x130426f84410a96))))) (q (q (q (q (w 0x18743b144418bd2 0x142a224c41b1112 0x151a025c41b0096 0x112422085430c42) (w 0x4ac02584fd0836 0x10c00a817902f6 0x954102824d0c1e 0xbac20380830c2a)) (q (w 0x98420c81e5032a 0x7a414b829b0c2e 0xf200ac37d00d6 0x110627d84f70bb2) (w 0x11242f484c109be 0x1f8c0bb812b02f6 0x1ac14d837f0146 0x28e27a808309fa))) (q (q (w 0xdfc30c878f0581 0x7400b817902ee 0x75c16680a3052e 0x79420c80150852) (w 0x56175840700d6 0x111409584b70881 0x4540e6810702ea 0x211c160822b073e)) (q (w 0x1d1412d84f50f7e 0x541b78429059a 0x20c04f87dd0126 0x1ac17584070df6) (w 0x24200bc4eb000a 0x7340c4832d06be 0x1e8c460401d83a6 0x5c0358871003a)))) (q (q (q (w 0x1ac214825b0106 0x5600a8371002a 0xc241b6832f02ed 0x1bf40f5826d05de) (w 0x1ac00a80a70dc2 0x9b43448428802b 0x10a442387c8802f 0x122200ec06b002a)) (q (w 0x69404880a386b2 0x5dc0bc81850312 0x640d280a2814f 0x28a00cc06b02ea) (w 0x218400c40a381aa 0x28c3e480a7013e 0x5403580170412 0x56035801d0852))) (q (q (w 0x6c14b82670ddd 0x7141e540178c2a 0x5ec0c48091087a 0x5e40bb813908da) (w 0x13d404184fd05d6 0x7a414b829b0c2e 0x22d420b401980d6 0xd3427f401d91ae)) (q (w 0x183c1158623003a 0x541758019013e 0x74c27582550c2e 0x5e1be806b002e) (w 0xfac3f188e70dc9 0x20c00180170282 0x1430b827505d6 0x1ac00a83db0f2e))))))) (q (q (q (q (q (q (w 0x661ba83da802f 0xf6a00bc017002a 0x5c00a801d86de 0x20e1bc83da802f) (w 0x76200ac017002a 0xb2c3468017906e 0x24fc15d82cf059a 0xef40a7801502da)) (q (w 0xb342dc409f84da 0x5404f86070012 0x1a3204fc26d029e 0x18ec30a82cf07f6) (w 0x9b418a8641057e 0xb2c00b83128147 0xd415d8279059a 0x1e140b680090146))) (q (q (w 0x53c1de8645013e 0x19d200bc26d002a 0x22dc1dc86c306ee 0xaec16782cb03b2) (w 0x5436880090426 0x5c17586890c2a 0x106c408409f84da 0x9b415d82cf09f2)) (q (w 0x21427a84f9061a 0x13f433e848d0952 0x27c1d8816d07f2 0x13d445b81db05ca) (w 0xaec16581d909f2 0x5436880090426 0x1a2430a82930aba 0x27e136801705d6)))) (q (q (q (w 0x24ac0e681890f71 0x230a016c02d006e 0x93449581cd0312 0xb8c3158409005a) (w 0x241ed85b111ae 0xb600a809f00d2 0x1b0c40e87ef0d15 0x20401686750cde)) (q (w 0xef431c8289051a 0xbac04f83db076e 0x24408a80c2805b 0x8c1a48361098a) (w 0x9341df802b0466 0xa241938207076a 0xa6c150828b0c2a 0x214c36c808105c6))) (q (q (w 0x88c24282b08047 0x13bc275890700ea 0x1e52051c4f309ee 0x28c03a82010e9a) (w 0x13dc27784eb120e 0xdd43da81b109e6 0xf6c04083db06fa 0x78414782610766)) (q (w 0xb1416b85990c2a 0x5b442984fd0046 0x1b6446b814102e2 0xdd41be82eb005a) (w 0x1a400483db09ea 0x8e04f84f9002a 0x13aa051c01905d5 0xb40a080a7861e))))) (q (q (q (q (w 0x8c27f84f906fa 0x8e04f83db06ea 0x13f2016c3cf0cd9 0xefc17281db0ad6) (w 0xef414c829b0546 0x50c13886d10772 0x241c03a87948187 0x13ac27984f709de)) (q (w 0x3562cc84150362 0x35427f80a709f1 0x10c39e84530766 0x81c143824d06fa) (w 0x24304826703b2 0x8c27a84f90186 0xb8a061c015013e 0x247405341e58b32))) (q (q (w 0x79427c84ff06fa 0x27c01186090186 0x5dc0c4803e8187 0x24c14f813907c2) (w 0x1594260848d0b76 0xa640ed83bf0536 0xed414982a309fa 0x13e41ba80c3077a)) (q (w 0x181a01fc02309ea 0x30e12a808104ce 0x8c06180a3007d 0x50c40c4023813e) (w 0x27c01183da807f 0x27e1be80b68047 0x181a051c0150011 0x9bc3b78785040a)))) (q (q (q (w 0x5416780a300d2 0x1adc11184948287 0x62427b84ef120e 0x181c1b081b10122) (w 0x133c0648411082a 0x24040a884eb08a6 0x1664011801506fa 0xc341ed80690c12)) (q (w 0x88e27a84f909fa 0x9a630482690c0d 0x9a412a866f0445 0x2403486090b32) (w 0x50e00a814307b6 0xaec1328289102d 0x76c13086688447 0x158c33e879f07ca))) (q (q (w 0x134426b848d09be 0x9e618682e70836 0x9a2122c2450575 0x20e43b74205840a) (w 0x9bc0568785040a 0x28e00a80a300d2 0xdf400a80c9014d 0x13e427f83db00d2)) (q (w 0x28c00a80090286 0x1a413789228147 0x6405180150012 0x1e404f40a38146) (w 0x844064c2230582 0x50e1678007002a 0xa2430a871f0501 0x3dc4964205859e)))))) (q (q (q (q (q (w 0x9942f78367011e 0x1b2a111c2cf0c9e 0x814171822303ae 0x53440e4269859e) (w 0x82c1ec82c100f2 0x7ec35f866d0d16 0x9a4151866f0d86 0x28c0a182cf000e)) (q (w 0x212c048414d8046 0x6cc058809d021e 0xd841608079002a 0xb3c11185ef0416) (w 0x540a6878504ca 0x2c601180a30286 0xa8c3378119052d 0xb3c0a1814d0162))) (q (q (w 0x2c60518023002a 0x1c01180150191 0x7fa064c0a30422 0x73a010c3290042) (w 0x1fea087c1c70a5e 0x109c2a185070236 0x134426c84df095e 0x46627f834b0c0a)) (q (w 0x15142ad88870aad 0x229c21341198232 0x50e2a5854d0a9e 0x22242aa85950ec5) (w 0x4ac0a181190aa6 0x43c0d681af0362 0x84046808b0312 0x9843e780470062)))) (q (q (q (w 0x18540f0828f049a 0x5420d808103b2 0x43e16280a30046 0x9ca08cc279092d) (w 0xc9412680470e06 0x2040ec862503c2 0x2c4011810f0546 0xb2c16680a30422)) (q (w 0x82c15d40478192 0x43e14486150193 0x12a424c85bf0ca5 0x50e20d834b0712) (w 0x137c0a6c2610f3d 0xe2410084a90576 0x106c18683c10286 0x50e27d84f70696))) (q (q (w 0x13f40fc86b90e39 0x13d4171824f0286 0x43c108c4ff09f2 0x11c01180b10146) (w 0x1e7c2ed856484d3 0xa6c15184fd0782 0x1e14130821104e7 0x13fc27c801504d2)) (q (w 0x13dc01184fb0162 0x462134c04709ea 0x12d43cf41198782 0x213a13cc41b0802) (w 0x20b41308279077e 0xb3430a834b0dfe 0x9a4162811909fa 0x13fc27b802309f6))))) (q (q (q (q (w 0x11c27a84f90162 0x11340498908808f 0xe240c484b302b6 0x240418680910e66) (w 0x7ec36187bf09fa 0x18540ec82e3049e 0xd241ab835509d6 0x994019848906ee)) (q (w 0xb3c36782bb0582 0x13d410980230836 0x28c023837509f2 0xc341e086648163) (w 0x7e406b84fd02f6 0x19e412785c303b2 0xd240d9810f05c6 0x994019848906ee))) (q (q (w 0x106c36782bb0582 0x13d410982ed002a 0x13fc01184fb09f2 0x35e05180470162) (w 0x106c27e83c10081 0xdd427584ff09f6 0x11c01180b106ee 0xc940c589168367)) (q (w 0xddc05781b30dfe 0xb34165861503b2 0x8c02380b101ae 0x352023c0a3000e) (w 0x10c37389010b42 0x1fc04f80e1125e 0x2041b080551202 0xa7c15086150502)))) (q (q (q (w 0x28c0038023002a 0x27e02383db06fa 0x5440e283670821 0xdf4011890102d6) (w 0xf6c04f82e304aa 0xa8439c409f808e 0x2bc2cc809e815f 0x27e011804707b6)) (q (w 0xac31883650465 0x14ea015c02f0062 0x123c0d881a10b46 0x24c32d85bb039e) (w 0x114c21e817b02ee 0xac12681db0516 0x204103837d014e 0x106c14d829f0c2a))) (q (q (w 0x13d40518023002a 0x13f427b84f907b6 0xae023809f09fe 0x91c1e0814d051d) (w 0x12a426f83db09f6 0x106c171824f0712 0x8c015834b061a 0x27c27f84f509fa)) (q (w 0xae02384f709f2 0xac27f82c50231 0x13e427a84fd013e 0xae27b802309f6) (w 0xc6397808103c9 0xa1413f84930cdd 0xa8c33680310e3a 0x11c1ed80af0056)))))))) (q (q (q (q (q (q (q (w 0x11c1ed83750046 0x3dc2d0863c8047 0xae1678281011e 0x8a023c1f904bd) (w 0x1a43c3409f86de 0x82c03c82c08147 0x43c30a80b70163 0x54051800905c6)) (q (w 0x8c3f4801706e2 0x4ba05bc09f07b6 0x114440a80eb00e6 0x10cc24c85830076) (w 0x136c268844d0872 0x10ac202809b012a 0x1efc27884ef036a 0x28c00480250836))) (q (q (w 0xb9c1b884eb002a 0xf041b584f709ea 0x1fa400b84fb09fe 0x9604f83db0046) (w 0x4ac0d885950079 0xee20d81af035a 0x4dc039c5f90121 0x134439d81b10356)) (q (w 0xb0c130879f09be 0x1e401d803701a6 0x1c0427e83c1004a 0xb2c27f861503b2) (w 0x2dc16282cf059a 0x1fa427b801709f6 0x2427a802306d6 0x5404f83db0146)))) (q (q (q (w 0x18b430a86b8802f 0x96c12e809f07b6 0xde400bc023002e 0x1bc02f83068047) (w 0x24034807700ba 0x9b415f82bb006a 0x242012c017002a 0xac4808055053a)) (q (w 0xb8c00b837306f6 0x9bc2f54025804a 0xb2201bc0b10012 0xdec2758373004a) (w 0xb8c30a8037002e 0x422012c0150046 0x6ac06281c90d26 0x4ac3df82c9035e))) (q (q (w 0x134422684df084e 0x9843e7849709b6 0x78c2ae828f09f6 0x13e400b82dd03b2) (w 0xb2c16682c509ee 0xee01182cf09fe 0x13aa02ac0c90c9d 0x5c1bd83730076)) (q (w 0x1bfa012c4fd004a 0x7640f1831b0aba 0x19bc16782cd0596 0xf6c00b80250546) (w 0x9600b836d0046 0xee32782130575 0xb2c13280ad0012 0x96c1ed81d90c2a))))) (q (q (q (q (w 0x9400a825904ba 0x78c0fd830880bf 0x2c4083825f0126 0x15fc25984ef089a) (w 0xd2c3df811b071a 0xdcc27584f705de 0xb84056837b0012 0x9412780170836)) (q (w 0x17c27c801507b6 0x1b0c2f7406989fe 0xe3c1c6830b0692 0x99408d824f0836) (w 0xb84056800900aa 0x13e400a802506e6 0x1a41bd84eb00be 0x3a2037c01707b6))) (q (q (w 0x2c403c82230e2e 0x12cc226858109de 0x243df811b00de 0x5401282e1015a) (w 0xdcc27b805f09f2 0xf6c034837b09d6 0x8b41404069802e 0x2b2037c2a30c2a)) (q (w 0xd411380090c2a 0x1a413682bf0576 0x5600a83db004a 0x13ac08d84251135) (w 0x7e41bd84fb09fa 0xb2c27f81d91176 0x5416282cf059a 0x93c00b83db09f2)))) (q (q (q (w 0x56011805f004a 0x15c3c9401789da 0x89c15e4023800e 0xa4c3f980570046) (w 0x47410f4023802a 0x134430583890166 0x12ec26f84af0bda 0x106c0118261075a)) (q (w 0x93c27780170266 0xb8427b82e70696 0xc22011c4f509f2 0x7ac012c30b0126) (w 0x46c01b838b020e 0xdec27587bf0592 0x132c264844d095e 0x13fc1e0834b07d2))) (q (q (w 0x60430a829b0836 0x13e427b801709fa 0x118c2cd893080bf 0x5c0ca80cb0bc6) (w 0x6f444f83f080d3 0x13bc05880e3012b 0x1c41bd84eb00d2 0x17bc115871f0582)) (q (w 0xbbc1b6805f0056 0x185414f84fb09ee 0x17e1b9866f05c6 0xcf41b880cd09d5) (w 0xaec01b82010016 0x4cc09a826109de 0x25c01e879f025a 0x1304246849909be)))))) (q (q (q (q (q (w 0x1d1427f83c107d2 0x60430a829b0836 0x5c33784fd05c6 0x13d427d84f705ce) (w 0x8dc13b81d080d3 0x46413985c503de 0x4430a821d0286 0x130424682f70cfa)) (q (w 0x5c0c0829b0bd2 0x13ec27b82e7061a 0x8e40f783c28137 0x98419b83890f3e) (w 0x8142f782990692 0x76c008809b09fe 0x137c257867d05ee 0x1304264848d0932))) (q (q (w 0x1a427c830d0bd2 0x13ec20d84f705ce 0x185410e829f0536 0x19bc27e82e30302) (w 0x4602f84f5002e 0x12bc1bb885f09d5 0xdac27c85e90992 0x17c27a80110e6e)) (q (w 0xa6c14f82a10302 0x13f400b841b05c6 0x188427f40118cde 0x60415d828104c2) (w 0x185427e855f045a 0x106c14d82a3053e 0x193a02fc01709f6 0xdec27540698d56)))) (q (q (q (w 0xff401182c90137 0x65403482650c5a 0x17bc33c82228047 0x12dc3a1863c813f) (w 0x16043cc84450362 0x4cc06587bf0236 0x1c42f840a3802e 0x89c1b482c10362)) (q (w 0x5ec45740ad83a6 0x7642c4885100ce 0x12f422d8433015a 0xdec27a82e7075a) (w 0x13fc04f80a309d6 0x13ec099805f0046 0x13e413084f7002e 0x4403482650c5a))) (q (q (w 0x13ac46884c88047 0xf040c0837b07d2 0xa8c13984fd09ea 0x98400b841b0536) (w 0x173c20140a389f2 0x137c2d181050756 0x12cc25484ab089a 0x13ac3df811b0c16)) (q (w 0x106c27e83c106f6 0x18b427c834b049e 0x14c00f8050815b 0x4d427587bf0236) (w 0x1b041bd8437025a 0xe2403384b3095a 0xdc185800b0dd2 0x8440568047104e))))) (q (q (q (q (w 0x106c1fe834b0146 0x13dc127801709f6 0x99431684f904c2 0x8c277801100d2) (w 0x1bc33c86a48017 0x20ec1f8401f8022 0x1c240a5801f0d4a 0x2c27f806f013e)) (q (w 0x9bc00a802309de 0x4403482650c5a 0x11343df87788017 0x31406d84cb09d6) (w 0x13e424484ef07d2 0x8b409983c10302 0x17c2af84fd0c5a 0xa6c151829f0c2a))) (q (q (w 0x4400b84fb0836 0xec35d401f8016 0x6c1498023857e 0xde12d862d04ca) (w 0x6c14986890045 0x118406284888047 0x5a01dc2270cf2 0x158c2c940518302)) (q (w 0x46c186809907ce 0xdcc27584f50f7e 0x13f41e0805106ee 0x13e400b84fb0836) (w 0x44005801f006e 0x7e41b9871c80a7 0xdc011826500a6 0xff40058011003e)))) (q (q (q (w 0xc341e282e8803f 0xeac1d680b3023a 0x12bc25b838d0712 0x19c457845908aa) (w 0x1cdc02883490b12 0x93c20d84fd0bde 0x13ec00b81330662 0x19e42bc803a80a7)) (q (w 0x22bc1df85cc8077 0x214403383f302f6 0xec0ec858903f6 0x5c27d813300a6) (w 0x994130803709f2 0x7c27f806f0046 0x1a9201dc00b0022 0x26408384430efe))) (q (q (w 0x13ac27a87bf0236 0xec277837706e6 0x13fc037803709f2 0x44127800b003e) (w 0x1ea005c0170836 0x46c2624011832a 0x145428c85130696 0x130424687b0803f)) (q (w 0x13ec27a83c10aca 0x13e400f84f50132 0x13f427f8379002a 0xdf401780110096) (w 0xaec1608287049a 0xde414d888d0ede 0x46005836f0cde 0xbc071809500f5))))))) (q (q (q (q (q (w 0xb04143824d06fa 0xac446876f0576 0xdd4005866f0022 0x15c3f940118016) (w 0x7e00a82bf0526 0x912008c01105c5 0x2c00882550c2a 0xac13280808057)) (q (w 0x74005c00b0022 0xae1be84ea8023 0xf6c2b284c901fe 0x13e4186834b0782) (w 0x19c427d84f505ce 0x13f41ed801106f2 0xf2008c00b09ee 0x137c2b182f702c2))) (q (q (w 0xe2425484ad091a 0xd2c27a830d05ce 0x93c12c84f906f2 0xf6c20d84f70022) (w 0x13ec27e83c1002e 0x2c27f80190016 0xde009806c8023 0x20c217827f0925)) (q (w 0xf6c151808103f2 0x44151866f0c02 0xaa008c00b07b6 0x130424682f70132) (w 0xdbc27c85e9061a 0x1441bc84f505ce 0xf6c27d82e30536 0x2c27e84f7002e)))) (q (q (q (w 0x9fc147403b8cde 0x20430a82470c96 0xf6c01d825904aa 0xf6c1ba800b0022) (w 0x19c356400b8016 0x4ac02e81650012 0x158c1f483bf0772 0x106c250849d08b6)) (q (w 0x4600b81810536 0x44329836d09f1 0xafc15d80350402 0xbac00f800b04da) (w 0x193c0eb868d05ca 0x9b427b84fd09fe 0x223417140118016 0x2c13682bb0022))) (q (q (w 0x1a444682448023 0x2c13682bb0022 0x13ac065833c8023 0x1a9430982e509de) (w 0x190c26087890932 0xa6c02883bf07d2 0x1c7c1718411082e 0x13dc27e864f00d2)) (q (w 0xd410080110836 0x2c13682bf0576 0x223412282e28023 0x2c13682bb0022) (w 0x19bc12280688023 0x44136801f8546 0x185401140118016 0x2c136820f0d12))))) (q (q (q (q (w 0x8e04180118022 0x241c3fd83330205 0xdf4275809905ee 0x1324226848d095e) (w 0x17a418684cb0982 0xdbc27c802309ea 0x60414d84f707b6 0x4400b866f09fa)) (q (w 0x4ac432402385c6 0x14420d816507ce 0x12cc256845b0ac6 0xd2c27e830d0712) (w 0x13fc27a82eb005a 0x99c32880670d2e 0x20406184f90c2a 0x93c12c825704aa))) (q (q (w 0xf6c20d84f70046 0xdd40058011002e 0x13d2005c01107b6 0xefc18d834b04f2) (w 0xfdc1fd84f904c2 0x14427e8701106e 0x13fc27d800b058a 0x941f3401182f6)) (q (w 0x135c22d856302ce 0xa5c24b806709b6 0x106c1b681e309f2 0x13dc00b800b058a) (w 0x13aa011c4ff0782 0x76c17d83710132 0x5c0fa828f00ce 0x13d400582cd0c2a)))) (q (q (q (w 0x2643df8106804b 0xe7c1b8811509d6 0x113426083e70616 0x9e425e84df0692) (w 0x13e401282610f3e 0x5c162841b0232 0x2c16784ff0782 0x8c27b84f505ce)) (q (w 0x185416581d9059e 0x22ba011c00b059a 0x1f9427781330b96 0x9e41df83f70f4e) (w 0x9bc15b806705ce 0x1e941a584f504c2 0x189427c831b105a 0x5401184fd0e02))) (q (q (w 0x13fc00b84fb058a 0x76427b801105de 0xb3c16686150596 0x17340b440118016) (w 0x13ac27780990266 0x13d403383770356 0xf7c18d87a502b2 0x98415b83bf0e2a)) (w 0x13f441b83f707f6 0x5c27d82cf00a2 0xb2c16681d90c2a 0x8e0bd80110016))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,213856219643910),(5,1802335),(8,8929278094398711251039),(10,1499231),(11,778294),(12,15772368991),(13,14497235079),(14,16175022175),(15,1121524964841447634),(16,5030631862445675805811126671048838),(17,8929210534356851613753),(21,1695790),(24,76473745650164371560194248),(27,100065692762255),(28,136351723815006),(31,133605830877331),(32,74962256289203562000318511),(35,76171514204273410609627340),(38,13825851535),(39,1121529362753642697),(40,8120950841),(42,8634067138824709456011),(49,133605361385607),(50,72543592885094241265901610),(57,1085470876571697324),(63,14631256219),(64,14228791503),(66,1925166),(67,1058466323049701515),(68,14630215707),(75,13208413748962376736809),(77,1892398),(83,8634058113481096274033),(84,70126220951342822276407470),(85,599232499111769452597506064552),(87,133055538389193),(97,133604690223254),(102,32340684347767820887670790),(103,17531343052985563827470346),(111,626468692609219500911581560987),(114,990912320115400731),(116,9334894775043940892811),(119,1053958323832209555),(124,8744666513181148037259),(125,8707705472689861116044),(133,842273747780362407),(134,11142887365099632590862),(136,842273747645841542),(139,55501394366766112973369486450928992270),(140,309521584070648513799190732892),(148,1035942827086372998),(167,1094498968963309715),(169,15975402818378354040882),(173,8929075414271926919334),(175,9187582062569740214446),(183,626472924366146514227314466984),(193,8966153571994233585811),(211,16173621263),(221,14496096279),(239,4722789847626051567654),(243,127008090218643),(250,121510129402006),(268,8634062630277010899082),(274,198465338834984),(286,12766200854575686836250),(293,109412029908202684592807978),(297,133605359837207),(317,131955691249870),(328,118761349890119),(330,9039999095636198211734),(334,1089998115900416169),(343,517286689427102108695301729244003095109658),(348,995407130697097386),(360,139103053766856),(365,12765628834750780792858),(381,31133455732197912253612054),(392,9298276039463033086162),(410,4969712802281476021418593589100570),(413,32644945066125572801159182),(417,130305953980587),(418,626471110977417104378448765102),(422,8855491117552640172079),(460,16980582641),(461,284758853980834193189330411567),(462,130307833077937),(477,1040450275407184076),(483,8486331036855090684078),(488,1121529913448792245),(493,14631419999),(504,139100771729578),(526,28455207006),(534,2454451368833296749082463590277142),(535,9187577558973267247304),(536,232760536037143348928926007322),(537,3547451),(538,1914089222441615402),(541,1139544860841803964),(543,1139547611231617208),(550,3547439),(551,28992077918),(555,121510532128966),(557,3547447),(559,32340979549720044529565710),(562,3416379),(563,13208332681418425950255),(564,218258695880776),(566,136355885244595),(567,118761216123083),(568,16980091048),(569,3023183),(571,3481935),(572,3514703),(574,136905506881717),(575,3416411),(577,3514715),(579,1121530463808848081),(580,1090000867967975594),(581,118761350127763),(582,3383655),(584,3449191),(585,118761350373583),(591,32342381650910976496230442),(595,37480832969660159670714408),(600,134702725243050),(603,3416435),(604,3449203),(607,4722848418613416312911),(614,1053937981860438171),(617,4612231017210527318076),(618,8043627195683594133650),(622,76171477301772560940908591),(625,28186771550),(626,4612194984015461744688),(627,28723642462),(628,133605831188693),(647,8486430115490425069607),(686,133605361385670),(688,599232494425719926745372942378),(689,3449209),(691,27717009502),(692,4722911482202540408888),(695,3481959),(696,38689869460746878073749542),(697,14832853192),(699,133605428519114),(701,133605830647955),(702,11142297321521979711530),(706,1094477525801844870),(708,14027399318),(712,139104596893867),(715,3449143),(716,16980353224),(717,3481903),(718,3383607),(719,38689426680315922522431502),(720,1117027414004408500),(721,3416445),(722,9187573042176412975271),(723,12081045679),(724,102816686686381),(725,139100771729562),(727,132503769120943),(728,1139547611231699122),(729,16912490617),(730,1139547611231748312),(731,16712007864),(732,990912328639307915),(733,13208413754460270542886),(734,128650578813027),(739,11585118287070851620890),(740,136351858475181),(744,102816753819802),(745,316950433453554850310979813432),(746,16926990841658739207225358),(747,1918659564040838266886),(748,138555109056627),(750,32644945066119525420056590),(751,9297996783847455719596),(753,11585073224686030372890),(754,1950085030084952078),(755,1661854653933207566),(757,990912328639144083),(758,3481963),(759,9335169527061367455956),(761,109411771653779054783848495),(762,3416427),(764,132503769112745),(765,38689574254271261716135983),(766,11437765008663691845682),(767,1139544859902181549),(768,132505916866767),(769,139104597278907),(770,14020088508102268911676),(771,115462614122646),(772,13893181590),(776,118761349931155),(777,1859759),(778,1777868),(781,16711885004),(783,14765654220),(785,121510196502728),(786,9298280542513307254996),(787,3023159),(788,8356969316130658788217708012601392),(789,136355885326525),(790,16174973137),(792,102815948423322),(793,12323321336185217474634),(794,15975398314778928013338),(795,4612194984015461736496),(796,133605831123122),(798,139104597270716),(799,136905573990569),(801,103915862581386),(802,1094498968359362743),(804,4722789871818260496410),(805,9335151511563212128460),(806,16711827606),(807,8634067138824709456076),(809,13356005721448725102666),(810,136904768684209),(811,1099011914909311159),(812,133604756594739),(813,1035925232752582790),(814,27918336094),(815,15200693646216236204092),(819,1035946675645563080),(821,1121523865061089449),(822,1121530463741853896),(823,16711909584),(825,4464634545523806421080),(827,8486331036855090659496),(828,15906570445),(829,130306625142984),(830,13208413754460270772294),(832,37783212016548400826384464),(833,1121530463808970968),(834,1121523865061335251),(835,1139547611231641817),(836,129207314825421),(837,1080992019110232231),(838,9298276039463033012434),(839,1121522765146996936),(840,1035945026378121416),(842,316950432973898964300431220795),(843,127008090243279),(845,136905573990583),(846,9187573055923462799573),(847,616559428347343398083389521968),(848,4929066279031579845472555744329754),(849,136905104261325),(850,139104060407995),(851,136905506906317),(855,4722929496601049923644),(856,16711622828),(857,492728548786953075409384194062),(858,9298280542510018601129),(861,85222285721734),(862,4612194984016132948048),(863,76473745650166570851860680),(865,136904768684215),(866,102816485294234),(867,8929066404872709161106),(872,133605159788691),(873,104576031423286146071412815),(874,1089990971088339142),(875,8929273590249864986825),(876,139104530219221),(877,9298276039463033053394),(879,6604510890821396422682),(881,10067058759),(883,139100771664026),(885,1089975025887764626),(886,118760745910407),(888,70729097265498520244568235),(889,133055538405577),(891,136901815623856),(892,1139544862318362829),(896,9298280542513911234761),(897,5111783787408652625982783657197736),(898,75264192600716640591093934),(899,9335169523209788121261),(900,1139547609687875765),(901,8929070911221921120426),(902,626471715514145429128184512692),(903,1094478076094898346),(904,102816686645402),(907,1121523315305275561),(908,136904701575337),(910,623997044361407791259610415304),(911,130306826453197),(912,1139544862318100653),(913,1094478076094898330),(914,38690090848697360352673840),(915,102816686669997),(916,73450729886136926427553966),(917,100065692762251),(918,76473745663680668939780273),(919,9335174029561080512725),(920,139104597401773),(921,626472622208523650901095186612),(922,13651153627726985224245),(924,1089990971088298185),(927,851282596369686674),(928,1094477525197996179),(930,9335169527061703000269),(931,626472622208523650349258932396),(932,1094493470600011923),(933,118761350357193),(937,1139547609419415733),(938,139104932831449),(939,1139544311153000629),(940,16980353241),(942,9335151511563211866289),(943,12617973809),(944,1135041812513890484),(945,7505115550093248009750285254524978),(946,118760544723082),(947,1058448728716075162),(948,94018647244934),(949,14020102025498287898683),(950,139104060350652),(952,1094478076094660755),(953,1121529913046163637),(955,103366643761299),(958,1103514961828012178),(960,8966135548799832473746),(962,1035943376841785478),(964,133605831172274),(965,133605831172277),(966,8966135553747634798738),(968,8929066404873044705419),(973,127007821758663),(976,11437499272096421175334),(977,132503702012077),(978,15638012054),(979,136905573990589),(980,9187568541327712297144),(981,11179244855614444593194),(985,1080994218401956017),(986,76473561182725832682471608),(987,1139531665762648237),(990,139104597409979),(991,13824811023),(992,13577380161131920351280),(993,4722789847075960176654),(994,842274297401966763),(996,129207314784410),(997,134156727894235),(998,13577366650333306880080),(1000,76473487157030168680571050),(1001,12322906976431257542726),(1002,102816753819818),(1003,9335151508261589835914),(1004,134156727500975),(1005,75264598433585463513710796),(1007,139104463233197),(1008,8966153560996902494342),(1009,100617260753031),(1011,1139544862318100657),(1012,1974499),(1013,1139547611231781052),(1014,9335151511563211866284),(1015,138553297944777),(1016,128651249983597),(1017,118761350152338),(1018,1080992019110371495),(1019,9187577558973266985127),(1020,623997044361407791257462669479),(1022,139100771778736),(1024,111612913737874),(1025,1139547610761617589),(1027,1139547607473193129),(1028,132505916866772),(1029,139104932790453),(1030,119853948723275),(1031,130304208887976),(1033,599232500292505204447992463560),(1034,13355929156955920621615),(1035,120960776306895),(1037,1121499123834814637),(1038,136901480038566),(1039,128107668955304),(1040,134704335896755),(1041,131955691233486),(1042,1080984871345234126),(1044,1121515066954801302),(1046,1049465171511754958),(1047,139100570378413),(1048,8929061902373466046630),(1050,16174710961),(1051,136903292166328),(1052,14832853209),(1053,1080994218401956011),(1054,134702792351920),(1055,1117027411990913211),(1056,1116995524140335277),(1057,9298276039463032750258),(1059,12483518599),(1060,13208386729564038815782),(1061,139100503318704),(1064,136903225057464),(1065,9335174031210079256727),(1066,100615448510598),(1067,9298276032309361516649),(1068,1121530463808970936),(1069,9298280542513306984598),(1073,13355924648408021327914),(1075,9334894775594703487126),(1076,1974350),(1077,1121528810917257389),(1078,8966203106642600845463),(1079,103366643605651),(1080,1053945129424298158),(1081,139104060399803),(1083,133605360877718),(1085,1974374),(1086,9335169527061702738093),(1087,842273747646120104),(1088,6899906538517992636583),(1089,102816686661805),(1090,1135041812513841332),(1095,136901815558313),(1096,9298262511619103187123),(1097,5111783788315420822729688700616904),(1098,113643749955257346237980728),(1100,1094477526137757831),(1101,1892458),(1102,9335169527061367193780),(1103,76473708765672976156090523),(1104,1892430),(1105,626472622208523650349258932401),(1106,8523238036351483216022),(1109,1121529364296949929),(1110,9298280542513306992820),(1111,11437499272096421175318),(1116,1139547611231748280),(1118,1139544311555645621),(1119,1080994214576505000),(1123,1914089222441812010),(1126,1139547611231649980),(1127,13872496542763753201720),(1129,623997044361407791257462661287),(1130,139104060121269),(1133,626472924366146531820909822121),(1134,9298262516566905512115),(1135,8633923006042031358099),(1136,75264524637584925044097192),(1137,1121528813870317752),(1139,14631002247),(1140,134702188298408),(1141,1139547609419653304),(1142,623997043402050974995499638963),(1143,38689869402176441069002778),(1144,126447528566823),(1145,1121529912375050421),(1146,1094478076094881946),(1147,950362888019001491),(1148,98967926169768),(1149,108203104088588605979025455),(1150,132503232192684),(1152,1139542659402473646),(1153,7626800101776696917023053826572344),(1154,1139544862251368629),(1155,16106528815),(1156,1360219032015650830),(1157,1950190583201185806),(1158,1094498966950027442),(1159,131953543487662),(1162,1139547609419407541),(1167,12282159242),(1171,4722875446808451604527),(1172,38690090848697360352739384),(1173,8486349051803691532462),(1177,76473745663675169838137495),(1178,76171514163711325404299433),(1180,1053939631262097546),(1181,8966158054153451397294),(1182,38690238436166247341867100),(1184,1080992568866095151),(1185,1089992619550007446),(1187,103916131205270),(1188,73148720008353628869181578),(1190,103916399591592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542920,get4 s2542920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2640b381bb0b75 0x116c246837709d6 0xc341f384cb0982 0xdcc27a836b09f2) (w 0xb3430a80170836 0x13fc1e080230022 0x9627d800b059e 0x5c04c87bf0211)) (q (w 0xd2408d8628805b 0x166c01680c5068e 0x2640b384590b3a 0xad4033837709d6) (w 0x20b43d284f505da 0x1c0431284f90636 0x5c162802509fa 0x76430a82cf09fe))) (q (q (w 0x4400582cb059a 0xdc12640118046 0x1824147826f056a 0x2a011c1d903c2) (w 0x54011402585ba 0x4401282cb059a 0x1643f940118016 0x18540fa80150f12)) (q (w 0x8e005826d059a 0xf9a012c0110fd2 0x116c26081650cb2 0xc3433e8495091a) (w 0xb600b841b00a2 0x26401ac61309d5 0x13f441b817b05f6 0xb9401284f9005a)))) (q (q (q (w 0x5c0fa80670046 0x15740f184f503b6 0xb2c16681d90c2a 0x46008826d0016) (w 0x4600882df0015 0x46427a401d803a 0x13dc00e84f906f2 0x13fc27d84fd058a)) (q (w 0x2c1ed80af0b32 0x4400c40238022 0x106c2e940198046 0xe2c31381628047) (w 0xefc1db89070256 0xb1420d80510046 0x13f418680190016 0x13e41a580170132))) (q (q (w 0x19c483842c8033 0x6427f85990c12 0xdf427a82eb09d6 0x2c00e84f906f2) (w 0x13dc27e801707b6 0x441ed83750022 0x76449842e8033 0x8e00b80991211)) (q (w 0x6ac0d480ef0ed1 0x4ac05381c90526 0x5ec0b3816300ce 0x7a417c830b07f6) (w 0x8c021824d03b6 0x8a4226845b091a 0x10040ec84db09a2 0xd2c1df82850132))))) (q (q (q (q (w 0x13e421784f509d6 0x13dc1b7837906fa 0x5c1ed82c50836 0x166427f80190546) (w 0xf6c1ba80110016 0xdd410d40178022 0x1b40018013049a 0x78439c87490c12)) (q (w 0xf6c00a801703a6 0xe00880190546 0x9f41428697085d 0xc12c82570102) (w 0x441ed80190546 0x9bc10c40038016 0x4615a82e28017 0x1a3a00ac79b0ab9))) (q (q (w 0x5e151869d04ce 0x661e687a71199 0x159a011c1f3051d 0x107c2aa40258006) (w 0x8a410a402d8846 0xd2c21086948077 0x13cc27884f709f2 0x10842a9403d8006)) (q (w 0x12fc27b404b883e 0xe2028c4f309e2 0x1b7c35040538006 0x171c27b405f8006) (w 0x98415684850866 0x1fbc03a836d0cce 0xc1b884eb058a 0x1a61b584ff09e6)))) (q (q (q (w 0x1be00180990f85 0x49441a86b111e5 0x6d403a805e80f7 0x1a402582c500bf) (w 0x25613881468107 0x10ba041c08309e5 0x1fbc03a868f066a 0xf204fc003058a)) (q (w 0xed201ec06906e6 0x13e2051c3f305fe 0x63c04a40a78fe2 0x2561fb83b5076e) (w 0x6d404f40ad8d36 0xf60348083007a 0xf4210806909f1 0x156a01ec4ff09e6))) (q (q (w 0x1b4c27b402d805a 0x20e101865280d3 0xef201ec2dd0079 0x27e149878100b2) (w 0x1bb2034c00300d1 0x1d432440af80d6 0x13dc065819c8163 0x1d415684850866)) (q (w 0x4ac13084f30006 0xdb417583b7076a 0x2de162837109d6 0x127a064c5990079) (w 0x108c29640d58196 0x108c2a440d78a62 0x108c29c40e18a9a 0x16403640f78a7a)))))) (q (q (q (q (q (w 0x3fe149801b0772 0x2c627980030161 0x984058842309f9 0xbaa07fc4f901fe) (w 0x74c1da81038776 0x18cc010410783aa 0x1fb40c480f905be 0x6640d887b50826)) (q (w 0x1214240843308ee 0xb1403a80690406 0x13aa010c00303a6 0xedc3ec82e501aa) (w 0x13ac1bd802081f3 0x4ac004819d0196 0x1a4242843301f2 0x41c13080f700ea))) (q (q (w 0x1b4405780d701c2 0x32403f80ff0072 0xec01e82c5016e 0x13d2010c003032a) (w 0x32c10180d5022e 0x113423b84f709e2 0x1d415684850902 0x98427980030f7e)) (q (w 0xdb4175809f0077 0x6541b884eb058a 0xe7c01d882c80d3 0x17e43168091024a) (w 0xdc4275806906da 0x18ac20483d3058a 0xee01e802107aa 0x13e2034c103013d)))) (q (q (q (w 0x2c403fc4fd0846 0x74c0ca806904c2 0x1a403f803880d3 0xf4c162803b0192) (w 0x86001803d0042 0x1fcc1df80590771 0xee14983bb0082 0x1fc01d82610161)) (q (w 0x13ac16282d705aa 0xf4010836b06ee 0xe41b5807e8077 0x8600180210076) (w 0xc6c17f845703b1 0x1cc43f582eb045e 0x2b40c7809108e2 0xf3421f83f30c7e))) (q (q (w 0x1d6401e81950042 0xb940414021807a 0xee13e86908073 0xe613080390769) (w 0x13fc028841f09f9 0x1fa401d868d04c2 0xf63f782c506da 0x10614783050621)) (q (w 0x104034c26100a1 0xb1416e84ff0096 0xb6025802c8083 0xbac01d80690d19) (w 0xb1401e802d0082 0xb426e403d8fde 0xdac1bb84eb0006 0x238201ec03d06e6))))) (q (q (q (q (w 0x13da020c6c30642 0xc15584f10406 0x24406280fa8097 0xe7c04c83210212) (w 0x113403d84f509da 0xbac3b9804b090a 0x1efc277804109e6 0x1a3c130837109d6)) (q (w 0xb641b6822f0462 0x8416280170c5a 0x10601e82a30fde 0x1943f980c50e81) (w 0x12c16d826100e2 0x94411f404b8006 0x80c025848108ee 0x13dc00187bf09f2))) (q (q (w 0x62c49d404b89e2 0x13ac27984ef0096 0x13e2025c2a306f6 0x13fc02880658842) (w 0x104025868f04c2 0xf43f78021058a 0x1aba025c36b0083 0x13e427f84210006)) (q (w 0x37403e81ab0362 0xecc1d7834709de 0x8bc025842f077e 0xec138862305b2) (w 0xa8c02083730d1e 0x8416287ef007a 0x10624587f2807b 0x1aca025c2610521)))) (q (q (q (w 0xc149829704c2 0x13dc04184f880d3 0x364004407b89fe 0x150404c8516815b) (w 0xc342f387c08163 0x8601084ee816f 0xef2064c00309c5 0x239c00440d58082)) (q (w 0xecc1f881ab01b2 0x210207bc1bd04e2 0x3e60de87ed0eba 0x6aa07dc5990079) (w 0x3e403683b311ce 0xeec14b8271037a 0x18540ea81e306da 0x80c03440ff83a6))) (q (q (w 0x2fc0ff84f7051a 0xe441ca80910ffa 0x22f40de87bd0e42 0x13541f8406985d6) (w 0x1a406a40bf837a 0x2fc1d984f305d6 0x1efc06a827109e2 0x7541b8862d09d6)) (q (w 0x3fc17581d30c2a 0x3e407b80d480d3 0x3fc175806906fe 0xb1407d81d30c2a) (w 0x1922034c03d0042 0x26405b40f78006 0x13f427a84f9120e 0xdac27884ed00fe))))))) (q (q (q (q (q (q (w 0xdcc1bb84eb0f7e 0x203427b406980d2 0x2ee05d872c816f 0x1664473806d0f49) (w 0x63c40786e70eee 0x186c21f83f30c7e 0x840de87bd045e 0x1a601e8069079a)) (q (w 0x1c8c38780af0ed1 0x195c31585990eb2 0xcc387403f807e 0x247c14a40338e46) (w 0xfc3ac82eb060a 0xcc0a083f10fae 0x1a4010803d037a 0xdac1b983448067))) (q (q (w 0xcc0a083f101b6 0x86034803d0042 0x841e687590d35 0x204a010c03d00d2) (w 0xce01086670076 0xee0bc87e310a9 0x8fa01ec0030565 0xc120403f8006)) (q (w 0x2be001824280d3 0x113a07dc0030ad1 0xc32e40ff8006 0x41e00184e68207) (w 0x1af2087c0030839 0xc2b841178006 0x47600186728233 0x10c2097c00309a5)))) (q (q (q (w 0xc31b41438006 0x54600182ae829b 0x13920b0c0030bf5 0xc0ef41658006) (w 0x5e6001859e82d7 0x24a20ccc00311dd 0xc49e41b38006 0x74600189268377)) (q (w 0xca001c0030e49 0x18b433741df8ae6 0xa9c300801683c3 0x5e27d81e103aa) (w 0x1f6c13687e901a9 0x1b0c12e81d503a6 0x8206ac4fb063e 0x5c06a836f0ae6))) (q (q (w 0x15ca00bc2a309f6 0xe841cc82a30e02 0x1a1432740d5802e 0x202417181d7072e) (w 0x354151836b06de 0x78615183f681ab 0xca0f1c7a905c5 0x9fc019c80906de)) (q (w 0x1c041fd83f70632 0x19ba0f2c2a30732 0xfcc019827d072e 0x7940c788850d06) (w 0xe6415182930e02 0xce00b83a101aa 0x9f413f84870cdd 0x354144805b04ea))))) (q (q (q (q (w 0xce01980170742 0xa3c380836d03d9 0x5c1d083990036 0xdc427540178546) (w 0xdbc019801681ab 0xce08d809a802f 0x14a0f2c7a50655 0xae424441e98d86)) (q (w 0x1dc02d821883d7 0x7be239803e83db 0x1c2a0fac2e70a99 0xbf417541f98faa) (w 0xd6c1a9864e83ff 0x81e1678020840b 0x43a02fc2c700bd 0x63c1e8420b886a))) (q (q (w 0x8462f6810e841f 0xd2c21080250cbd 0x876030814a842b 0x87e0fc80f11139) (w 0xb8c20a83d70101 0x23c1ec87ec8447 0x6fc25884128453 0x8b646a889c837f)) (q (w 0x8c642c876111c5 0x6a2105c2030415 0x2434119c1ab099a 0x4f4047836b0fd2) (w 0x8e62d984fc846f 0x180c15f846d0355 0xafa0d5c2cf037a 0x19ba11fc2bb1002)))) (q (q (q (w 0x243c0e74241849e 0x846108833c8487 0x20920f7c1ef0719 0x924337424586fa) (w 0x7438e8245009a 0x1c5c05e83250ffa 0x1b0c0b681411156 0x221434b8702803b)) (q (w 0x124026802f0dce 0x1c9c44187a301da 0x50434d801d0122 0xa8c0b68013026e) (w 0x7540fe88ec8027 0x4dc0a088ad0656 0xbe45588e0803b 0x1262d387c50225))) (q (q (w 0x13616b81c10f6d 0xba035c06b0221 0x4dc0a083990462 0x122017c16d06e2) (w 0x4c0b68171026e 0x12613f82748027 0x7aa009c01309d5 0x11c33740ed81ba)) (q (w 0x22440eb88dd005e 0x5b40a082a307ee 0x374351883a808f 0x1ac0238417005e) (w 0xa8c41b867a81bb 0x3740d680790092 0x50420a841707ae 0x11c0b6806b027e)))))) (q (q (q (q (q (w 0xc6c076837e8093 0xaa41fb83fb0812 0x50402380490b32 0x3f40b6802f00d6) (w 0x83424440498026 0x3b615388ea81bb 0xc940ec80dd06fd 0x102c15183fb0e2e)) (q (w 0x11c07480ed03c2 0x3f4024819f0342 0x1ac0b681410026 0x22142494013805e) (w 0x4c0f082a303c6 0x11e09b816d0282 0x73c05e83790039 0xbc0a088ad008e))) (q (q (w 0xbe09b816d0026 0x88c2cc82cf009d 0x50401781bd0546 0xc8445640138026) (w 0x2294469402f831a 0x2440c6802f02ee 0xbe00981370282 0x20c2023c5630191)) (q (w 0x1a2024c0b50176 0x27443f404f84a2 0x1a60bb81751106 0x7a2035c37d09e1) (w 0xde433b80b90546 0x2ee0b880530316 0x1a7a06ec3cd0eb9 0x29c11f81b505ba)))) (q (q (q (w 0x13bc074c4f9069a 0x44441081e08223 0x13fc02c80530316 0x20c41ba80dd0223) (w 0x62c37b8115121e 0x13ac05d8053103a 0x214c4838110827f 0x14c0c5837905d6)) (q (w 0x62c09f815b06ea 0x13ac05d8053103a 0x14c15188288177 0x1ae03584f10176) (w 0x2ee05c82a30cd5 0x24ca088c18902ee 0x20c427888b9063a 0x62404681110176))) (q (q (w 0x23405a85de8223 0x149209fc1890116 0x3a627f842101d2 0x2084074837509e1) (w 0x45405e84eb07ea 0x22c0e386f7111e 0x5dc40e8059011a 0x624088806b027e)) (q (w 0x1aa074c06b00fe 0x207c21f411180fe 0x24041bc80ab1172 0x44407484f10316) (w 0x56e1ec8904827f 0x62c417818d8122 0x444074813f06ee 0x83c3fa881c81d3))))) (q (q (q (q (w 0x13fa088c13908fa 0x1ac27c842101d2 0x3a619d84f680d7 0x1ae278836f00d5) (w 0x4e6029841f0a61 0x24ac39486b50039 0x220200ec18b0dee 0x1a40098173013a)) (q (w 0x35a034c18b1106 0x1ac034805306fa 0x60c167807c813b 0x3c411684170e46) (w 0x227c303407d81a6 0xfc438786e702da 0xbac02681bd00fa 0x62404883790e0e))) (q (q (w 0x4fe029802d1202 0x1ff439483751145 0x6f44808379027e 0x1ac02980d7005a) (w 0xc0c345402d813a 0x2074009817681af 0x216a0b6c18b027f 0x5ce0c588d30602)) (q (w 0x3d43888943082d 0x6f443387fd009a 0x5b40c5801302e6 0x1fe2009c06b005a) (w 0xde44388233037a 0x4c2d484f106ea 0xb40b6818b013a 0xa8c2d2401380d6)))) (q (q (q (w 0x5b400981410b52 0x4e035802d0316 0xe64017886d02e9 0x4c435816d0b4a) (w 0x21c2016c18b00d6 0x2440dc836b0b5e 0x62c435802d1156 0x4a016c01300d6)) (q (w 0xdbc09c402f86d6 0x14ca04ec013005a 0x276009809d06de 0x6f42fc887f0465) (w 0x1ac3d1802f013a 0xbe00983710026 0x61400987df0121 0x14ca017c02f0312))) (q (q (w 0x4c017836f0272 0x1f4119402f805a 0x210c41f83f11256 0x1fa443883b70c72) (w 0x5041b5836d06e2 0x1ac009802d005e 0x1c8c15b80208027 0x19140e0835d082e)) (q (w 0xbe04787d0805b 0x1ae16786151011 0x1f641d802f06cd 0x2760ea83d70875) (w 0x8da09cc3cd0769 0xb4c3a2414186e2 0x1562dc805482db 0x37a0b9c00703d9)))))))) (q (q (q (q (q (q (q (w 0x1f41b140df8412 0x5d621081ba80fb 0x87a001c4230005 0x108c0d941778382) (w 0x5be0c3816e8307 0x5da070c0e11205 0xc741754177811e 0x61e16788e6830b)) (q (w 0x1aa0d9c5c90b51 0xb3c32781bb84ca 0xf8c0b68013046a 0x1c1c175802c82db) (w 0x6f4009823510fa 0x70611c8052805b 0x71e02982cf0471 0x8d41ad81bb0409))) (q (q (w 0x7040e386a50026 0xfc4236864e8377 0x2444078707009a 0x1a943018013046a) (w 0xea026c1c1038e 0xee48081370216 0x1ff444c87331145 0xec02681890012)) (q (w 0x6ac03c80770376 0x1d1201dc1c1037a 0x9b411f864f029e 0xdb41b582eb02da) (w 0x70401d84fd00fe 0x4c11a8053038e 0x11b44a384168077 0xa2430a86f906b6)))) (q (q (q (w 0x1042026c0530472 0x2024171827f0726 0x1360298239009a 0x67401e83a510c5) (w 0x11d4219847f0bea 0x114065803f08f6 0x93c30f40778406 0x8e43a284fb00ee)) (q (w 0x2bc179886280ef 0x166c23b85ed0212 0xef4095819d08c6 0x13ac02280cb00ee) (w 0x13d4029807506e2 0x4c01d84f30406 0x1de1b6833105d6 0x24411981231095))) (q (q (w 0x6f401685f910fe 0x8e4198807709de 0x13da016c36d00a6 0xb6026802d06d6) (w 0x21c410180e909dd 0x4c1a4835309ee 0xf1a026c4eb09e6 0xdb4026841302b2)) (q (w 0x45402982390076 0x11441a81cd0396 0x136009812309d6 0x2440e2802110f9) (w 0x166411a839f0646 0x4c01d82df1096 0xb40298239009a 0x103c1ae80728077))))) (q (q (q (q (w 0x8e4026884b0076 0x14a016c02d00a6 0x1d5a016c02d00fe 0x62c024403b8386) (w 0xa72024c08d005a 0xb40c5831d1172 0x35a024c049009b 0xfc427f405383ee)) (q (w 0x1d94048817101a6 0x57c05c8053052e 0xa8c034869b07f6 0xb40c5813f0842) (w 0x20bc18080aa80a7 0x10fc05e88310122 0x62c15183fb122a 0x1de0298073805a))) (q (q (w 0x62c41883cd03c1 0x24405d802d1096 0x1bdc425808d838a 0x13fc016805300ee) (w 0xb2029c4f90842 0x44449a40778546 0x208c0fd871d0656 0x62c1fd8013046a)) (q (w 0xddc05340af805a 0x19bc27582c50d02 0xc2c12884ff03a2 0xefc057818b07f6) (w 0xb402980770d36 0x29a03bc4f90026 0x13fc0da840306e6 0xc2c3e084ab0b46)))) (q (q (q (w 0x1a6c1fd8033077e 0xb40c580130546 0x13bc27c807700a6 0x22442d480908027) (w 0xfd4361828302be 0x62c09f80a50142 0x253437b4033805a 0xca029c02d1036)) (q (w 0x62c009813f0602 0x1a400e4033805a 0x760198013005a 0x740e580bb00a5) (w 0xb40c58013027e 0x212c3fe808c8027 0xb4009818b0dee 0x24441780aa803b))) (q (q (w 0x62c396804902de 0x61c20b4033805a 0x20bc07a86e70cb6 0x2d41ec809111f2) (w 0xcc09f81bd0fee 0xb4009818b003a 0xb7418083fa803b 0x2d405288bf082e)) (q (w 0xb40c5813f037a 0x4a019c01d0026 0x242019c03300e6 0x212c3fe81c5009a) (w 0x4c00e80330dee 0xb2009c02d0316 0x28a009c013002e 0x60407d401d879e)))))) (q (q (q (q (q (w 0x9c40a283bc805b 0x13d444a84fc8067 0xbe2023c0470093 0x10c1c3824d03b6) (w 0x93c037857d0132 0x14e30d83fa809b 0x84c14986bb057d 0x1a62bb826d0036)) (q (w 0xde4278803900a1 0x5d408183bf0bea 0xdcc1b684f90842 0x15cc27982c51136) (w 0x20a01cc59909fe 0x13cc27880510746 0x9d2028c4f70842 0xa8c34b827d03ce))) (q (q (w 0x40c2ec85f500a2 0x15cc16284f702ea 0x13e4210803909f6 0xdb41b9859909fe) (w 0x1461b781de8073 0x13e2039c03905ba 0xe40c08073008e 0x16642ec823909fa)) (q (w 0x11e00984ed09f6 0xefc33640778546 0xa8c1ba81de8107 0x5d2046c039008e) (w 0x13e404684f70106 0xe42cc84ff058a 0xe40284047808e 0x82023c04700ee)))) (q (q (q (w 0x5d427b805186ea 0x13e42b982c5077e 0x11c039859909fe 0x45c062804c80ef) (w 0x13ac038830d035a 0x19b41be80f709fa 0x98431184ed0042 0x18141da86570362)) (q (w 0x13d416284f705d6 0x113401284d10072 0x1dc087856f01fe 0x15cc279805f09de) (w 0x166427f84f90842 0x15cc028804700e6 0x3d420b4039808e 0x1b5c2cc404781e6))) (q (q (w 0x3cc07a87eb05aa 0x11e32a8047059e 0x1f3201fc203007d 0xc6c2cc404d8696) (w 0x17e1e6863e80a3 0x143f040738122 0x148c173852080ef 0x2362c287668107)) (q (w 0x6a050c1b911e9 0x23dc05f40a38db6 0x45c27c40a5837a 0x99c33340ab89fe) (w 0x2be151862d04ba 0xa3a011c0230ccd 0x7630d81d9003a 0x2d60688013005d))))) (q (q (q (q (w 0xea205cc0c50225 0x98c1d640bb87fe 0x129400084690262 0xe141a884a70946) (w 0x9c00780eb0166 0x2124084816b03e2 0x43c2b780ff089a 0x8441108103096e)) (q (w 0x4c07c400185ce 0x35e1e0821481a7 0xb8c40482670045 0x1442da40e98c02) (w 0x9d43f940518032 0x19e4386807c81d7 0x1a9430180190e12 0x203c0d640f38026))) (q (q (w 0x182403688e708fa 0x843f5805f0e92 0x3d616781bd0026 0xbaa07bc84700d9) (w 0xf3403980950e62 0x14623e801300a2 0x104c039c3490be5 0x50c24081b10bda)) (q (w 0x256065820305b6 0x6fa07cc78909f5 0xe540488233034a 0x42e0de812706d6) (w 0x1c2c00c80f50b31 0x4c0de82290546 0x446151871881eb 0x13fa089c18f0485)))) (q (q (q (w 0x31407a806580ca 0x13dc06584ef00fe 0x1e8c08587fc822f 0x185401082e28217) (w 0x18b41cf835b00d6 0x3041b787e90db2 0x7343ea81f90326 0x42c0de80170026)) (q (w 0x5c27782390dce 0x31427b80cb022e 0x23a43f3406b81fa 0x8e2085c127024a) (w 0x42e0858117802e 0x874020412380ca 0x1fc06e82a3024b 0x42c009875d02b2))) (q (q (w 0x237c0a5410b8246 0x554009814902ee 0x48c437864c8247 0x4c0a4814b043a) (w 0x3d4028412382aa 0x23343f582dd101e 0x4c603f80f58322 0x4de27a80990ba9)) (q (w 0xdb41b787bf09da 0x5ec0aa81230262 0x1ac07e8013039e 0x192085c10b0256) (w 0x42e0858239002e 0x1fc45c81850271 0x1840ab81490392 0x4c08581bd0e7e))))))) (q (q (q (q (q (q (w 0x55c03281c50122 0x48e00b80618216 0x1641b6836f00ed 0x8e203bc73f0292) (w 0xb3c15f41238246 0x4c0de80768263 0x42c0ab812300c2 0x1de3d084ee80c3)) (q (w 0x1052085c3bd09f5 0x6f41194123907a 0x50e3ef8232827f 0x73a0a2c3a11139) (w 0x105a0a4c0130326 0x18f4010414f840e 0x53a01dc3d50076 0x45c4348235072a))) (q (q (w 0x21a411a803a829f 0xe640a78149022e 0xe640a4403b822e 0x48c08b414f822e) (w 0x1d404a84f68247 0xe6a04ac869022e 0x14dc29e85350302 0xe6400980950a22)) (q (w 0x13ba04ac349022e 0xdb404a81578466 0x48c16282cf0812 0x45c1ae806101fa) (w 0x25601d84fb029e 0x17d427b85f309e5 0x1ac3df8105088a 0x4541a48869046a)))) (q (q (q (w 0xb3c30f4123812a 0x80c02285dc829f 0x53c09185230a3e 0x25408a839d0466) (w 0x3f41a4835d06b6 0x21a408b806100d6 0x3f43ef8156812b 0x48e01d811700c2)) (q (w 0x11fc27980750479 0x4543df8105088a 0xb3c1ee88d5039e 0x105c3b68413058a) (w 0x21a411a839900d6 0xec04a8123022e 0x13b201dc11708e2 0x66a04ac0130132))) (q (q (w 0x111423284ef0112 0x42404a84f48247 0xdb40d8806b0246 0x21a408b81bd008a) (w 0x48e04c887a812b 0x13ec0cd825302cd 0x111c09984650b2e 0x48c084845f088a)) (q (w 0x13dc27784fd0302 0xe64035801309da 0x25402281bd0362 0x13ca04ac869022e) (w 0x18b43c4839f00e6 0x4cc2fa84fb0c72 0x1efc0848137088a 0x13d40bd80c10132))))) (q (q (q (q (w 0x13bc1b687e9039e 0x25427684f70466 0x8d401d808b024e 0x1ac07e801310d2) (w 0x64403f403b80c2 0x1842039c1cf0076 0x2562d580bf014a 0x16442e4887307de)) (q (w 0x4c1f8823301e2 0x1afc0f980a8814b 0xb8c40b867906fe 0x2741f783ed05de) (w 0x105c0ae814901ea 0x2760e782cf0c7a 0x111427d84650bc5 0x1d4114810501ea))) (q (q (w 0x13cc276807f120e 0x4c052809d09de 0xec030806b01fa 0xfc2039c073039e) (w 0x8ac3d9409d8de2 0x13cc16782c1082e 0x13ea054c07100ea 0x13b403f813301ba)) (q (w 0x13bc00980a9033a 0x41422284650076 0x1cc04e806b022a 0x16da039c0fd00c2) (w 0x1cc032409d817a 0xec03240738076 0x2f608880908153 0x2fe2d881ff1171)))) (q (q (q (w 0x4cc060c01309d9 0x2f206ec4fb032e 0x1cc05481c3038a 0x41408d80b0817b) (w 0xec03580130212 0xce41c188fa8163 0x148c28680830a42 0x17d424880dd0a4a)) (q (w 0x2c4222844708ca 0x2f417585b109f6 0xec030806b0026 0x1cc05481bd0362) (w 0x20e01d807e80e7 0x2740e7407380e6 0x15f204ec0830322 0x13bc27a84ed0f56))) (q (q (w 0x6f427d80130236 0x1efc1bc8065017e 0x64404e81b109f2 0x1cc01d806100d6) (w 0x634032409d8106 0x27604e80830076 0x13b4483856109dd 0x4c0e7817b014a)) (q (w 0x16c40e2806b01fa 0x1843df837905d6 0x1cc041809d00ca 0xb7420b40618076) (w 0x71403088bf008e 0x3f404e808b00ca 0x14201dc0830076 0x2412023c8cd0eaa)))))) (q (q (q (q (q (w 0xdcc01d406187aa 0x254010812480d7 0x44c1ba80f3059e 0x3f400981bd0546) (w 0x2522039c03b002e 0x10240988137018a 0x1c02b82e302f6 0x8c0e9883707e6)) (q (w 0x1934333882d0fe6 0xec1ba87bf0026 0x19403984ef0266 0xa8c27d801700d6) (w 0x1224062813680af 0x14c10b840902f6 0x7dc00382e307e6 0x1b5407581d30de6))) (q (q (w 0x4cc3df80131026 0x1cbc1ba84fb09de 0x1cc02380570546 0x5c03580650076) (w 0xb0407b858880a7 0x105c1aa833f03b2 0x14c167826f0cde 0x4c151872f00ae)) (q (w 0x19401d8073008e 0x1e9a023c01700d6 0x1f22029c2dd081a 0x204c12f82ed01be) (w 0xa8c42880510046 0x72407680530cde 0xec1ba8047038a 0x5c035806500e6)))) (q (q (q (w 0xdac03f801309da 0x186c46d40178076 0x11e1b8807e8077 0x202a02bc01709d6) (w 0xe6407a406b8546 0xaa039c057031e 0xfbc2ff407f802e 0x1b5c21740838c36)) (q (w 0x1cbc039863d07e6 0xdec02b83990106 0x22e00b84eb105e 0xe0c02180b90671) (w 0xa5c0ed82f5009e 0x1dc457809300ce 0x116c23b856f0bda 0xefc1d484bd0976))) (q (q (w 0x13d417380830116 0x47c03f837b09e2 0x15c1cc84f902f6 0x2d4277813309ee) (w 0x13b4417807309f6 0x13e009801709d6 0x15c447806b0121 0x13e027801709d6)) (q (w 0x13c02bc0170109 0xd5430d8752809f 0x1ce238804e80d7 0xb0425e80710c69) (w 0xec13082270756 0x15c0d8801f0cde 0x14c1bd81910732 0x5c2758073009e))))) (q (q (q (q (w 0xf3427d8133077e 0x8c4288812803f 0xf3400f82a30cde 0x13c029837d06f6) (w 0x644076801709d6 0xa8c31f401f80e6 0x13ac0238073003e 0x13bc00984ed002e)) (q (w 0x13ea00fc04f037a 0x7c0324023876e 0x5e00b84eb06e2 0x200a00fc0450a1d) (w 0xee0c7815b00d6 0x13ea023c26d09f5 0xed427d404f827a 0x15e1d082ee80a7))) (q (q (w 0x9d2032c3a10295 0x9ac27d406b8742 0x1de13884fa80e7 0x168203fc3b309f5) (w 0x1a3427d40838742 0x24e35384fa8117 0x9204ec3a10bdd 0x5c07d4025802e)) (q (w 0x2a600b80fe814b 0x40a058c0170191 0x5c08340b9802e 0x2fe00b810e817b) (w 0x13ea064c4e909f5 0x1e3427d40dd8d0e 0x3ae3c584fa81bf 0x1e42076c3a10d8d)))) (q (q (q (w 0x5c08c40f38742 0x3de3b884fa81eb 0x13ea07dc5b109f5 0x1f2c27d406380c6) (w 0x40e3f584fa81ff 0x13ea083c3a10e8d 0x5c0a8410990ee 0x44600b8160821f)) (q (w 0x5aa089c8cd09f5 0x5c0bc4117802e 0x46e00b81988233 0x1f7a08fc01703a1) (w 0xe843b141238742 0x49e00b876a824b 0x13ea061c0c309f5 0x8427d41378af6))) (q (q (w 0x1be00b806e8043 0x13ea04fc09f09f5 0xe84375413d8aee 0x5600a84fa8293) (w 0x13ea0a5c3a10e15 0x16d427d41398272 0x5461d0877c829f 0x8420abc01703dd)) (q (w 0x5c105415f802e 0x5060a084fa82c3 0xba03ec3a100f9 0x1a427d402f8742) (w 0x12600b804880d3 0x13ea016c0170059 0xcc27d405f80be 0x28605084fa8067))))))))) (q (q (q (q (q (q (q (w 0x13ea00ec01d09f5 0x6427d40af815e 0x23604684fa8033 0x13ea0b5c3a10439) (w 0xe8405a40a38146 0x600b8000816b 0x13ea00bc0e909f5 0xe840a1405180a2)) (q (w 0x18603084fa81d3 0x6b2035c27b00d5 0x86207bc0f7015a 0x43c0cd4143808e) (w 0x1d603a82c7036a 0x43e05f82e7118d 0x13d427b85bd1029 0xd2c101815682db))) (q (q (w 0x4dc02c810882af 0x20a06fc0df01f2 0xd2c087408387de 0x204008824c82df) (w 0x11bc10d401184ca 0xc27e4171849a 0x10bc27a84f9120e 0x20412c827f06f2)) (q (w 0x440b8824f04ae 0x16c1be803709d6 0xdd414682890026 0xe02d80130e56) (w 0x7c2f240118e96 0x19ba00fc1170152 0x9040ab40378042 0xbd402583ac8103)))) (q (q (q (w 0x1a434486148097 0xd0c04e4069808e 0x4ac1df8022813b 0x20e0ae8082822f) (w 0x6ca0abc39902b5 0x6f4074415b8026 0x2be12c80ae81d3 0xafa0aec24f02c9)) (q (w 0xcc06f4171808e 0x60c37185ba82eb 0x53c02f81e482ef 0x13e027810a80bf) (w 0x4ba0bcc001021d 0x19c0b34185858e 0x18220bbc09902ee 0x75400a40118022))) (q (q (w 0x3d200ac61b003a 0x13aa006c00d001e 0xc6c168400f81a2 0x194a00cc019029e) (w 0x984085401d8476 0xb3c03440d18256 0x53e152870480d3 0x104200cc0dd0031)) (q (w 0xefc130864b0e3e 0x1b206ec3a9075a 0x1b614b828f00ee 0x5602380930029) (w 0x4e407d8077028d 0xde05780368127 0x2ea039c073057d 0x2be27a816d05ce))))) (q (q (q (q (w 0xb9c04c800108cd 0x2c424884f502da 0x2bc06580b90bea 0x2c425c81330222) (w 0x13aa000c0b90bea 0x406a40af823e 0x2ee06580d48003 0xdd42788377015d)) (q (w 0x13f427c84f5061a 0x22bc033804a815f 0x2a422d85bd0266 0x12e05884b90922) (w 0x27c03b81470045 0xa6c1df804b00c2 0x13040c081830092 0xc3405782eb004a))) (q (q (w 0x13bc27c84f509fa 0x1efc08c40238026 0x44018404b920e 0x12c27540318546) (w 0x13d4018806186ee 0x16f409980dc80ef 0x4c16781570126 0x16c035409389de)) (q (w 0xa8c14b828f00a2 0x13c412887d303b6 0x13dc04984f30062 0x11e417584f909ea) (w 0x1dc05884b9017a 0x94405540238046 0x13f427b84f1061a 0x182018c4f909ea)))) (q (q (q (w 0xeb2028c4f506ea 0x4cc08d865301ca 0x17d405884b90b7a 0xb1406f84f70172) (w 0x1d40da812709e6 0x13d427f84f7014e 0xbac00984ef09f2 0x2a421980bd0906)) (q (w 0x8c028802509a2 0x13dc00084ee8047 0xf406885fc8003 0x13cc05b808906e2) (w 0x13c40c0800101be 0x2a4241845b06de 0x13bc27a84fd017a 0x8c1b582eb0026))) (q (q (w 0x4cc05d81968003 0x6d4054843309ee 0x13cc06f84ff09de 0x120c21984d100ea) (w 0x13dc05e80a9004a 0xe6400984ef09fe 0x8c000836b05d6 0x432011c3730003)) (q (w 0xdec27589070f7e 0x8c054844d06f2 0x36c27540238002 0x16e07e80e280a3) (w 0x13aa030c0d909d5 0x3f4077406b8242 0x1de07984ea80eb 0x13aa044c5a709d5)))))) (q (q (q (q (q (w 0x3f41194093911e 0x2be07e8938813f 0x13aa046c08d09d5 0x3f407440b5816a) (w 0x2ee07e813e8173 0x13aa056c0ad09d5 0x3f40a740cb81ee 0x8c1b6800081a3)) (q (w 0x58a000c01309da 0x2a4052845b022e 0x36608b82148047 0xe206dc225062d) (w 0x46151866f0022 0x201cc31b01a1 0x5443f640d1832a 0x6f4049809081bb))) (q (q (w 0xbc01dc0010076 0x5ac10c40938002 0x436281af00ee 0x38e0b784fe81bf) (w 0x2072c13b0001 0x14400040e98372 0x1e603c800080a3 0x2077c1a50001)) (q (w 0x6a400040f38342 0x3ee0d7800081ef 0x2007c00f0001 0x6f4000406180c2) (w 0x4360cf800081fb 0x2088c1a30001 0x1d400041178b52 0x46e2f5800080eb)))) (q (q (q (w 0x208fc7770001 0x1dc00041218d4a 0x49e373800080ef 0x2099c7fd0001) (w 0x201c000413b8c62 0x51e2e88000827f 0x33a043c0870001 0x1e8c00040cf81a2)) (q (w 0x34e069800081a3 0x20a5c14b0001 0x5cc000414f8c06 0x55e0df800082a3) (w 0x204fc09f0001 0x1f400041418282 0x56e0ad800080fb 0x2076c0ed0001))) (q (q (w 0xcc000402f805e 0x28605080008067 0x20b6c5ab0001 0x21cc000408d811a) (w 0x2d605a800082df 0x205cc0b90001 0x25400041738d8a 0x2ee05d8000812b)) (q (w 0x2056c0ad0001 0x13c00040cb8196 0x3e407781428003 0x5d40518008809f) (w 0x22409940a3808e 0x14ac29888cf02f6 0xf84064805482eb 0x3ac07f80470146))))) (q (q (q (q (w 0x28e0fa854480ab 0x32608680e5020d 0x39608f80dd01ed 0x3ae093800f0075) (w 0x2e028800b0159 0x1dc005808501bd 0x274160400b8056 0x354018409d859e)) (q (w 0x14410c8265013a 0xac005800501da 0xb2c039400b80ee 0xbac043808c80e7) (w 0x4c441c801b0116 0x2c039804702e2 0x354064816c8017 0x1ce0078085015a))) (q (q (w 0x3540b6814901b9 0x3c0428073000a 0x13d407184f680e7 0x1940aa81ce80ef) (w 0x21401840878292 0x13c412584f28117 0x22a046c4f509ee 0x1ce039802b01aa)) (q (w 0x49c045c02b0061 0x1ce06a808500e6 0xa6c0b080a50a79 0x3840ba801b0692) (w 0x5ec1df807f082e 0xac01084f90196 0x3f40b6813301a6 0x14401284c1018a)))) (q (q (q (w 0x3c050809100d6 0x144039800b0116 0x13cc05381608017 0x6e27b84ff09e2) (w 0xc2005c0d50015 0x2c0158085024e 0x1dc27c400b81aa 0xe9c01680a280d7)) (q (w 0x19e4130829b09da 0x105c1df807d0e3e 0x2c425c82cf0fda 0x3c06280d500d6) (w 0x234028800b0222 0x14401580bf0bda 0x35c28b4051818a 0x1ce28d85150a3a))) (q (q (w 0x14405a80fd01c9 0xac0428031010a 0x8ac327405181aa 0x190c1678417027a) (w 0x1e402380f900aa 0x144015808505d6 0x2240e740778016 0x3cc1df804902f6)) (q (w 0x984085800100a6 0x13c427980b7007a 0xbac02880d509f2 0x9426080bd0906) (w 0x214005807100ee 0xe6401d40018056 0x2c06a806a8017 0x2e00080c5001e))))))) (q (q (q (q (q (q (w 0xac06f400f810a 0x1ea01dc085001e 0x13d427884f30b7a 0x35405f85ed0056) (w 0x21401d800b024e 0x184027801a8017 0x21406a802b018a 0x20dc347401b806a)) (q (w 0x2440c8802b008e 0x1f4a01dc0a10276 0x1ec12880ab05e2 0x13dc27884f309f2) (w 0x2fc23c85ed09ea 0x6c01d8049817a 0x354042802b01d6 0x54a005c0010016))) (q (q (w 0x4b40be81b70792 0x2cc0738029019e 0x16f402681650ca6 0x1ac27f84f904a2) (w 0x13d427684f709e2 0x2fc25485ed0056 0x404980a9004a 0x3e06a8085001e)) (q (w 0x4dc00482a300c5 0x3c005803500f2 0x4e402440098002 0x13cc05b803d04c2) (w 0x1c405e848309e2 0x2c01a80d50056 0x400780850012 0x7a000c09b0026)))) (q (q (q (w 0x20c0994009920e 0x1e141ba80af0fae 0x16400280070526 0x5b407e806502d6) (w 0xdd4004400b8002 0x1aa004c0c50002 0x26004800b018a 0x140b580590f09)) (q (w 0x1607680fb06ea 0x61429b400b8012 0x215c47d400f81ae 0x46a00dc5470a9e) (w 0x6c007812f058a 0x4ac039812509fa 0x3b407d81b100ea 0x15bc00481270296))) (q (q (w 0x2c05884b9017e 0x164326400b8002 0x1407680fb00ea 0x1600080090016) (w 0x2c42cb88f102c5 0x51407881068013 0xdac003805a8017 0x49c0b6812300ca)) (q (w 0x12003c0050002 0x5fc0b1400f86d6 0x9c2eb401b825a 0x43c0af800d069e) (w 0x774434400d80de 0x6c09a800d019a 0x26404b84670752 0x13f427b84ff0b7a))))) (q (q (q (q (w 0x2fc2b784f50bb2 0x405884b90b2e 0x1c002800f09da 0x2cc06380da801b) (w 0x69c00dc11900de 0x23ec23381f10e6a 0x13d427b84ff0b7a 0x2fc058856f0972)) (q (w 0x1c1c08001001e 0x13b4002800d07c6 0x13d43af857c800b 0x3a40b98147018a) (w 0x405f859b000a 0x564482400589da 0x412003c08f0176 0x12a006c0bf0b36))) (q (q (w 0xdac27a84ed06ea 0x4d4066400f8002 0x6c1e080970752 0x2c425c873500de) (w 0x23ec04c80f503e2 0x2a200dc0bf0ade 0x427a80991216 0x4040ae824c803f)) (q (w 0x194c100801f0086 0x17b41b784f900d6 0x76c27f85bd017e 0x26400784f701ea) (w 0x6a012c00109ea 0x3d40ee8381008a 0x7a00dc0010132 0x13c400d84f9003a)))) (q (q (q (w 0x16f405f85ed004a 0x3c27b80f509fe 0x6e00084f50132 0x194043839502ad) (w 0x7605c805d01de 0x39200fc17901e9 0x31400e80fd005e 0x13d427b8099003e)) (q (w 0x4002801b07fa 0x482002c4ed001e 0x4fc279880f05a2 0x94401c8115007e) (w 0x52c062800b001a 0x15c00280fd000e 0x427b80bd08f2 0x1e00288a109f2))) (q (q (w 0x1e003836d0009 0xde400387bf0001 0x1e0028373000a 0x532005c3730009) (w 0x13fc27884f9120e 0x2c000800d89ee 0xde4002836d000e 0x1b2002c013000a)) (q (w 0x62003c2e30252 0x544395400b800a 0xda007c1090286 0x239c0034019800a) (w 0xd541a08615024e 0x4c03480210242 0x82003c00506e6 0x2e00281130016)))))) (q (q (q (q (w 0x11c167871f0c9d 0x1fc020401b82de 0x13b200ec013012a 0x7414d84fd005a) (w 0xdb400580d3077e 0x1400d801301fa 0x741ad86148017 0x484005814f1282)) (q (w 0x4003801b0042 0x12c27a4007800a 0x4c1b584ed0002 0x241c040400b86e6) (w 0x5401084f30f7e 0xdb427c84f10002 0x1c27b84ff000a 0x23f40e740158016))) (q (q (w 0x1fcc07983ef01a2 0x3c02380f901fe 0x6401981410026 0xbac00080051282) (w 0x32007c0150016 0x4005800706da 0xa6c00b8030801b 0x60402a80230042)) (q (w 0x13b427a84fd0132 0x2c007800d05d6 0x4c0028001000e 0x17a005c379000f) (w 0x4e411780030c36 0xdbc07e81130206 0xe002837505d6 0x36000815b0175)))) (q (q (q (w 0x4004818109f9 0x2c001800d0256 0x146a004c00706ea 0xa6c0048513023a) (w 0xefc006807f0fe6 0xbac019800301a6 0x141ba836f09f2 0xe00580070026)) (q (w 0x4ac0bd8117013d 0x26000816902ce 0x240b481b101b1 0x30c0084009800a) (w 0x13e404c800900ce 0x165c27a84f709fe 0xdbc00180010162 0x2c002837505d6))) (q (w 0x13e2001c0c1000e 0x165c248836f02ee 0x13d427e80b10302 0x2c00180070002) (w 0x1309da 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h80 h95 h96 h107 h111 h112 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3897 u15 15) u72 72) u79 79)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u14 := (R (R (R Z3940 u15 15) u78 78) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2542920 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1852,(R Z3198 u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z668 u78 78) u79 79),(R u98 Z2154 98),Z3738,(R (R Z668 u78 78) u79 79)⟩,⟨Z1132,(R u119 Z2627 119),Z4028,Z1132⟩,⟨(R u12 Z1404 12),Z2859,(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1911 34),(R u63 Z3266 63),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z952,(R u112 (R u107 Z2254 107) 112),Z3809,Z952⟩,⟨(R u96 Z1213 96),Z2691,Z4059,(R u96 Z1213 96)⟩,⟨Z1479,Z2912,Z1479,Z1479⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R Z1983 u55 55),Z3517,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z1011 82),(R (R Z2326 u111 111) u125 125),Z3858,(R u82 Z1011 82)⟩,⟨Z1274,(R u119 Z2730 119),Z4154,Z1274⟩,⟨Z1535,Z2966,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z452 65),Z2064,Z3593,(R u65 Z452 65)⟩,⟨(R Z1071 u81 81),(R u112 (R u80 Z2479 80) 112),Z3882,(R Z1071 u81 81)⟩,⟨Z1343,Z2799,Z1343,Z1343⟩,⟨(R u107 Z1777 107),(R Z3017 u114 114),(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1886,Z3220,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u107 Z2200 107),Z3763,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2644 u123 123),Z4032,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u96 Z1425 96),(R Z2880 u55 55),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1936 98),Z3328,(R u1 Z213 1)⟩,⟨(R Z964 u81 81),(R u112 Z2266 112),Z3826,(R Z964 u81 81)⟩,⟨(R Z1231 u72 72),(R Z2695 u114 114),Z4063,(R Z1231 u72 72)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u119 Z1994 119),Z3540,(R (R Z347 u72 72) u79 79)⟩,⟨Z1032,(R u14 Z2349 14),Z3862,Z1032⟩,⟨(R Z1283 u81 81),Z2753,Z4158,(R Z1283 u81 81)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z2972,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩⟩,⟨⟨(R u107 Z554 107),(R u107 Z2094 107),Z3620,(R u107 Z554 107)⟩,⟨(R u18 Z1081 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3886,(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2805 u114 114),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u107 Z1790 107),(R Z3094 u59 59),(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1893,(R (R Z3224 u125 125) u128 128),(R u1 Z104 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u107 Z2218 107) u111 111),Z3787,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u119 Z1168 119),Z2654,Z4040,(R u119 Z1168 119)⟩,⟨(R u96 Z1438 96),(R u119 Z2886 119),(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1949 98),Z3337,(R u65 Z232 65)⟩,⟨(R u18 Z981 18),(R Z2301 u61 61),Z3830,(R u18 Z981 18)⟩,⟨Z1245,Z2700,Z4112,Z1245⟩,⟨Z1500,Z2947,Z1500,Z1500⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R u8 Z2021 8),Z3570,(R (R u8 Z377 8) u16 16)⟩,⟨Z1051,Z2361,Z3873,Z1051⟩,⟨(R u18 Z1299 18),(R Z2779 u50 50),Z4162,(R u18 Z1299 18)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2995,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z618,(R u107 Z2106 107),Z3644,Z618⟩,⟨(R u82 Z1109 82),Z2597,(R (R Z3969 u15 15) u79 79),(R u82 Z1109 82)⟩,⟨Z1381,(R u127 (R u119 Z2841 119) 127),Z1381,Z1381⟩,⟨(R u34 Z1802 34),Z3117,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1901 u97 97),(R Z3229 u128 128),(R u65 Z128 65)⟩,⟨Z935,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3801,Z935⟩,⟨(R u8 Z1188 8),Z2678,Z4047,(R u8 Z1188 8)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u119 Z2892 119),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z244,Z1969,Z3458,Z244⟩,⟨(R u82 Z1000 82),Z2311,Z3837,(R u82 Z1000 82)⟩,⟨Z1265,(R (R Z2722 u55 55) u61 61),Z4129,Z1265⟩,⟨(R u96 Z1527 96),(R (R Z2961 u123 123) u125 125),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2045 112),Z3577,(R u65 Z446 65)⟩,⟨Z1063,(R Z2380 u78 78),Z3877,Z1063⟩,⟨(R u82 Z1323 82),Z2789,Z4166,(R u82 Z1323 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3004,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z664,(R u34 Z2134 34),Z3686,Z664⟩,⟨(R u82 Z1121 82),(R (R Z2619 u55 55) u59 59),(R (R Z3977 u15 15) u79 79),(R u82 Z1121 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2849 119) 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),(R Z3121 u123 123),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1866,(R Z3199 u61 61),(R u65 Z24 65)⟩,⟨(R Z669 u78 78),(R u98 Z2157 98),Z3739,(R Z669 u78 78)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2630,Z4029,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u12 Z1410 12),Z2870,(R u12 Z1410 12),(R u12 Z1410 12)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u34 Z1916 34),(R u63 Z3269 63),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z960,(R u112 (R u107 Z2255 107) 112),Z3810,Z960⟩,⟨(R u96 Z1217 96),Z2692,Z4060,(R u96 Z1217 96)⟩,⟨Z1481,Z2920,Z1481,Z1481⟩⟩,⟨⟨Z300,(R Z1984 u55 55),Z3536,Z300⟩,⟨Z1021,(R (R Z2328 u111 111) u125 125),Z3859,Z1021⟩,⟨Z1277,Z2736,Z4155,Z1277⟩,⟨(R u96 Z1539 96),Z2968,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z2074,Z3594,(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1072 u81 81),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3883,(R Z1072 u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2800 u114 114),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u107 Z1780 107),Z3071,(R u107 Z1780 107),(R u107 Z1780 107)⟩⟩⟩,⟨⟨⟨Z88,Z1887,Z3221,Z88⟩,⟨(R u82 Z906 82),(R u107 Z2205 107),Z3765,(R u82 Z906 82)⟩,⟨Z1156,Z2647,Z4033,Z1156⟩,⟨(R u96 Z1427 96),(R Z2881 u55 55),(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1937 98),Z3331,(R u65 Z221 65)⟩,⟨(R Z966 u81 81),(R Z2297 u61 61),Z3827,(R Z966 u81 81)⟩,⟨Z1235,(R Z2696 u114 114),Z4108,Z1235⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u119 Z1996 119),Z3542,(R (R Z348 u72 72) u79 79)⟩,⟨Z1038,(R u112 Z2356 112),Z3864,Z1038⟩,⟨(R Z1285 u81 81),Z2755,Z4159,(R Z1285 u81 81)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z2978,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩⟩,⟨⟨(R u107 Z558 107),Z2096,Z3633,(R u107 Z558 107)⟩,⟨(R u18 Z1089 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3963 u15 15) u79 79),(R u18 Z1089 18)⟩,⟨Z1369,(R u127 (R u119 Z2834 119) 127),Z1369,Z1369⟩,⟨(R u107 Z1792 107),(R Z3096 u59 59),(R u107 Z1792 107),(R u107 Z1792 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1898,(R (R Z3225 u125 125) u128 128),(R u65 Z125 65)⟩,⟨Z917,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3789,Z917⟩,⟨(R Z1176 u95 95),Z2655,Z4044,(R Z1176 u95 95)⟩,⟨(R Z1444 u76 76),(R u119 Z2888 119),(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩,⟨⟨(R u65 Z237 65),Z1955,Z3339,(R u65 Z237 65)⟩,⟨(R u18 Z983 18),(R Z2302 u61 61),Z3832,(R u18 Z983 18)⟩,⟨Z1248,Z2707,Z4113,Z1248⟩,⟨(R u14 Z1506 14),Z2948,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R u8 Z2030 8),Z3572,(R (R u8 Z378 8) u16 16)⟩,⟨Z1057,Z2363,Z3874,Z1057⟩,⟨Z1311,Z2781,Z4163,Z1311⟩,⟨(R u98 Z1735 98),Z2997,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u14 Z624 14),Z2109,Z3680,(R u14 Z624 14)⟩,⟨(R u82 Z1113 82),Z2610,(R (R Z3971 u15 15) u79 79),(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2843 119) 127),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1903 u97 97),(R u63 Z3235 63),(R u65 Z129 65)⟩,⟨Z936,Z2223,Z3803,Z936⟩,⟨(R u8 Z1192 8),Z2681,Z4048,(R u8 Z1192 8)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2897,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1971,Z3488,(R u14 (R u8 Z249 8) 14)⟩,⟨(R u82 Z1007 82),(R (R Z2323 u111 111) u125 125),Z3839,(R u82 Z1007 82)⟩,⟨Z1267,(R (R Z2724 u55 55) u61 61),Z4130,Z1267⟩,⟨(R u96 Z1528 96),(R Z2962 u123 123),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2051 112),Z3579,(R u65 Z447 65)⟩,⟨Z1064,(R u63 Z2396 63),Z3879,Z1064⟩,⟨(R u82 Z1325 82),Z2793,Z4167,(R u82 Z1325 82)⟩,⟨Z1746,(R Z3013 u114 114),Z1746,Z1746⟩⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R u98 Z2145 98),Z3688,(R (R Z665 u78 78) u79 79)⟩,⟨Z1126,(R (R Z2620 u55 55) u59 59),(R (R Z3978 u15 15) u79 79),Z1126⟩,⟨Z1394,(R u127 (R u119 Z2850 119) 127),Z1394,Z1394⟩,⟨(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1880,(R Z3200 u61 61),(R u65 Z25 65)⟩,⟨(R (R u14 Z694 14) u16 16),(R u98 Z2160 98),Z3741,(R (R u14 Z694 14) u16 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u119 Z2632 119),Z4030,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u96 Z1421 96),Z2872,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z194,(R u34 Z1922 34),Z3317,Z194⟩,⟨Z961,(R u107 Z2257 107),Z3813,Z961⟩,⟨(R u96 Z1223 96),Z2693,Z4061,(R u96 Z1223 96)⟩,⟨Z1490,Z2932,Z1490,Z1490⟩⟩,⟨⟨(R u8 Z310 8),Z1985,Z3538,(R u8 Z310 8)⟩,⟨Z1023,Z2329,Z3860,Z1023⟩,⟨Z1280,(R u119 Z2739 119),Z4156,Z1280⟩,⟨(R u96 Z1541 96),Z2969,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u107 Z2091 107),Z3595,(R u14 (R u12 Z471 12) 14)⟩,⟨Z1076,Z2488,Z3884,Z1076⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2801 u114 114),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u107 Z1781 107),(R Z3092 u59 59),(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1888,Z3222,(R u1 Z100 1)⟩,⟨(R u82 Z907 82),(R u107 Z2211 107),Z3784,(R u82 Z907 82)⟩,⟨(R u119 Z1159 119),Z2652,Z4034,(R u119 Z1159 119)⟩,⟨Z1429,(R Z2883 u55 55),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1943 98),Z3333,(R u65 Z227 65)⟩,⟨(R u18 Z971 18),(R Z2299 u61 61),Z3828,(R u18 Z971 18)⟩,⟨Z1239,(R Z2697 u114 114),Z4110,Z1239⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R Z2006 u111 111),Z3543,(R (R Z350 u72 72) u79 79)⟩,⟨Z1039,(R u112 Z2357 112),Z3866,Z1039⟩,⟨(R Z1286 u81 81),Z2761,Z4160,(R Z1286 u81 81)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z2992,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R u107 Z2102 107),Z3635,(R (R Z559 u76 76) u79 79)⟩,⟨(R u82 Z1103 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3964 u15 15) u79 79),(R u82 Z1103 82)⟩,⟨Z1370,(R u127 (R u119 Z2837 119) 127),Z1370,Z1370⟩,⟨(R Z1795 u97 97),Z3112,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1899 u97 97),(R (R Z3226 u125 125) u128 128),(R u65 Z126 65)⟩,⟨Z924,(R (R u107 Z2220 107) u123 123),Z3792,Z924⟩,⟨Z1182,Z2656,Z4045,Z1182⟩,⟨Z1447,(R u119 Z2889 119),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z238 65),Z1958,Z3341,(R u65 Z238 65)⟩,⟨(R u82 Z997 82),Z2307,Z3833,(R u82 Z997 82)⟩,⟨Z1251,Z2710,Z4127,Z1251⟩,⟨(R u14 Z1510 14),(R (R Z2959 u123 123) u125 125),(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩,⟨⟨(R u1 Z426 1),(R u112 Z2039 112),Z3574,(R u1 Z426 1)⟩,⟨Z1058,(R u112 Z2367 112),Z3875,Z1058⟩,⟨(R u82 Z1316 82),Z2787,Z4164,(R u82 Z1316 82)⟩,⟨(R u98 Z1736 98),Z2998,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u14 Z628 14),(R Z2115 u97 97),Z3682,(R u14 Z628 14)⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),(R (R Z3975 u15 15) u79 79),(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),(R (R Z3119 u123 123) u128 128),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1905,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z130 65)⟩,⟨Z948,(R u12 Z2239 12),Z3805,Z948⟩,⟨(R u8 Z1198 8),Z2682,Z4049,(R u8 Z1198 8)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2901,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z1979 u55 55),Z3495,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u82 Z1009 82),(R Z2324 u111 111),Z3841,(R u82 Z1009 82)⟩,⟨Z1268,(R (R Z2726 u55 55) u61 61),Z4131,Z1268⟩,⟨(R u96 Z1530 96),(R (R Z2964 u123 123) u125 125),(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u112 Z2054 112),Z3589,(R u65 Z449 65)⟩,⟨Z1069,(R u112 (R u80 Z2474 80) 112),Z3880,Z1069⟩,⟨(R u82 Z1329 82),Z2794,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1765,(R Z3015 u114 114),Z1765,Z1765⟩⟩,⟨⟨(R (R Z666 u78 78) u79 79),(R u98 Z2148 98),Z3733,(R (R Z666 u78 78) u79 79)⟩,⟨Z1129,(R u119 Z2621 119),(R (R Z3979 u15 15) u79 79),Z1129⟩,⟨(R u12 Z1397 12),(R u127 (R u119 Z2852 119) 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u98 Z1839 98),Z3177,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1882,(R Z3201 u61 61),(R u65 Z28 65)⟩,⟨(R (R u14 Z695 14) u16 16),(R u107 Z2198 107),Z3756,(R (R u14 Z695 14) u16 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u119 Z2633 119),Z4031,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1424,Z2878,Z1424,Z1424⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1932 98),Z3318,(R u1 Z207 1)⟩,⟨Z963,(R u112 Z2261 112),Z3817,Z963⟩,⟨(R u96 Z1226 96),(R Z2694 u114 114),Z4062,(R u96 Z1226 96)⟩,⟨(R Z1494 u95 95),(R (R Z2933 u59 59) u61 61),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z342,(R u119 Z1990 119),Z3539,Z342⟩,⟨Z1027,(R u14 Z2339 14),Z3861,Z1027⟩,⟨(R Z1282 u81 81),(R Z2751 u125 125),Z4157,(R Z1282 u81 81)⟩,⟨(R Z1551 u78 78),Z2971,(R Z1551 u78 78),(R Z1551 u78 78)⟩⟩,⟨⟨Z512,(R u107 Z2093 107),Z3596,Z512⟩,⟨(R u18 Z1077 18),Z2499,Z3885,(R u18 Z1077 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2802 u114 114),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u107 Z1789 107),(R Z3093 u59 59),(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1892,Z3223,(R u1 Z101 1)⟩,⟨(R u82 Z910 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3786,(R u82 Z910 82)⟩,⟨(R u119 Z1162 119),Z2653,Z4038,(R u119 Z1162 119)⟩,⟨(R u96 Z1433 96),(R Z2884 u55 55),(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1948 98),Z3335,(R u65 Z231 65)⟩,⟨(R u18 Z972 18),(R Z2300 u61 61),Z3829,(R u18 Z972 18)⟩,⟨Z1242,(R Z2699 u114 114),Z4111,Z1242⟩,⟨(R (R Z1499 u95 95) u125 125),Z2946,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z2011,Z3564,(R (R Z351 u72 72) u79 79)⟩,⟨(R Z1044 u17 17),(R u112 Z2358 112),Z3868,(R Z1044 u17 17)⟩,⟨(R u18 Z1293 18),Z2762,Z4161,(R u18 Z1293 18)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2994,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u12 Z585 12),(R u107 Z2103 107),Z3639,(R u12 Z585 12)⟩,⟨(R u82 Z1107 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3965 u15 15) u79 79),(R u82 Z1107 82)⟩,⟨Z1375,(R u127 (R u119 Z2840 119) 127),Z1375,Z1375⟩,⟨(R u34 Z1800 34),Z3113,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1900 u97 97),(R (R Z3227 u125 125) u128 128),(R u65 Z127 65)⟩,⟨Z926,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3800,Z926⟩,⟨(R u8 Z1185 8),(R Z2673 u50 50),Z4046,(R u8 Z1185 8)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u119 Z2891 119),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z239 65),Z1959,Z3399,(R u65 Z239 65)⟩,⟨(R u82 Z998 82),Z2309,Z3835,(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),Z4128,Z1262⟩,⟨(R u14 Z1519 14),(R (R Z2960 u123 123) u125 125),(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u65 Z443 65),(R u112 Z2042 112),Z3575,(R u65 Z443 65)⟩,⟨Z1059,(R u112 Z2369 112),Z3876,Z1059⟩,⟨(R u82 Z1319 82),Z2788,Z4165,(R u82 Z1319 82)⟩,⟨(R u98 Z1739 98),Z3003,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z663,(R u34 Z2122 34),Z3684,Z663⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),(R (R Z3976 u15 15) u79 79),(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2847 119) 127),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),(R (R Z3120 u123 123) u128 128),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R u34 Z1910 34),(R u63 Z3265 63),(R u12 (R u8 Z158 8) 12)⟩,⟨Z951,(R u112 (R u107 Z2250 107) 112),Z3806,Z951⟩,⟨(R u96 Z1210 96),Z2690,Z4055,(R u96 Z1210 96)⟩,⟨Z1478,(R Z2911 u128 128),Z1478,Z1478⟩⟩,⟨⟨Z283,(R Z1982 u55 55),Z3496,Z283⟩,⟨(R u82 Z1010 82),(R (R Z2325 u111 111) u125 125),Z3854,(R u82 Z1010 82)⟩,⟨Z1273,(R u119 Z2729 119),Z4153,Z1273⟩,⟨Z1533,Z2965,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z450 65),(R Z2060 u72 72),Z3591,(R u65 Z450 65)⟩,⟨(R Z1070 u81 81),(R u112 (R u80 Z2476 80) 112),Z3881,(R Z1070 u81 81)⟩,⟨(R u82 Z1332 82),Z2795,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1768 u33 33) u43 43),(R Z3016 u114 114),(R (R Z1768 u33 33) u43 43),(R (R Z1768 u33 33) u43 43)⟩⟩,⟨⟨(R (R Z667 u78 78) u79 79),(R u98 Z2151 98),Z3735,(R (R Z667 u78 78) u79 79)⟩,⟨Z1130,Z2623,(R (R Z3980 u15 15) u79 79),Z1130⟩,⟨Z1398,(R u119 Z2855 119),Z1398,Z1398⟩,⟨Z1850,Z3195,Z1850,Z1850⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
