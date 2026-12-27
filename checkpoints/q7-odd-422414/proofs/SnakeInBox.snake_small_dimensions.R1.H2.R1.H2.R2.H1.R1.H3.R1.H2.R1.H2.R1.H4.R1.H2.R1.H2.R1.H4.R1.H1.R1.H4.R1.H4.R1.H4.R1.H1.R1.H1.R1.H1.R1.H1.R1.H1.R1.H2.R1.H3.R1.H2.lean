import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123157785346106) (lf 90119) (lf 90119)) (lf 1384585) (lf 14027432077) (lf 16443662563)) (node (lf 122891) (lf 62125695688721) (lf 14832804051) (lf 3244315)) (node (lf 118207768879251) (lf 100617260679318) (lf 1558296054712582170) (lf 3457359)) (node (lf 2214797329) (lf 106115489988768) (lf 127008761233574) (lf 3359103))) (node (node (node (lf 9597689991) (lf 119861129461846) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 5436416017) (lf 136355885252788)) (node (lf 114909770817677) (lf 106114751766673) (lf 1540279456911376406) (lf 3162411)) (node (lf 7969714099905612644488) (lf 16711491737) (lf 123709890977997) (lf 3490139)) (node (lf 106113677893785) (lf 118210990497927) (lf 136905372803241) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 133055940280416) (lf 1138699) (lf 1138699)) (lf 12685025453) (lf 1080978823225868432) (lf 1925339)) (node (lf 10403111059) (lf 63225610002451) (lf 53332287348761) (lf 3408183)) (node (lf 120407060603019) (lf 12685107379) (lf 12987084341976047943712) (lf 3457383)) (node (lf 1482925) (lf 13490512009) (lf 62129722712141) (lf 133051108442136))) (node (node (lf 95117487743115) (lf 97318524510351) (lf 133605361377491) (lf 3285391)) (node (lf 954862087250813074) (lf 7852236853) (lf 136903762043081) (lf 3506497)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 16242229475) (lf 3457393)) (node (lf 100617059360903) (lf 120410282221707) (lf 132507057856721) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 133053390143546) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 8707854109071898132620) (lf 16309182643)) (node (lf 3154239495) (lf 62126769446929) (lf 16443449557) (lf 3440927)) (node (lf 118209782145159) (lf 12953510057) (lf 990912328639266970) (lf 3277139)) (node (lf 6509830161) (lf 1745101) (lf 66527500755017) (lf 3473791))) (node (node (node (lf 11208351879) (lf 133055269191766) (lf 11208351879) (lf 11208351879)) (lf 1053937981860438154) (lf 62128917192781) (lf 13872528070710125199448)) (node (lf 7674638256168252850316) (lf 132504104607913) (lf 118211661586583) (lf 3408175)) (node (lf 3959660571) (lf 1116992775226982552) (lf 123709890928797) (lf 3342685)) (node (lf 123708011454621) (lf 126457260597382) (lf 1117024664621220008) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 63228026200147) (lf 3129472)) (node (lf 14161240211) (lf 11289920815357093109778) (lf 66526963769429) (lf 3522871)) (node (lf 837755303000948874) (lf 1548349) (lf 123709823844560) (lf 3211625)) (node (lf 56628003282983) (lf 15638143177) (lf 132507057873101) (lf 102265050841116))) (node (node (lf 112710479126669) (lf 96768768688270) (lf 1089990970819895442) (lf 3449251)) (node (lf 30238247673875) (lf 1482901) (lf 123709622493337) (lf 3195205)) (node (lf 2214780943) (lf 864795044787683500) (lf 1612345848116297798) (lf 3473779)) (node (lf 819750800968704134) (lf 1679437) (lf 132506990739632) (lf 105565330604086)))) (node (node (node (node (lf 1006706695) (lf 119859653066816) (lf 1006706695) (lf 1006706695)) (lf 10994520702001000833034) (lf 183623811153990) (lf 66528306159669)) (node (lf 79174434898054) (lf 97318524526737) (lf 16443416725) (lf 3178789)) (node (lf 48929945346069) (lf 16711606441) (lf 53332555816989) (lf 3473751)) (node (lf 35736342732817) (lf 6912811079) (lf 13282196222757367775272) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 123709085556881) (lf 1693423836756508760)) (node (lf 1812111379) (lf 8855301943827363070096) (lf 972895731106496662) (lf 3522863)) (node (lf 6107127827) (lf 33539064487979) (lf 1008927827197264028) (lf 3490145)) (node (lf 123708011454609) (lf 7047028807) (lf 1630362445917470762) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 131957099724906) (lf 11476770955) (lf 11476770955)) (lf 26941189349415) (lf 63227757748243) (lf 8657969249)) (node (lf 29139004497941) (lf 133602945163411) (lf 66526963769369) (lf 3506491)) (node (lf 981886983751221386) (lf 33539064504349) (lf 1013430876934635680) (lf 3457387)) (node (lf 56628003266567) (lf 1663051) (lf 130307833036972) (lf 123155772080156))) (node (node (lf 918828891648401546) (lf 35737416622125) (lf 6241820755) (lf 3383707)) (node (lf 30238247673863) (lf 170427993702438) (lf 136904298930329) (lf 3342661)) (node (lf 157232310468622) (lf 1441187618913386528) (lf 128108608643271) (lf 3252619)) (node (lf 7046766631) (lf 6241787981) (lf 1085497268139327664) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 1712209) (lf 136905641320629)) (node (lf 114908697059465) (lf 132503030849705) (lf 48934106488855) (lf 3326245)) (node (lf 10805780631) (lf 16711590041) (lf 53332555702301) (lf 3359067)) (node (lf 53328528744465) (lf 6912794631) (lf 132506789404841) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 1785946) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 132505178546321) (lf 136905574121688)) (node (lf 5570224147) (lf 63225878454323) (lf 53332287348821) (lf 3277107)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 53332287299617) (lf 3309923)) (node (lf 1008911880453030032) (lf 7047028745) (lf 15906726059) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 136355548954736) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 12470512453668838203410) (lf 3187075)) (node (lf 99516339626131) (lf 1089973376486105234) (lf 119311441764505) (lf 3350935)) (node (lf 6936696433977169445004) (lf 11658630518499183001628) (lf 194621209362531) (lf 3309933)) (node (lf 100617059377319) (lf 6107521035) (lf 62129454063665) (lf 133051376877596))) (node (node (lf 3154255887) (lf 26941189333009) (lf 7852499029) (lf 3375385)) (node (lf 3691175943) (lf 12282388647) (lf 1794139) (lf 3342667)) (node (lf 2214830105) (lf 1441222253865205792) (lf 127558852821190) (lf 3506553)) (node (lf 11342766217) (lf 14832738507) (lf 1666395641519816786) (lf 1490998))))) (node (node (node (node (node (lf 155655) (lf 126456320278586) (lf 155655) (lf 155655)) (lf 1908905) (lf 15906611405) (lf 134706483716307)) (node (lf 3154239499) (lf 62126769446957) (lf 16443416787) (lf 3522845)) (node (lf 118207768879239) (lf 12953510069) (lf 1558295504352788506) (lf 3490127)) (node (lf 4362346521) (lf 178126521466952) (lf 1908841) (lf 3383707))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 7584096337) (lf 2039929)) (node (lf 6493974569610265067656) (lf 132504104607917) (lf 1540278906820018198) (lf 3195179)) (node (lf 1269787) (lf 864791196094234776) (lf 123709890977949) (lf 3539291)) (node (lf 123705863938201) (lf 127008023044231) (lf 132506789159081) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 1728595) (lf 1925307)) (node (lf 12013723795) (lf 63225878437907) (lf 66526426882121) (lf 3424567)) (node (lf 120409073885339) (lf 12685107371) (lf 123709890961617) (lf 3506535)) (node (lf 12081004712) (lf 14564335817) (lf 62129722712109) (lf 136349643374616))) (node (node (lf 95118293049483) (lf 792729753094504590) (lf 120410953375891) (lf 3293443)) (node (lf 954862087519248530) (lf 1482931) (lf 119311441666201) (lf 3522881)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 16242262243) (lf 3482023)) (node (lf 127005875364007) (lf 119860459298954) (lf 132507057856689) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 5436432399) (lf 1099011914909499570)) (node (lf 385039) (lf 91882494582086001678942224) (lf 14564368533) (lf 3473695)) (node (lf 819738705199775878) (lf 12953510041) (lf 1810525) (lf 3342675)) (node (lf 6510092321) (lf 14228750536) (lf 66527500754985) (lf 3506559))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 1053944578930204810) (lf 62128917192777) (lf 1693423836756607080)) (node (lf 7674638256168252850312) (lf 132503030800529) (lf 118761685926086) (lf 3440943)) (node (lf 6107144219) (lf 1116998272919339160) (lf 123709890863261) (lf 3318163)) (node (lf 106113677861009) (lf 1646665) (lf 1925227) (lf 1179664))) (node (node (node (lf 5033385995) (lf 133056342933606) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 63227623530515) (lf 8658034801)) (node (lf 14161436819) (lf 102816619602099) (lf 53332287332377) (lf 3391803)) (node (lf 981870491076804746) (lf 35738222026805) (lf 123709823844512) (lf 3342697)) (node (lf 56628540153895) (lf 14564270217) (lf 132507057873069) (lf 105563585773596))) (node (node (lf 112711552868493) (lf 96768768655502) (lf 1089990970954113170) (lf 3482023)) (node (lf 1677910023) (lf 2007221) (lf 136903762026649) (lf 3227973)) (node (lf 1812127759) (lf 851282596235411612) (lf 1612345848116297766) (lf 3539315)) (node (lf 1035923583082487942) (lf 5436448843) (lf 1085497268139327664) (lf 117659958689846)))) (node (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (lf 10994736874783114616842) (lf 183623811153934) (lf 1675403390463148084)) (node (lf 1187857) (lf 132503030849709) (lf 9003002018649834406036) (lf 3195173)) (node (lf 48930482233367) (lf 16711606425) (lf 51133398294557) (lf 3490135)) (node (lf 53328528777233) (lf 56630687899719) (lf 13282196226605859799080) (lf 95667175669776))) (node (node (node (lf 13745036271623) (lf 128657491050586) (lf 13745036271623) (lf 13745036271623)) (lf 4094009387) (lf 132505178579089) (lf 16712114409)) (node (lf 3422724115) (lf 1466419) (lf 118761685827734) (lf 3178801)) (node (lf 3959644171) (lf 33539064487963) (lf 995415378645057692) (lf 3514795)) (node (lf 864779649611399312) (lf 5973352521) (lf 1630362445917274154) (lf 105563317338136))) (node (node (node (lf 10403045515) (lf 133056611369066) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 63228026183699) (lf 8657969217)) (node (lf 46731190542357) (lf 837769598330101906) (lf 103972048106303450790821912) (lf 3522875)) (node (lf 1286173) (lf 33539064438813) (lf 1859683) (lf 3539307)) (node (lf 56628540137479) (lf 6107537483) (lf 131957301805228) (lf 126454307012636))) (node (node (lf 1171471) (lf 26941189365777) (lf 7852433491) (lf 3178773)) (node (lf 47832447000599) (lf 170427993702422) (lf 136903761928345) (lf 3211591)) (node (lf 157232310435854) (lf 1441222253865304112) (lf 128108608643239) (lf 3375481)) (node (lf 7046832169) (lf 7315529805) (lf 1990771) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 133053792796736) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 6510223437) (lf 136905641074869)) (node (lf 97317584773263) (lf 106114751783057) (lf 47834326425623) (lf 3162407)) (node (lf 10805780629) (lf 12953395353) (lf 12839352759550854397980) (lf 3391835)) (node (lf 53330676293657) (lf 56630687883271) (lf 136904835915977) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 126458870415456) (lf 110511187370119) (lf 110511187370119)) (lf 11879686315) (lf 132506252353681) (lf 1990891)) (node (lf 3422773267) (lf 63225475784723) (lf 66526426882133) (lf 3309875)) (node (lf 102814874558611) (lf 1414163272303001626) (lf 12987084341976316444752) (lf 3342691)) (node (lf 160532187676712) (lf 14027399367) (lf 15772442795) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 1966192) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 120410953392339) (lf 3195139)) (node (lf 99516339658901) (lf 1482805) (lf 123709622509769) (lf 3375425)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 194621209395299) (lf 3342701)) (node (lf 96218610196615) (lf 7181262859) (lf 13577380161132188991568) (lf 136349911810076))) (node (node (lf 139279) (lf 62125695688745) (lf 6241820693) (lf 3424537)) (node (lf 5838659591) (lf 12282388631) (lf 50033349713947) (lf 3359055)) (node (lf 2214830097) (lf 12953559217) (lf 127558852821158) (lf 3187075)) (node (lf 15637749927) (lf 15906480331) (lf 1666395641519816754) (lf 105565599039546))))) (node (node (node (node (node (lf 141838208024582) (lf 128655343566906) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 14832738445) (lf 16309313747)) (node (lf 3154239495) (lf 35737416572945) (lf 14295916693) (lf 3359007)) (node (lf 118209782161559) (lf 12282405017) (lf 14832853203) (lf 3539279)) (node (lf 6509830169) (lf 1679561) (lf 66528037642343) (lf 3408255))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 6510223377) (lf 70926621122649)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 119311441748167) (lf 3309867)) (node (lf 1946378259) (lf 1116998272919437480) (lf 121510733455517) (lf 3178845)) (node (lf 106113677893777) (lf 126458200129735) (lf 1080992019110232232) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 1835104) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 50033618231379) (lf 1794235)) (node (lf 14161207443) (lf 11289668611578937106450) (lf 48934106505241) (lf 3473719)) (node (lf 120409073868947) (lf 12550758555) (lf 123709890896033) (lf 3539303)) (node (lf 1368103) (lf 15638077641) (lf 1639370194860736556) (lf 1245208))) (node (node (lf 112711552835723) (lf 96768768688294) (lf 133605092909203) (lf 3326211)) (node (lf 1237015) (lf 12685058227) (lf 136903762043033) (lf 3547567)) (node (lf 2214813719) (lf 106115557138589) (lf 1892455) (lf 3391859)) (node (lf 127005338427527) (lf 128656552321162) (lf 132506789224625) (lf 1425454)))) (node (node (node (node (lf 9799024774) (lf 1523770) (lf 9799024774) (lf 9799024774)) (lf 58827026554891) (lf 5436399631) (lf 2007157)) (node (lf 96216999387275) (lf 91882494649641645356941328) (lf 16443482325) (lf 3490079)) (node (lf 963853893275631750) (lf 16711688375) (lf 53332555817045) (lf 3408215)) (node (lf 18143888220177) (lf 1630279) (lf 66528037642281) (lf 3539327))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 1053944579064422538) (lf 62128917192721) (lf 1693423836756607064)) (node (lf 7674638256168252833928) (lf 132504104607889) (lf 972895731106496662) (lf 3457327)) (node (lf 50031738724379) (lf 1116998272785121432) (lf 1008927827197329612) (lf 3375457)) (node (lf 123705863905425) (lf 5436416071) (lf 59930564976683) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 63228026216531) (lf 8658034785)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 66526963769417) (lf 3440955)) (node (lf 981886983818403986) (lf 35738222026797) (lf 123709823778976) (lf 3391851)) (node (lf 30239724199943) (lf 15638012041) (lf 132507057627309) (lf 117658213859356))) (node (node (lf 112711552966797) (lf 96218677297294) (lf 1744981) (lf 3514795)) (node (lf 3691192343) (lf 1499191) (lf 136904298930377) (lf 3260741)) (node (lf 1288047087359016974) (lf 1581121) (lf 1612345848116068390) (lf 3277173)) (node (lf 1035927981128999046) (lf 6241755211) (lf 132506990543024) (lf 119858981978166)))) (node (node (node (node (lf 1543626759) (lf 126456722931776) (lf 1543626759) (lf 1543626759)) (lf 10994736881380184383498) (lf 183623811121166) (lf 1675405039931916340)) (node (lf 44533509398543) (lf 106114751783081) (lf 1761367) (lf 3260709)) (node (lf 10330573015638421454868) (lf 12953493657) (lf 51133398229021) (lf 3539287)) (node (lf 53330676293661) (lf 6912925767) (lf 136905372803303) (lf 100065222246416))) (node (node (node (lf 22541666230281) (lf 131956025983066) (lf 22541666230281) (lf 22541666230281)) (lf 7315234859) (lf 132506252353737) (lf 16712114393)) (node (lf 1812127763) (lf 32439284441139) (lf 118211594469526) (lf 3211569)) (node (lf 6107127819) (lf 33539064422427) (lf 1843297) (lf 3539297)) (node (lf 1008894837687255184) (lf 7047094345) (lf 1630361895557480490) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 136355146301546) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 12470404365078758055954) (lf 8657838145)) (node (lf 10182981059645553156114) (lf 1089973376620331187) (lf 123709622509781) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 35738221977629) (lf 63229100089443) (lf 3178861)) (node (lf 10847144907794660253702) (lf 7181279307) (lf 1974385) (lf 128653330300956))) (node (node (lf 1140973579) (lf 62125695688749) (lf 6241853525) (lf 3277077)) (node (lf 3691175955) (lf 170427993604118) (lf 9150562459341049888920) (lf 3244363)) (node (lf 157231907782670) (lf 1441222253865304096) (lf 128108608413863) (lf 3424633)) (node (lf 11879653543) (lf 7315628109) (lf 64329148555347) (lf 131953610063926)))) (node (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 7583965261) (lf 136355885498548)) (node (lf 114909770817679) (lf 132504104607919) (lf 1540279456911474758) (lf 3211559)) (node (lf 10268876937) (lf 16711688361) (lf 12839366271999003951132) (lf 3440987)) (node (lf 53330676293649) (lf 12027736550504451858438) (lf 136904835915945) (lf 119856431841296))) (node (node (node (lf 900812294115631238) (lf 128657893703776) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 1080987069898653896) (lf 1990875)) (node (lf 5570256915) (lf 32439284424723) (lf 53332287348809) (lf 3326259)) (node (lf 120407060603027) (lf 1414163272302936090) (lf 12987084341976316444704) (lf 3408231)) (node (lf 1417385) (lf 14564270279) (lf 1062978719843958954) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 1982578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 133605092925651) (lf 3227907)) (node (lf 117108525703317) (lf 4094074931) (lf 136904298930391) (lf 3440961)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 133606435250403) (lf 3285391)) (node (lf 127005338443943) (lf 58829979607051) (lf 13577380161132188794928) (lf 1277980))) (node (node (lf 3154255887) (lf 35737416622097) (lf 7852433429) (lf 3490073)) (node (lf 5838921751) (lf 12282290327) (lf 1558296054712647754) (lf 3408207)) (node (lf 4362346525) (lf 12953559201) (lf 1044962122311188646) (lf 3219847)) (node (lf 1450153) (lf 14832771277) (lf 1666395641519685682) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 15906480269) (lf 16309313715)) (node (lf 122887) (lf 62126769446953) (lf 14832836821) (lf 3408159)) (node (lf 118209782145171) (lf 16711606453) (lf 14698569883) (lf 3162451)) (node (lf 4362346513) (lf 1745097) (lf 62129454243881) (lf 3441023))) (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430763) (lf 7583965201) (lf 66528306077785)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 119311441649815) (lf 3359023)) (node (lf 1946378251) (lf 1116998272919437464) (lf 121510733389981) (lf 3244381)) (node (lf 123705863938193) (lf 117661167575174) (lf 1117020816129196200) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 128658296356966) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 63227757764691) (lf 133056612221114)) (node (lf 12013756563) (lf 11289920813158069854226) (lf 66526426882073) (lf 3506487)) (node (lf 120409073868939) (lf 846779546229620890) (lf 123709622460577) (lf 3178857)) (node (lf 30239724216359) (lf 14027399305) (lf 1639371844329504812) (lf 100066027552796))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 981902380739747986) (lf 3350935)) (node (lf 1677910035) (lf 1548469) (lf 136904298930389) (lf 3178821)) (node (lf 2214813711) (lf 106115557073053) (lf 57731273252903) (lf 3424627)) (node (lf 127005875298439) (lf 128657491845258) (lf 132506990739664) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 5033746447) (lf 66528306159701)) (node (lf 96216999387271) (lf 106114751783085) (lf 14832803989) (lf 3522847)) (node (lf 1253401) (lf 12282306713) (lf 53332555817037) (lf 3424599)) (node (lf 35736342732825) (lf 5839069255) (lf 13282160193960348811304) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 123159932829786) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 132506252353741) (lf 1693419988130267224)) (node (lf 1204243) (lf 8855234388183685070992) (lf 118761685926038) (lf 3506479)) (node (lf 3959644179) (lf 1531963) (lf 1008927827197329564) (lf 3440993)) (node (lf 123708011454617) (lf 5973286983) (lf 1630362445917470794) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 1884262) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 50033618214931) (lf 8658034753)) (node (lf 15944596496403) (lf 102816619585683) (lf 53332287234073) (lf 3473723)) (node (lf 981886983818403978) (lf 35738222026781) (lf 123709555343520) (lf 3441003)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 131957302050988) (lf 119857237147676))) (node (node (lf 918820095555379338) (lf 1450033) (lf 5973385299) (lf 3547567)) (node (lf 5838675991) (lf 30239992635415) (lf 123709622395033) (lf 3293509)) (node (lf 157232310468630) (lf 35738221944865) (lf 1612345298024710182) (lf 3342709)) (node (lf 3288670247) (lf 7315497035) (lf 132506722107568) (lf 123157516910646)))) (node (node (node (node (lf 2617368583) (lf 128655746220096) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 183623408467982) (lf 136905641320661)) (node (lf 44533509398537) (lf 97318524493969) (lf 48934106587159) (lf 3309861)) (node (lf 10330573015638421454856) (lf 16711688373) (lf 53332555767837) (lf 3211609)) (node (lf 35736342700049) (lf 5839052807) (lf 132506789404873) (lf 102264245534736))) (node (node (node (lf 40133852274697) (lf 136354072559706) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 123709085524113) (lf 16712016089)) (node (lf 3422740499) (lf 63225610018867) (lf 1777753) (lf 3162419)) (node (lf 6107389979) (lf 32439015923739) (lf 53332555800657) (lf 3162467)) (node (lf 1008911880453062808) (lf 5436416009) (lf 15906726115) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 1917034) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 12470512451469814947858) (lf 3162371)) (node (lf 86321931657363) (lf 1089971177462849682) (lf 136903762043093) (lf 3309885)) (node (lf 121506572181645) (lf 11658617006051033448476) (lf 194620672491619) (lf 3244397)) (node (lf 10847144912192706764806) (lf 7181393995) (lf 62129722695729) (lf 131951865233436))) (node (node (lf 1140973575) (lf 35737416622121) (lf 7852466261) (lf 3211543)) (node (lf 5838659603) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3293515)) (node (lf 1318945) (lf 11806492703664571285536) (lf 127008828350631) (lf 3449251)) (node (lf 1384615) (lf 14027432139) (lf 64329148424243) (lf 136351656640566)))) (node (node (node (node (lf 4765048839) (lf 1572928) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 6510223433) (lf 134706416484532)) (node (lf 97317584773261) (lf 132503030849681) (lf 1540279456911474710) (lf 3309863)) (node (lf 14563877013) (lf 16711688345) (lf 123709890978005) (lf 3473755)) (node (lf 88521223381137) (lf 127008023060679) (lf 136905372803273) (lf 123154966773776))) (node (node (node (lf 900812294652502150) (lf 131956428636256) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 1008921229187940496) (lf 1990843)) (node (lf 12013707411) (lf 63225878470707) (lf 66526963769431) (lf 3359031)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 12987084341976316379168) (lf 3424615)) (node (lf 1482921) (lf 15638012103) (lf 1941613) (lf 131951596797976))) (node (node (node (lf 86321394720907) (lf 2031736) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 118211795902611) (lf 3260675)) (node (lf 810733705035423890) (lf 7852171315) (lf 123709622509721) (lf 3473729)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 15705358563) (lf 3375473)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 13577380161131920359472) (lf 105564793733166))) (node (node (lf 3154239499) (lf 62126769446959) (lf 14564368595) (lf 3522841)) (node (lf 84023517546404981246148614) (lf 100617327796375) (lf 1558296054712647706) (lf 3440975)) (node (lf 6509830173) (lf 12953460897) (lf 127558852591782) (lf 3416479)) (node (lf 15637815465) (lf 15906513101) (lf 1666395090623021106) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a430c4610955 0x1e62431c2810512 0x1e4e431879304fe 0xe2a431c4230821) (w 0x1e0c34248658786 0x1aaa433c6db0d0b 0x13443dd48698eee 0x21b63c186da90d7)) (q (w 0x216441f84d10f7d 0x21c609b816e90df 0x1a22371c66f0dc5 0x20ea439c73f0eee) (w 0x1b82435c84d10d6 0x21d634683790cda 0x1b7443bc7770ee9 0x21e609b88008dbb))) (q (q (w 0xe2a43dc55d0af1 0x1e0c353487d89c6 0x1dd43bb872e8d4f 0x1502397c62d0a82) (w 0x4dc40147758316 0x1a14396487f9062 0x1922441c1731103 0x1e02338c6710f02)) (q (w 0x192439688858f06 0x1d02444c541110f 0x22362b7888b8cd6 0x1924442c8850ee5) (w 0x22460fd85a8911f 0x177c3c087830ebd 0x19bc34748938c92 0x1bac3b887568d1f)))) (q (q (q (w 0x95a2e2c3830b8a 0x1e2c3244895839e 0x2266346866d112f 0x226e324866f0f19) (w 0x227635687630d15 0x12ca44fc34f0fad 0x4dc0b848a18206 0x229610582589147)) (q (w 0x229e0c581870f3d 0x1ada454c6db06f1 0xb1c34886b78ef6 0x15d42d348ab8376) (w 0xbac31048ad877e 0x17bc1ff85e88c43 0x8e011803e915f 0x22c61dd83c30965))) (q (q (w 0x5c2459c3bb0751 0x3b40b948b5913a 0xb8c16948b7830a 0x22ee0f1857a9173) (w 0x22f640f835f1019 0x1b84398c7330e61 0x22fe3b187008dc3 0x230632484150f12)) (q (w 0x153a461c33705ed 0x1ccc38148c5886a 0x1b0a463c6af0e07 0x1e0c38c46698cd2) (w 0x1b42465c72d1193 0x1dfc36548cd8cda 0x1c82468c687119f 0x4fc00648cd919a))))) (q (q (q (q (w 0x199c37848d38276 0x192246ac6990706 0x226c36447878f0e 0x235e12283809137) (w 0x99243ec4d910f9 0x19ac35648d983c6 0x53c005814c91b7 0x53e3c186be829b)) (q (w 0xbd435fc66d0d8d 0x1ddc38748dd8d1a 0x128446fc6890e1f 0x238e334868891c3) (w 0x192435687630f11 0x1ac2473c25b11cb 0x23a612d86b18cde 0xe02475c70f0dfd))) (q (q (w 0x78c18048ed851e 0x1fac25f87f691df 0x19b434648f18fde 0x23ce14781c28cdb) (w 0x198435c48f58fca 0x1f92330c6950592 0x23d647a88f7852a 0x70a47cc6e70705)) (q (w 0x23f618a88fb8636 0x199e0dd86670d31 0x12ba34cc29511e5 0x233c36048f388c6) (w 0x1bee3c186fa91ff 0x1c6a3c1c4150e5a 0x1c3638689018efe 0x165442d490389fe)))) (q (q (q (w 0x1f9414e885a920b 0x192c329881c920f 0x242e45f868a9213 0x222c388490d882a) (w 0x1b0e43486c2921f 0x5ca434c2a30701 0x1ab6356866b0d16 0x172488c8e102e5)) (q (w 0x1761fc8521029a 0x15fa0a6c7770dfd 0x78c13643f983c6 0x24561a787dc9227) (w 0x19241bb886d0f01 0x2044226881a8f03 0x24662c2856c922f 0x20f243ac87502e5))) (q (q (w 0x149c0ad491b8aaa 0x1f44095882e923b 0x24861108268923f 0x17ba491c6ad04b5) (w 0x117c25749259166 0x169a494c4d9124f 0x24ae2f685e9078a 0x24b640181290fa5)) (q (w 0x1a343c5c7330f15 0x24be44c81728d1b 0x24c61e183c90bdd 0x174a499c66b0ec1) (w 0x6fc19345d387fe 0x70419443278656 0x9f41bc432b837a 0x1d9e3bb8766926b)))))) (q (q (q (q (q (w 0x174249bc5bf0bd1 0x17bc2f4893987fe 0x20c249ec2031277 0xf3a49fc7ed039e) (w 0xb9c1b543cf8406 0x1b0e361825c9283 0x1a444a1c77b0cad 0x8344a2c1bb000a)) (q (w 0x183c31649478412 0x252e268862c9293 0x9723b2c77f0ec9 0x195c002494d8416) (w 0x8ec11546578cb2 0x253e3bf86a88cb3 0x82c3f149518d96 0xe3425647e39016))) (q (q (w 0x19be33786d292a7 0x1b12369c1cf0add 0x19ac36f49558cd6 0x23fc178466b8ec2) (w 0x1d463b187508dbf 0x1d8611e824104d1 0xcea3a0c9550e81 0x82c2d948ff857e)) (q (w 0x255e3bf874c92ab 0x15542da49598d82 0x2576337833892b7 0x1d324afc5970bcd) (w 0x73c178474d929e 0x1b9c3bd8706929f 0x25861e580ac8e0f 0x258e3f0827d0f49)))) (q (q (q (w 0x258a4b2c24f04fe 0x1ddc39f49638f26 0x25a6290838a92cf 0x25ae01680310969) (w 0xac24b6c3bd095d 0x7fc2d3496f8382 0xe2a4b8c5e70bda 0xe2a4b9c4d509b6)) (q (w 0xacc180497589da 0x25e6240838a92ef 0x25ee31c82eb0c3d 0x205a4bec51f12d1) (w 0x1bf24bfc8150aaa 0xbd24c0c6cb0efe 0x16923a0c56d0e82 0x16ca4c1c6390406))) (q (q (w 0x236c12c49858ea2 0x174c12488d6930f 0x235e0fb81ea8ba7 0xb9c1c049898602) (w 0x144a186e69317 0xdc01986e78706 0x45408b80d3019e 0xaf44a24033831a)) (q (w 0x12042a540cf856a 0x10d41c540d3895e 0x153c1fe854a9287 0xe141c484f5131b) (w 0x235646a81ba931f 0x26462a683c30a95 0xe9a4c9c655103d 0xe242984995877a))))) (q (q (q (q (w 0x21f4450452f8a5e 0x228610186388a63 0x6ea4b6c96d0969 0xa6c13446618cc2) (w 0x2666077816e932f 0x15324cdc77f0d0d 0x18b24cec1b10862 0x14f2316c649110a)) (q (w 0x24043c24885910e 0x268632484fd133f 0x268e1e983d90dcd 0x26961e283bb0afd) (w 0x26644d3c8d10679 0x137425749a98252 0x26b647181729357 0x69c22049af85e6))) (q (q (w 0xe241c385490a96 0x26ce20185d09363 0x26d62da83370bfd 0xfa4dbc2a90bd1) (w 0x8041e0c0250782 0x26ee2ca85ee9373 0x21c438dc99b0e35 0x1b9a4cdc1370a02)) (q (w 0x19224dec44f088a 0x26fe3b187898f12 0x270627784e90715 0x18c413785830bdd) (w 0x139c4ba49c386f2 0x250e217894292eb 0x27161eb812b0a01 0x17bc2f382451365)))) (q (q (q (w 0x17a42e6838a938f 0x22042a049c99262 0x220603d842502e2 0x1eb24e5c12902dd) (w 0xfa4e6c78f02f6 0x273e05680a90042 0x274627f88cb0a79 0x1a36324868d02e1)) (q (w 0x80401e49d38116 0x275e211853e93ab 0x1c4a44dc89b05e5 0x276617986bf8d7e) (w 0x105c4dfc9bf0e01 0x277644c816e93b7 0x5bc471c8e305e5 0x278603d892e93bf))) (q (q (w 0x278e24f88df02e5 0x5ba4f2c4230bb5 0x16642bd48e191c2 0x107c2a049e783be) (w 0x27ae268853c93d3 0x1dfc3c2c7850c91 0x19243c587128eff 0xe0a4f6c4a10f17)) (q (w 0x3f44f646f18de2 0x27c62f0863893df 0x153a389c7330e25 0x19bc3c649f3835a) (w 0x12aa4fac649067e 0x1b9436449f78752 0x12ac01784ae8d93 0x27ee0bb854c93f3))))))) (q (q (q (q (q (q (w 0x260a4fbc9f913ed 0x13742a449fd89ba 0x2806465853e93ff 0x5ba501c3950939) (w 0xffc2a44a0581fa 0x223c3184a078806 0x28262c28568911f 0x282e2ce81f70af5)) (q (w 0x16740efc1df0af5 0x1bae3758382941b 0x283e2bd8031074d 0x22442c04a118af2) (w 0x1dfc36548918af2 0x18e23bfc33d0d97 0x13744fb4a138b2a 0x285e09b833e942b))) (q (q (w 0x140250cc0390149 0x1bbc1c14a1b826e 0x171611c85c48ddf 0x15a42b781f10b25) (w 0x2876443853e83e3 0x1c043b1868b02e1 0x1d8e03d84150e03 0x1c82383c7070705)) (q (w 0x21b438c47218e66 0x21b607e82f28e33 0xcea50fc4d513ed 0x53439f46cb8d96) (w 0x1cfe4df8410829b 0x288613784190bbd 0x267e324899f09fd 0x288e2a684870a9d)))) (q (q (q (w 0x218a512c3950821 0x16542f34863872a 0x28a603d8170944f 0x258a011c1f90045) (w 0x19543ba41f986da 0x24a608089288eeb 0x26c24a5c64d1295 0x14ac02e49638a52)) (q (w 0x22a632788a880bb 0x124d8c18110e1 0x199400246638cc6 0x196e32d80048ccb) (w 0x1232ec65d0009 0x1a440dd40058cbe 0x1a4634981ba8cbf 0x6ea349c6950375))) (q (q (w 0x1ba41c141bb8d2e 0xe0e37683828d2b 0x19ea324c78d0c91 0x1ccc33e467b8eee) (w 0x19fe372867e8cfb 0x1cda341c6e50d05 0x1dec34d46978ef6 0x1a863bd86a08d37)) (q (w 0x196a351c77d0d45 0x1df4348465b8efa 0x1a563be86948d23 0x1baa32ec7710cb9) (w 0x1d7400246e58ee2 0x1a4e3ae8692800b 0x1bda1c1c75d0705 0x1cac33146e98e56))))) (q (q (q (q (w 0x1bae39586ee8cc7 0x199235ec6d90d79 0x7ec45646658db2 0x176202805c8db3) (w 0x2202376c1791351 0x243c2b446ef8312 0x128c0b584168def 0x240438788bf0a06)) (q (w 0x1cae3c287870f12 0x1e2445f83d71449 0x1cde48086fc8e67 0x9140de85a70bdd) (w 0x140a3aec9710ba2 0x1dde09b877187ae 0x1e123bdc34f06e9 0xf5c4d0477d9202))) (q (q (w 0x220620185ec8f1b 0x2352456c3d71335 0x2622487c5890b16 0x1b6a4d0c009018a) (w 0x198c35d49a98ce2 0x28ae0958a04944b 0x1742516c70d0a05 0x28be2f385ef048a)) (q (w 0x5cc07d80f70cc9 0x28ce30b8a129463 0x28d61cb838f0dcd 0x104a51bc3670701) (w 0x69c2a64a39937e 0x28f629584311477 0x1c2a51fc9a906f1 0x7142bf4a418cca)))) (q (q (q (w 0x1c0638084129487 0x109c3804a4580f6 0x4ac4cc4a4780f6 0x292e2ca89c69493) (w 0x28ca526c3a30969 0xd241c04a4f89ce 0x17e43b386fe94a3 0x13f4390874294a7)) (q (w 0x15541eb83950ad2 0x295e4d4837494ab 0x5b252cc5bf0bd9 0x39425948df91be) (w 0x2976014800c94b7 0x268a52fc713093d 0x298e1cb8a61871e 0x154c532c60d0bf1))) (q (q (w 0x3bc0c089e294cf 0x4ac3464a69898e 0x1a443a4858e8d1b 0x16bc3a887108e93) (w 0xf5c1ca8555093a 0x11042a44a6b889a 0x29be22d89f694db 0x2772538c8991451)) (q (w 0x2662539c0ef02f2 0xf5c39f4a758302 0x29de0948a288e7f 0xe02539c12914e5) (w 0x230253cc2a306ba 0x3bc49748c1872a 0x29f62ca8a1094f7 0x17a253fc443095d)))))) (q (q (q (q (q (w 0x19ac2ef4a818b96 0x32c4d0466b86f2 0x2a0e01584b49343 0x115a542c6f30739) (w 0x199c3ad47078e0e 0x24041eb8a1a950f 0x4dc2814a898f0a 0x66c1ba4a8b889a)) (q (w 0x12ac0628468951b 0x165c2bc4a8f8966 0x21c3324a91873e 0x2a5615683809527) (w 0x17a254bc39f0af1 0x17ba54cc5ed078a 0x5420b4a9b855a 0x12ca54ec3970942))) (q (q (w 0xfb42084a9f820a 0x543324aa187e2 0x2a8e20a8411008e 0x146a552c1a50701) (w 0x70a393c6e50e4e 0x11c1ef4aa786ca 0x2932554c4150822 0xfd42e24a4d8212)) (q (w 0x17162c285db0bbe 0x16ba555c38d0965 0x1d2a556c3f507da 0xefc2bd4aaf8cce) (w 0x1a3c0b74ab18b02 0x2ad61d184b29567 0x156255bc9430a99 0x13542a546978d2e)))) (q (q (q (w 0xeec5474ab9956e 0xe7c5474abb870e 0x165c5174abd870e 0x242c2094abf870a) (w 0x149c292838a9583 0x15e401881e88a4b 0xb8c16c4ac38af6 0x3dc25142d98602)) (q (w 0x167c1c54ac588a2 0x138426b838a958f 0x2a5e2cd8a969593 0x2842565c1091569) (w 0xe2a566c579077a 0x25ea279c4f309d6 0x16545098acf891a 0x121c1fe886495a3))) (q (q (w 0xe1c2cf897a90cb 0x2b562e485e695a7 0xb40fb82fd03d1 0x25ea2bec4b30afa) (w 0x1be21e2c387078a 0x2aa404080870cca 0x2aa61ca8ac5082a 0x1a8632f86a10421)) (q (w 0x2b5e3c387670bf1 0x15e256cc07b10e9 0xb3c1804adb8b06 0x12c622184b095bb) (w 0x2b7e2d281bf0c3d 0x280a465c8cb0a01 0x250c56a4ae1889a 0x1e2e3c58ae095ab))))) (q (q (q (q (w 0x2afa571c4190bd9 0x3b40b74ae58786 0x2a5e2ae8a9695cf 0xa2e14586910d69) (w 0x1ad614182870ccd 0x2ba62c581cb0ad5 0x12ba575c0fd02e5 0x179a576c465020e)) (q (w 0xbec3054aef87f6 0x2bce0fe85ee95e3 0xb4a57ac0fd10e1 0x9241c042d385ca) (w 0x2bbe5778a2e95ef 0x11a24dbc599136d 0x17641bc4af988fe 0x21dc36d85410c62))) (q (q (w 0x225c3c386710e62 0x2bee226849e8bb3 0x278a57ec44d0939 0xcf24f1c0ef089a) (w 0x1af437848cd919a 0x2bfe16f86bd858a 0xbd2580c0ed135d 0x100c2f34b038d92)) (q (w 0x16542bc4b058716 0x2c2621185de960f 0x32585c12d09fd 0x12ca062c02d018a) (w 0xf5c2804b0d89be 0x4bc0998664961f 0x9c413b865e9623 0x14ac294838a9627)))) (q (q (q (w 0xfce1f985c6962b 0x6ea58bc34b06e9 0x9aa58cc27104ee 0xa7c1344b1b811e) (w 0x4dc465853a963b 0x2c7e14982689197 0x240a590c47f08cd 0x25a2481cafd089a)) (q (w 0x19641364969890e 0x3bc488465984d6 0x139c56a89749223 0x2c9614f826a9647) (w 0x16d2593c1dd0af5 0x28b45704b2987ae 0x1c3424e4a2d889a 0xa8451b470d8a06))) (q (q (w 0x2cae09d815c946f 0x2caa596c367154d 0xf344e74b2b81b2 0x7b2102c0ad040a) (w 0x77413243cd83f6 0x2cc60958170965f 0x18e2599c1c504d9 0x2b7c4c14acf959e)) (q (w 0x3142594adf92f6 0xa4c49540c58956 0x2be42594b35837a 0x2ce6061800c966f) (w 0x12bc59dc3bd0751 0x2cfe2318b3d896a 0x17a25a0c3e50a11 0x7ec0f44b43847e)))))))) (q (q (q (q (q (q (q (w 0xcea5a2c5790b02 0xe8c2c046df8dbe 0x25464a88338968f 0xb623a6c74d0b65) (w 0x2cdc25a48d791ae 0x7440e489449693 0x95e35882568393 0x12ca5a5c2bf05e1)) (q (w 0xce25a6c3c9077e 0xac59d4b4f84a2 0x97259dc4b5095e 0x12dc555495192a2) (w 0xa401585809557 0x2d4e0e7883a96a3 0x25da5aac5950af5 0x1a740eb4977838a))) (q (q (w 0x167c2f34b578cb6 0x2d6e1ca841496b3 0x9725aec4270bbd 0x22c49748e591ca) (w 0x239e0e788e696bf 0x1e7a5a9cb530fdd 0x6243cc4b61884e 0x4a43eb4b639026)) (q (w 0x229c5b14b65900e 0x2d8e07e89ae914f 0x104a5b3c65310b5 0x19444f24b698846) (w 0x25764ae864893cb 0x8445b5c6630d49 0x99411e822a8423 0x2dbe39b841296db)))) (q (q (q (w 0x29725b8c0530121 0x2976134826500a6 0x2dce1a3863f05ad 0x12b25bac29314b9) (w 0xbe4192446388c6 0xe9a5bbc1f705c6 0x15742c04b799562 0x7f40fb826496f7)) (q (w 0x2dfe240846696fb 0x196201dc03b0241 0x1f725c0c26d0436 0x172c4954b838a22) (w 0xc040f183a8970b 0x2e262118540970f 0x1eda5c5c389087d 0x169a5c6c83709a2))) (q (q (w 0x250c2f74b8f969a 0xf9428486469723 0x2e560fb81ec9727 0x1042078c0f10065) (w 0xf5c2094b9787ae 0x153420081629733 0x7841804b9b8a56 0xc5c18e81c2973b)) (q (w 0x2e0e5c18838973f 0x2e86308890f109d 0x14ca5a4c63f1691 0x2dca5d1c54b131a) (w 0x1fc25d2c3470186 0xf4c4de4ba78aaa 0xd141364ba987b2 0xd6c16683469757))))) (q (q (q (q (w 0x98414782950386 0x2eb61a18b7c84c3 0x14ca202c40500e1 0x21125d7c385070e) (w 0x2ebc4c84bb19706 0x12bc4fc810a9767 0x2d440f2826a976b 0x76e0ed8b1a976f)) (q (w 0x190c31f85630af5 0x10c421b838a9773 0x9c016826a9777 0x16f431d8560977b) (w 0x2e2e1c38b8a977f 0x2df413580550455 0x2f060fe81f7037a 0x2f0e1c38943157d))) (q (q (w 0x28e25e2c5950bd1 0x1cc1344a3987ae 0x2f264a18548978f 0x2c3a5e5c4191111) (w 0xe2a5e6c7851202 0x12345d14bcf8872 0x5342b44bd18a96 0x2a3c00483a8829b)) (q (w 0xf242d44bd388d2 0x16c25eac6370406 0x16742bd4bd78416 0xe9c00484668b3b) (w 0x231e463825a88cf 0xd601b803511a9 0xde422864d10bd 0x1e2246ac9931089)))) (q (q (q (w 0x1ec2446c555111a 0x1eba5ecc80b098e 0x3125edc7f7098e 0x9244954bdd8062) (w 0x12fc26387b897bf 0x1f0c260884297c3 0x13443da4be197c2 0xe542b64be39046)) (q (w 0xe1c1c4844097cb 0x11a41c383a897cf 0x2f845f1882a97d3 0x2f8e1eb885697c3) (w 0x2fae25583bf13ed 0x12ca5f6c05504c9 0xf1c01e4bef8752 0x2fb65f6826a97e3))) (q (q (w 0x2fce1c289c11189 0x2fd60ff81fb04d5 0x2b9a5fbc5a11275 0xa8c0e14ae782f2) (w 0x1f1a5fdc2a917f3 0x22c0ba4bfd8252 0x30064b9854e97ff 0x5c2601c08b02e5)) (q (w 0x1fc3324c058116 0x136c4b44c078de2 0x2cae1b08b2a9813 0x2e72605c21b163d) (w 0xf0c55d4b9d8212 0x30362708abc9577 0x275a524c1791491 0x195454649d78ca2)))))) (q (q (q (q (q (w 0x2e160de8b84951b 0x2e825fbc1bd17ed 0x193c4e14ba18c1e 0x2d263228b489387) (w 0x1f722e2c64b0b89 0x2a0a607c84502fe 0x78416c4a83804e 0x1c00481489823)) (q (w 0x304e31b85e88293 0x21ee43d855d141d 0xf32507c5550ad5 0x1eaa60ac0310aea) (w 0x10943c84c17884a 0x2fb411f822a9833 0x9c0484c1b84ca 0x307e1c285d0983b))) (q (q (w 0x308603981c504d5 0x213a1fbc3f707c5 0x236459a4c23872a 0x24aa612c249047a) (w 0x9aa613c1e303b2 0x169a614cbed0122 0x16ec2b14c1f983e 0x15ec55885a89857)) (q (w 0x30be0968500985b 0x30c6427858510bd 0x29b2619c5110f39 0x29b61c383890902) (w 0x16c22c8caaf0b21 0x26f234bc65f0d2e 0xc0c0e14aaf8726 0x30de0fe828f186b)))) (q (q (q (w 0x208a5bccb790b01 0x30e6420882f15f6 0x28ba1fcc3a707f1 0x1d72203c5e7080e) (w 0x2fb460e4c3b8832 0x86c1324c1d84d6 0x5b41eb8ac0987b 0x30fe1ad81c282db)) (q (w 0x1bc1264c4186ba 0x311616581c29887 0x1a8230fc4830c3d 0x1a4c36a4c478466) (w 0x1b565ed87ea8d27 0x18aa56fc48d15bd 0x4943324bdb8b0a 0x3ac3324125824e))) (q (q (w 0xd8416583469893 0xd7c09d83469897 0x313e35a86f0989b 0x17b2628c4c715f5) (w 0x4fc6254c538b9a 0x307e60f893a9897 0x297262ac295165d 0xafc1794c57828a)) (q (w 0x316e44c88a298b3 0x4a43e74c5d80f6 0x31860b888a318bf 0x1d36105874d1149) (w 0x2292631c5951585 0x15544184c658d62 0x31a61eb882e98cf 0x27e262fc13718bd))))) (q (q (q (q (w 0x8b4621497992f2 0x3f407687b4845b 0x1d060e7874093f3 0x1c2621c3fd087d) (w 0x1c60b1815d009e 0x2f72635c64d1111 0x8ac1344bdd800e 0x1052636c0070052)) (q (w 0x4ac3e44c6f80f6 0x1ec407787fc98e3 0x1ebc07787ea98e7 0x6143cf47eb93f2) (w 0x73c49149f98302 0x1e5c40180ed00f2 0x131c4f14c758f62 0x95e12b864898ef))) (q (q (w 0x2182632cc650c91 0x105a430c3bb0786 0x3f417a4c798116 0x31f60948ae698f7) (w 0xdd263fc4890c41 0x40c0064c818306 0x30e63898c389907 0xf61e380990079)) (q (w 0x104c1ca83d7108d 0x1e4c40c4099882a 0x73c423496592ca 0x321612d88a50fe6) (w 0x12ba643c29b0701 0xa841c04c898186 0x233646685009917 0x323609b807902e1)))) (q (q (q (w 0x27a2647c6c905e1 0xeec50849e9899a 0x6c0ea4c918af2 0x15ec5fa8c2c83ab) (w 0x89611282689927 0x2ac42c08b51074d 0x24860468920992b 0x195a64bc7510b61)) (q (w 0x108c4444c998266 0x16760ee859c9937 0x15ea64ec0e5125d 0x8fc49d4c9f8b06) (w 0x10ec2f64ca1978a 0x32960c58a569947 0x286a49bc583126d 0x2eea38cc3750e32))) (q (q (w 0x329e2a7854b0a52 0x28ca654ca3d1382 0x293c4a14cab896e 0xe041b388fa995b) (w 0x9aa657c1a1062a 0xc5434c4cb180e6 0x98a657ccaf1967 0x23440ba4cb5838a)) (q (w 0x2eec2a74cb7867a 0x32ee07c86569973 0x56265ec20704cd 0x10a46274cbf8486) (w 0x313e38d89c48853 0x226a660c0290799 0x11cc30a4cc38666 0x331634d865e8c2b))))))) (q (q (q (q (q (q (w 0x2e42663c73b0aad 0x139c2a54cc98b3e 0x122c0b14ccb956e 0x15342748bba999b) (w 0xafc3654ccf8a96 0x2f6e3258bda99a3 0x5ca669c68f1451 0xec42c94cd581f2)) (q (w 0xe2a66bc56b0ade 0x17b44988cd98806 0x81610285f09263 0x336e12e816b05ed) (w 0x197c64cc12f1931 0x32ee07a8cba99bb 0x23124aec20b12b9 0x14ac4ba4cdf92ea))) (q (q (w 0x3292670c54d0a9e 0x18542ff4ca58caa 0x11e430946158bf6 0x257e4d2895e99c7) (w 0x6ec2ab86110bf5 0x1fc3314ce58e72 0x19445844ce7810a 0x33a621d8a3a9613)) (q (w 0x5d2498c4871261 0x227412c4ceb9132 0x1a5438b84d299db 0x17bc2e68ac689a7) (w 0x10cc5e746958bda 0x2a2563c6950e2f 0x309c1324bcf80ce 0x2fb4115826499df)))) (q (q (q (w 0x77e10181de99e3 0x184a679c1c50ad9 0x11de315863108ee 0x171a309ca870b8d) (w 0x10e42f74a8787de 0x255c2da4cf58b2e 0x1d2c66b4cf78f0a 0x33ee09b89d299f3)) (q (w 0x228a51dc5231475 0x33fe3478cfd8116 0x25522d1c5a30715 0x25d42a5495587ae) (w 0x333e0d68cce9a03 0x340e294894319c1 0x2162512ca250591 0x1a0409c4a5994b2))) (q (q (w 0x227412e41398cba 0x9ac3f2468182e6 0x1cc0e28255113b 0x2ec5124d0584de) (w 0xde2683c087144b 0x238c5024d09850a 0x1a4c1ab4d0b81fa 0x1a4e1ca86d286af)) (q (w 0x4e604080870271 0x1b4e12482411789 0x1e92686cb5f0fc9 0x1052687c4250846) (w 0x1b6c49a4d118932 0xa441344d138ce2 0x12543f54d15842e 0x346660b88889a2f))))) (q (q (q (q (w 0x9aa68dc0ef1805 0x13fa68ec29703b2 0x301a24bc721092e 0x114c23783eb010a) (w 0x1a3c27f85011662 0x192444289010766 0x4ac2888785143a 0x347e15581c2980f)) (q (w 0x301c3ea4d21854a 0x125c4ee485390a6 0x96224bc885112e 0x3945af46a78d4e) (w 0x1f5c09588349a47 0x349e32b87549a4b 0x145e28c85170de1 0x277224bc137092d))) (q (q (w 0x231c5ad4519826e 0x82c4fa48c7839e 0x34ae105877e9a53 0x1fb2696c33504b1) (w 0x2f3a697c82101fa 0xfac2804bcf854a 0x1e1450e89011a63 0x240a54d338a1e)) (q (w 0x301c414414b800e 0x5423e6c8210f9a 0x1f9a0a8c0070012 0x1f8c42a4829826e) (w 0x3fe33b80fe8fc7 0x193c33bc27f147d 0x1b0e36182f69a6b 0x6560ca819d0f21)))) (q (q (q (w 0x2f9269bc3951411 0x123c0904be5839e 0xc640e14d39890e 0xc6419081c29a77) (w 0x34f63ab85c68643 0x34fe25e841f1111 0x350615f844d0bfd 0x350e2f482491275)) (q (w 0x56e1b4824702b5 0x2d3e15f8b4f1695 0x27961c68adb13c9 0x1b9a56dc7371435) (w 0x34cc3784d45888e 0x2140b4816b0cca 0x2abc2504d4780fe 0x16243184aaf893e))) (q (q (w 0x2214332850d0de2 0x1fc557816901ee 0x19c43b984bf010a 0x34c20b4c7870e1e) (w 0x143c442853b02ce 0x1e14396890102d2 0x1f2a0b4c4bf0ce2 0x82c50b453b82fe)) (q (w 0x12c625b84b08b13 0x13fa50bc2490bd1 0x2abe2268afb02ca 0x34c609a83dd0a05) (w 0x283a6a4c23b0385 0x4a40b84d4b839e 0xf5c0958a469a9b 0x22c0bf8c609a9f)))))) (q (q (q (q (q (w 0x1e426a8c7ff0f9e 0xe026a9c17f0312 0x2cc46a84d558356 0x3566328885a9aaf) (w 0x356e403820b10a1 0x25426aec8a31019 0x226463049518416 0x355e6ab87c89133)) (q (w 0x2ff43f34d5f98c2 0x35860bd87d097fb 0x358e3cb81290f21 0x1eca645c35d1915) (w 0x1ec26b2c18b030a 0x70a6b3c7b719fa 0x5fc3d64d698542 0x16345ab4d6b830a))) (q (q (w 0x35b614085df04b6 0x35be41b81371015 0x33f46b8c4d11015 0x30626b3cb8d1ace) (w 0x217a60cc4251866 0x35ce3e28c3389a2 0x22126abc08b1aad 0x35c43d84d759762)) (q (w 0x35de68d87c49ae3 0x1cd26bccc170a81 0x35cc6bc4cff99fe 0x35de6bb882c9af3) (w 0x35ee3ee808b1661 0x1f144168a490fb9 0x14fc211886e9493 0x1e3a437c5350a7a)))) (q (q (q (w 0x1e726bec189030a 0x35fe280841300fa 0x36060b8871b161d 0x5640af848f01c1) (w 0x2a961b38aa49b07 0x3bc6c2c18516bd 0x36260d28a949b0f 0x12ba4f1c07913c5)) (q (w 0x1cb46bc4d8b8912 0x22c0b88d8d8d0a 0x58c6c7c123034a 0x33fc6a84d9182c2) (w 0x364e3478cff9aae 0x1a1439689eb10bd 0x27424f5c5351762 0x359c6ab8d51026e))) (q (q (w 0x43c29a8bb113d6 0x357441c4d51830a 0xd9c1bf8cbe9acf 0x22c4418d78997f) (w 0x22c68784149107 0x1cd43478d669b2b 0x614087808b1af2 0xd9c0318d909b2f)) (q (w 0x27ac67f886e9b23 0x12a42c04d999762 0x15d44574d9b85fa 0xa8c27b838b0966) (w 0x6940564d9d9522 0x1bec1c68d950542 0xe1439688910046 0x142c29683fd10de))))) (q (q (q (q (w 0x340318d9d1b22 0x3846cd830103ce 0x11743028d510386 0x43c29a844308ca) (w 0x6146c3863d105a 0x27aa011c30d0606 0xa840458173154a 0x61408788830386)) (q (w 0x13dc244860a9107 0x12d4257839f0aee 0x43c29a80230602 0x220c0728d87105a) (w 0x8e31e8303061a 0x18c1c08d8f02c1 0x33fc29e406386ce 0xa8c0318bb113d6))) (q (q (w 0x12dc24584870386 0x293425784f7001a 0x182417c8c2d1562 0x39401182d10c0e) (w 0x14d4181830d1106 0x361c31e882d021e 0x6946cb4023830a 0x3841b38cbf0702)) (q (w 0x110c22e8d510386 0x2624004815112d6 0x20b4087824f0602 0x220c07280231b0e) (w 0x18e31e830d0606 0x92439a81611b25 0x106449585410496 0x92e0c2875d0546)))) (q (q (q (w 0xa8405581a51b31 0x70c1258d97087a 0x13dc1c4848b090e 0xf041d084b702a2) (w 0x12d42578b3d1676 0x220c07280630c12 0x18ec011830d0606 0x18f4416810f0a6a)) (q (w 0x8e18481851b0e 0x18e40681371071 0x12ca0a8c1a5146d 0x92e01f89b90796) (w 0x41c244c1090019 0x8e31f80228917 0x70a2bbc0e51b09 0x108c42d475d82a2))) (q (q (w 0xcfa4f5c5411373 0x19bc6af8d5702d6 0x16f439a82070d1e 0x220c1f1854102a2) (w 0x17a420c843f0ae2 0xa8c2e5892b0bda 0x12dc27b83890386 0xacc25a84af077a)) (q (w 0xb64180800b0196 0xc0c320882d0a6a 0x6140118577061a 0x10fa441cd87021e) (w 0x2a642f6824d0802 0xa8c2e58367040e 0x1a3c6af81c304ba 0x35e404587350d62))))))))) (q (q (q (q (q (q (q (q (w 0x16f251bc1c50a6a 0xdf42b980a300ae 0x87c2e5824d0bd2 0x18615681c300c2) (w 0x1b641c5845f0969 0x172c2f685e90866 0x92c030800d0386 0xab418181e719ea)) (q (w 0x24ac2e581c280c3 0x220c51b82ad00c2 0x15dc1868641105a 0xc0c08781851b0e) (w 0x121c1c48b9280c3 0x12d425783bd09ee 0xc0400580c70196 0x15d42f7424b85b2))) (q (q (w 0xe2422d843f096a 0x14d40e182a31b3a 0x220e2b18a91021e 0x15d425b8bcb1535) (w 0x367422d84b5095e 0x158c08785350386 0xc0c12586471106 0x2722441c535021e)) (q (w 0x25ac15184b308fe 0x7ac5c781c30062 0x184416824b1106 0xc3429a824f0606) (w 0x6146c380230aee 0x30cc4f54023821e 0x8c0c2830d110e 0x21dc61886308047)))) (q (q (q (w 0x82c42b40618f0e 0x18442d41eb901a 0x22222bbc85f0497 0xc446b48839372) (w 0x8a4dcc9a105b2 0x221c6bc40238612 0x221c0a88d74910f 0x19140c283030386)) (q (w 0x14d40878023061a 0x12c37340238612 0xe3420b841507d6 0x39c07581710966) (w 0x6145af808b01ca 0x2f8426784cb096e 0x19b4381810f0a6a 0x8e011830d112e))) (q (q (w 0x12bc25a83bd09ed 0xef62c2888e821f 0xaa425ac5991275 0x129c4ca4887837a) (w 0xc540e144a7805e 0x1f2409587fe9393 0x20b24f5c17118c2 0x12fc42f4a37897e)) (q (w 0x2a6e03c8d4c949b 0x562153c2a71ad1 0x1eaa552c05100b2 0xc2c3e24b9380f2) (w 0x21c43e740238046 0x22d412c4bcb9396 0x28dc68788889867 0x33fe3038b50997f))))) (q (q (q (q (w 0x285e1518a170701 0x28c05483c7007d 0x21a61b388689aa3 0x259201ec0210079) (w 0xbb468b4965849e 0x29b623f8a6c9aaf 0x32a2664c3871991 0x5ec6a74ca9833e)) (q (w 0x1cbe326872e9a9f 0xf124f4c64d13d1 0x193c51f43c38786 0x2b1e1528ac6878b) (w 0x104a603c17f180d 0x10b43d54d5f884a 0x2a0c0158b36885b 0x35d611f81c2966f))) (q (q (w 0x2e3a114c23b0451 0x8c4224d858612 0x1e453d87c49b0f 0x1e453d4d8f8f56) (w 0x19243478d769b23 0x1f0c6c8882a9aef 0x131c3e24d918f52 0x361c0d78d769b27)) (q (w 0x3bc4e54d9582ee 0xc2453c8c349b2f 0x153c51184f49b33 0x36764c784411b37) (w 0x366a6cfcbd90ff9 0x366e2a785f10792 0x1ee40778c39112d 0x313261cc82317c2)))) (q (q (q (w 0x6046c84c4d859e 0x1f126c8c7a90f86 0x48c41687ab14ea 0x288c2998c4d1b06) (w 0x19b4181898f0a9a 0x292441c4a23912e 0x263c5d984409493 0x14a4666854a94eb)) (q (w 0x1a743518214999b 0x35fc0eb804d0b5a 0x22c285825904b6 0x3c666838b1322) (w 0x31346c1812311a6 0x17742c6858514ea 0x364451184190bbe 0xabc11782430476))) (q (q (w 0x263c19782ed049e 0xe0413783030612 0x236c3c289010ebe 0x19c442d8789117e) (w 0x35a46ca80231872 0x365418183090702 0x1e740c087b6809b 0x16b60c087908b1b)) (q (w 0x177644b866d1491 0x2cc2026c04d06be 0x20e43ee807902f6 0xc2c02646a38f56) (w 0x288e18481c2809b 0x203441c80ef1361 0x32324d8c7ab0f8a 0x1e6c3fe88210302)))))) (q (q (q (q (q (w 0x70c15089b10f6a 0x36541c083090606 0x13644b866d009a 0xd943cdc3671445) (w 0x136185804d0bba 0x35a23dac1790fb9 0x26c618483810606 0x363a026c6450099)) (q (w 0x20b43d587c50302 0x1f743da89ca9493 0x20340e180ef06ca 0x19b4120882d0f8a) (w 0x1ed46cb4365912e 0x20b43e2880d0fba 0xd944c58a2302a2 0x13444b866d1362))) (q (q (w 0x1366ca8a490612 0x153a1b2c1791395 0x14845dd89b19382 0x132524cccf0a3e) (w 0xa8c61a404d8616 0x30e61848a758702 0x16b64e681790b59 0xc2459689cd9aee)) (q (w 0x13461c804d055a 0x10ec4e64c8d9b2a 0x288c43482491b36 0x211461c8c8d1316) (w 0x1360268d950046 0x27362a584e9156d 0x136186830b0099 0x128457d83951061)))) (q (q (q (w 0x236c5c988a49873 0x323640688570f12 0x3232666c42716b5 0x9bc61a82a10c76) (w 0xc246ca83810c7e 0x18fc4064c8d809a 0x1f726bfc04d1aef 0x20b40f587c50dda)) (q (w 0x35fc1848c3506ce 0xd24185804d0c7e 0x25844e74c8d991a 0x18ec64649618a9e) (w 0x4ac46f404d809a 0x273e167800c91bf 0x32360bb8cbf1089 0xc2c2bbcbe10aed))) (q (q (w 0x35fe0f18c2c997f 0x1f941848563197e 0x12fc4004d8f809a 0xdfc1324d918ffa) (w 0x78c6168d958b76 0x1f946c78cbf1b37 0x1eea65fc309009a 0x20b26c7c825098e)) (q (w 0x364e42d80611b26 0x2f1a6d0ccbf035e 0xdfc61a892f042e 0x368441587c301de) (w 0xc240bb804d0fca 0x1f125e3ccbf035e 0x19b43ee882d1b2e 0x5dc5e3880d112e))))) (q (q (q (q (w 0x2f1e65f81af0352 0x32fe2b18d7f0fc9 0x2f1c65f8d9b0fc9 0x20325e3c309009a) (w 0x20b43ee87c51b2e 0x366e0948a70997f 0x215c4278c231119 0x106444488449b43)) (q (w 0x368e44785830bde 0x368c4158a7b0f85 0x70c11f826900e6 0x1f9414e83031256) (w 0xc2c5f0830902ee 0x325253dc04d178e 0xa74132826b1856 0x13453d87e503c6))) (q (q (w 0x307c4954a7b978e 0x20b45268844983f 0xbe45b88346949b 0x85c132826903c2) (w 0x6c418483030386 0x158c5a84b71853a 0x8fc10d8091166a 0x3256132826b17da)) (q (w 0x368642e8da11059 0x71461381e30b96 0xc2418181c3192a 0x1343f2829d0362) (w 0x244253dcbc714f6 0x1eac3e28c2300f6 0x1f142638911905a 0xd745114bc7905a)))) (q (q (q (w 0x30dc64ac98b0702 0x368e0268a7b0fca 0x354e6a98d610f3d 0x30dc4c5879b0701) (w 0x13461b87e48f37 0x36960bc8d969ac3 0x1f0c4058a730fb5 0x288c1b38d931056)) (q (w 0xc2c1c0898b1b46 0x992511ca7b1ac2 0x288c6bf81e31856 0x1343f28d610612) (w 0xa744c581c29447 0x1f92539c3090fca 0x29cc1518381184a 0x288e0268a7b1446))) (q (q (w 0x1f4a2eec63d0bb9 0x209440187bb1b2e 0x202c6cb87da94f7 0x32fa6b0c82b0f86) (w 0x225c33685770352 0x15de51181770c7e 0x323265fca371089 0x15dc42f81af0356)) (q (w 0x181c64e83008357 0x9ac03983091afe 0x5dc1bf81ab03c6 0x6ae511804d0fca) (w 0x1f943cd85dd1445 0x23b20d5c1ab009a 0x2fb45b6457786ce 0x177661b81e30702))))))) (q (q (q (q (q (q (w 0x307a0d5c30b0355 0x31cc24f479b97be 0x182c2218c610ffa 0x1e1c387862d0c1a) (w 0x367a3fec8970cda 0x19b46b087fd18c2 0x1cc2af8177112e 0x306c13482f915ee)) (q (w 0xc240e1892b047e 0x33c23fec29d0606 0x23b649d8c1f03f6 0x225c5b6c66d1acd) (w 0x1cc3fe886902ee 0x23b459a823f04d2 0x18fc3f2863d053a 0x288c0d5863b009a))) (q (q (w 0x2ef467f83008ffb 0x24414e81e304d6 0x8f41c0809d177b 0x2fb413585ed0456) (w 0xa740f18c1b04ca 0x1343fe863f0fca 0xc2c51181ab0c76 0x6ae3da87c4809b)) (q (w 0x2ecc5d1848113ed 0x92c25b854b0c8a 0x8c422804d06fe 0x2aec1c547fd90be) (w 0x153c2a585290a46 0x3845cd4a23931a 0x70c11d838b189a 0xc2451184d509b6)))) (q (q (q (w 0x1ff4422835f0606 0x1341bf87e50046 0x1ff614087aa81c3 0x1d7c6188b5d0f55) (w 0x6c442d87fd0ce2 0x38464a8023108a 0x5e43e840e18fca 0x38631f80e08ffb)) (q (w 0x296a0b6c12b02d9 0x15a40b98a5b871a 0x30c40bb80730aaa 0x217442d8857109e) (w 0x85c147838104d2 0x92c25b81c306ba 0x192434780e1009a 0xc24181878712ce))) (q (q (w 0x386321863f10be 0x3825cdcd870fc9 0x6a451140e18616 0x12cc07283649447) (w 0x2824511838d0fba 0x20346b98555108a 0x13442e88570f8a 0x259c324868f0616)) (q (w 0x38412584b70f0e 0x288e42f884f10b6 0x12dc20c854f1089 0x1d7c2c283bd0bbe) (w 0x1f94011884f0ce2 0xdfc13783030d32 0x2bc657884ae8d33 0x359c5d9c07b0f55))))) (q (q (q (q (w 0x32560bb81b1191b 0xd9c299845d15e1 0x32541c0898d0a96 0x18ac422860d0c7a) (w 0x1a3c3b984b71ae6 0x70c3248671077a 0x3842af804d0b0a 0xc2418583031446)) (q (w 0x217c42d884f0d32 0x288e10d82688d33 0x5dc0d88a770f55 0x20e41e88c2e95e3) (w 0xe0411e86410b7a 0x174c28585df04de 0x2bc42a7854b0832 0x35cc3478901108a))) (q (q (w 0x19243c2875f096e 0x1f740e1867100c2 0x158442d8c31101a 0xc2c181869901c2) (w 0x18634c863b0612 0xe02070c42d0bbd 0x21140d4854f1442 0x70c25b8d7306ce)) (q (w 0xc0c18583090c62 0x30c4338875f0ee6 0x18642f806110b6 0x39c07581271ad9) (w 0x29c421386b10ebe 0x1eac3248671125e 0x1f743e281b10116 0xc2c3f28023108a)))) (q (q (q (w 0x1840bb856505da 0x28a43228d24824f 0x6c43d286490d1e 0x49c3f08023107e) (w 0xc246bf412782ee 0x1843218563024e 0x1f746cd87aa824f 0x21140d8842d901a)) (q (w 0x49c0bb87e50046 0x35fc6ca8562824f 0x184184812703c6 0x1a6603c8c32824f) (w 0x4a40d887ab0502 0x20343ee81eb108a 0x22c44c47e190b6 0x1f9401187e09133))) (q (q (w 0x49c31f863b02ee 0x181c24583008047 0xc241bf8d7f17da 0x134093802303c6) (w 0x191441c402380c2 0x215c3ee87ab1a9e 0x70a093c64310b6 0xc0c01181271916)) (q (w 0x16b421641278612 0x2eec4b980d2885b 0x29443bf40d38862 0x7ac0e181290542) (w 0x8c216880d0fba 0x1f94184830b0606 0x5e444c442d824e 0x190440687dd0f8a)))))) (q (q (q (q (q (w 0xc2c09387e5085a 0x10b66a78838824f 0x216c42b87dd0f56 0x1ffc0bc816c8863) (w 0x1f863e488050f62 0x9941a1823d1281 0x49c0f18c370702 0x2e6a011c0610046)) (q (w 0x60453841278352 0x360c09187c50f56 0xabc121823b189a 0xe0418483030616) (w 0xc243ae835f024e 0x3192157c0230606 0x215c40687ab0502 0xabc3f2808b10b6))) (q (q (w 0x20e40c08c5c8ebb 0x190440687c50f56 0xabe157830b0eba 0xc2415781511869) (w 0x30dc13240238046 0xc246bf85630b76 0xabe011806103c6 0x17741bf8bed0915)) (q (w 0x1574303863f0602 0x78c1848d7f055e 0x217c030804d0046 0x18625b8a7e8047) (w 0x1a8a157cbdd0601 0x1f9444b866d0c8a 0x6c45cd4127824e 0x49e0118d99024e)))) (q (q (q (w 0x20343ee8a9b0f55 0x19b45cd81a90362 0x49c0bb87e5112e 0x16ee4348c348917) (w 0x1f1409487b51809 0x225c336880d0fba 0x49e09387e50616 0x1f722eec45b1721)) (q (w 0x49a3aec80d1a9a 0x8c24583090b76 0x1a7400181d6824f 0xb740f786911156) (w 0x162419e825d046e 0x233c46d820b114a 0xe09b86870d16 0x75e41c812b0fb9))) (q (q (w 0x20e40eb8bcd10ad 0x122e32286431762 0xbe4048813f068d 0x694132826903c2) (w 0xc0c495848b1aea 0xa741be830916e2 0x29ca1bec023024e 0x93c011837d14f2)) (q (w 0x22c421f437d824e 0x361404e85ee8917 0xc2c17e8269036a 0x24ac4768c1b047e) (w 0x30d22ddc29d0612 0x24ac2dd86918b96 0x49c1be829d0612 0x2cf22ddc023009a))))) (q (q (q (q (w 0x78417e8d850bba 0xc2449586471836 0x2e1461a45dd853a 0xa7418485bb0bba) (w 0xdf40268023024e 0x361424585ee8b77 0x2cd42e68c1b05fa 0x694348829d11da)) (q (w 0xc2449585bb0352 0x49c14e804d06fa 0x2bdc539437d8046 0x93c184892b06fa) (w 0xdf60118127053a 0xe2c22e8d8b0c15 0xbe45c785ef1162 0x2cd42e68c1b05fa))) (q (q (w 0x18fc2af88ed0612 0xa74026837d0c76 0x242026c023024e 0x2745de8c2b16a2) (w 0x35d411e85ed0702 0x2fb418483030386 0x1340f1826504d6 0x8e0118127053a)) (q (w 0x34da026c0650811 0x237c62840658aaa 0x49e6c8880a813b 0xe342ff89770add) (w 0xdf625784b30886 0x33f2245c1c50cb1 0x382001c08b0006 0x16ee42780e18b0a)))) (q (q (q (w 0x2fb22eec55506f9 0x234112469183b2 0x1a7608388f2844b 0x6da44cc42316b5) (w 0x6de05580a700be 0x1ec2455c1990f31 0x262246fc7fb0336 0x220a479c2cf020e)) (q (w 0x220e6b980231aca 0x8c40f818b1935 0x4142ee497790b6 0x217465f88570bbb) (w 0x12dc29a8643109e 0x1e1c4b387850eca 0x29460c5881e9443 0x18fc4418a2112ed))) (q (q (w 0xc0406582d89443 0x259c48c884e94ff 0x714259838d0f0e 0x41425b84af14fe) (w 0x25dc44184bf105a 0x2e5a48cc85b1442 0x20e444b87030846 0x12cc1c6863b10ae)) (q (w 0x20b408284af08c2 0x24644bb84b7097e 0x1f02441c85b1106 0x24663d687b7180e) (w 0x1f4c4188c071095 0x22ae45587b292ef 0x12dc25f84af1059 0x2a6e060800c9443)))))))) (q (q (q (q (q (q (q (w 0x4146b888711719 0x3944ee4af181ca 0x14ee0c5853a95ef 0x20425b8c18b1029) (w 0x1bc25c6c8170ee2 0x5407b86651a7e 0x223c1a6890e9737 0x19c436d8a8d162e)) (q (w 0x1b6c04a8378951b 0x220c42f40958ce2 0x221403084fe9107 0xcb2030c8970e42) (w 0x3340ec82e9023e 0xb442328aed0602 0x394030432d820e 0x1cdc5cb406193ba))) (q (q (w 0x2ef663f860a8e6f 0x11a41c3847f17dd 0x3dc1c986e688ff 0xe4e57d8afd01f6) (w 0x143c286871310ba 0x301644b87310a7a 0x3ec07b83ad0dcd 0x30144258afb15fa)) (q (w 0x143c2868c6b0e26 0x20b444b87310a7a 0x18fc0208535197e 0x17743ec4c059072) (w 0x12dc268812b1232 0x1d9c5c1888500c2 0x1e1c4bb885312ce 0x17743ea48538fca)))) (q (q (q (w 0x4ac3d687d30fb2 0x221403084b709a2 0x1e1c4b387671706 0x34f2030cc050c86) (w 0x16bc2da86e50412 0x17542aa83d713d2 0x1e144ab88970e62 0x143c42b885d109e)) (q (w 0x1f663f288850a1a 0x259c2aa8d2306f9 0x215c25b87870ece 0xd8c24081609233) (w 0xc3c6228469090a 0x17c0828989095e 0x2c3d387c1090b 0x21ac24287a08f4f))) (q (q (w 0x207c68987a71232 0x1f943ec84b709a2 0x2c44185350046 0x2c72242c061180a) (w 0x1f0668c87a7811a 0x17743d947d98442 0x21ae40a881b102e 0x76448cc2930385)) (q (w 0x24bc039826d04d2 0x2fa4259497781ca 0x1f6425b8977095e 0x312c602800b1106) (w 0x190c03084850442 0x2212030c8390c7e 0x121629a8bb1146e 0x1af23ecc8f30019))))) (q (q (q (q (w 0x2b5c2ff83ad0c22 0x1554226849d015e 0x20b442e884f001a 0x31ac286850f10ae) (w 0x1d9c44b8713110a 0xbb435eccbf0f0e 0x1843ec832f0a6a 0x14d435e48f38c86)) (q (w 0xbb419780610c86 0xde411b83748d7b 0x1b6c287885d1742 0x19c4442888f0c5a) (w 0x223440b4977903e 0x249240dc8151036 0x206c4d4837904de 0x25dc25b84b3071a))) (q (q (w 0x2e3c0838add038a 0x340838add03b2 0x8c47986430d7a 0x20e431f80611106) (w 0x21746118afc80c3 0x14643fd46bd8e26 0x235c0728d0c91e7 0xeb44de49258016)) (q (w 0x212c250849f0736 0x11fc59e439b95f6 0x228a425caf108ff 0xe4c40489a99736) (w 0x143444b87130cda 0xe4e02088850a1e 0xe6c1c989a91005 0x19b4389850d0a1e)))) (q (q (q (w 0x10444b888518d6 0x23ca1c9c82d097e 0x1e1c43b80e51386 0x31ac20c86710db6) (w 0x212c1c9800b08fe 0xe4c00588970cda 0xe4e011888300c2 0x207c3d580951acd)) (q (w 0x25644b8c6b0cda 0x19b40b4c1691acd 0x213c3f2882d112e 0x23ce2c488568737) (w 0x1f1408289890566 0x143c286881f151a 0x19243378885101a 0x26a601180610fca))) (q (q (w 0x2bc451086091311 0x225c33683930736 0x26a4427498980c2 0x2626030839b1312) (w 0x359c28c80b71a8d 0x19bc44b866d11e6 0x67c3e248f38c92 0xa7c02f8a8d0152)) (q (w 0x143c5d88419011a 0x221463580950a1a 0x26a629a884f103e 0xd2c3b6890f08ed) (w 0x34cc6528383069a 0x207c3c3813710ee 0x26a426484cd109e 0x26242f98023101a)))))) (q (q (q (q (q (w 0x18ec1c980611106 0xa6434843938726 0x2b5c1d68afe88ef 0x1c4c2268afd0bfe) (w 0x1a463c38767112e 0x20b408389a11679 0x1504286850f0d22 0x19c439682ed0a7a)) (q (w 0x200c4028555015e 0x49c578837c8d23 0x19b429a8691096e 0x1e1c3b38967112e) (w 0x200c4028555001a 0x33ec3f241279012 0x49e0308393024e 0x2bc425989b91441))) (q (q (w 0xe6e030839a86fb 0x2684348cbbd15d9 0xe6c3b6c00d05a2 0x49e093855f0726) (w 0xe6e25f86bd112d 0x20b444b866d06f9 0x1844bb84b70736 0x49e093863b0046)) (q (w 0x25da1bec39b1059 0x2e84318439b8046 0xa4c2e585ea8d7b 0x223418288050386) (w 0x200c4048d711166 0x34cc48745eb871a 0xde41ba82370666 0x189c2fe82b9103e)))) (q (q (q (w 0x19c436d84c90ada 0x213c3c3876712ce 0x12dc259838d0046 0x1b642f5885d020e) (w 0x110c53f81c503b2 0xe6c25b8a210966 0x1841be800d020e 0xae644181270726)) (q (w 0x67c0398bcf0385 0x2546b38305061e 0x2ec420c8a8d0f8a 0x207c336850d0a1e) (w 0x225c4428889109e 0x203444180230a6a 0xcb4006406180c2 0x20b425f8060865b))) (q (q (w 0xe4c09382b9065a 0x76413240618046 0x18441c41278532 0x215c2ee8d7280c3) (w 0x18215cc84f10ba 0x256c42b432d8c8a 0xdf6427885d03d6 0x14244d08d2311ad)) (q (w 0xe4e442850b0fca 0x255c1c983d106f9 0x1f9403086410f0a 0x4146b9437d865a) (w 0x12fc416869d11ae 0xcb4030837d096e 0x23b411786bc86fb 0x110c56b8c17053e))))) (q (q (q (q (w 0x213c42b85550a12 0xfc428586710ee6 0x8d435e86288727 0x2bbc2d785b50b06) (w 0x10641f8839307a2 0x22242aa877312ae 0x215c3388785110a 0xdf4320884f10ba)) (q (w 0xcb64418061065a 0x1e1c4b387670571 0x12dc25f882d0c82 0x18431e8061065a) (w 0x1f3457b84ae80c3 0x1f9444284b7097e 0xae6091813f1706 0x1843ec88d30909))) (q (q (w 0x11ac4298838865b 0xcb4005813f0572 0x2bc441642b980c2 0x20e2196c4bf1442) (w 0x324425437d92ee 0xdf425f832d105a 0x8c15c88970cda 0x1643e042b980c2)) (q (w 0x9b40e28da0865b 0x18402c82b900a6 0x35e455987348727 0xe4c23f80e5020a) (w 0xae43d3800b0246 0xae6441806100b2 0x11fc57881051b19 0xdf6011837c8727)))) (q (q (q (w 0x3454d80c91441 0x18415c837d86fa 0x5140a3800c8573 0x24540f5877e828b) (w 0x1f921cdc80d103e 0x1640a0839b0f82 0x1cc3ae446b8246 0x1dfc137820704d2)) (q (w 0x19b440f89150f02 0xe6c3f28897101a 0x48c235800d027a 0x9bc1bc413d828a) (w 0xe6c3f2886b14ba 0x1e1c36d89670ece 0x134425b81230ce2 0x8c02c84bf105a))) (q (q (w 0x12fc416869d0282 0x20b434e800d096e 0x51409e84b7097e 0x18444180230572) (w 0x24940a0c643027b 0x5143d38094828b 0x220c02c81410046 0x1e9c1c942b980c2)) (q (w 0xae425f882d028a 0x220c030800b00b2 0x1904030837d0282 0x50631f813d827a) (w 0x19243478169109d 0x51641687e51072 0x30ea0b4c32d0019 0x188439783870712))))))) (q (q (q (q (q (q (w 0x31c064860b0c1a 0x20b425f814502d2 0x157c09e80611106 0x4740b141458282) (w 0x1f141a4819f014a 0x1434546833d012a 0x203442781eb0a16 0x19bc20c804f00a6)) (q (w 0x34442839b103e 0x48c32488891a66 0x1840a088390fca 0x23cc40640958046) (w 0x13240a087e51072 0x1db204ac095099a 0x157c09e80950016 0xc146b94095828a))) (q (q (w 0x1e9c5ba8d190386 0x184006805908ee 0x1a4204ac883012a 0x51404a80c70192) (w 0x18f42af813d00c2 0x18609e863b027a 0x1e3a04ac48713ed 0x2942063c19d0336)) (q (w 0x2ca2030c0610046 0x64c3cc411d8aaa 0x351209ec1950f96 0x9c32c414188a2) (w 0x18f4322864105b2 0x7840a2c009000e 0x64e2b1858082d3 0x27f20cac009166d)))) (q (q (q (w 0x41c59f42b98c2e 0xdf60e28bec865b 0x7e6137826903f1 0x14221c9c3c30881) (w 0x2d021cdc65900b2 0x42a235c00b0182 0x25642d744858232 0x17760e2855305ea)) (q (w 0x3c22f5cadf1305 0x245440640018002 0x18861d084ac81e3 0x45408b80d10069) (w 0x3462ca8acc806b 0x15ec313c1f517ed 0x152a314cc630b2a 0x117450a469189be))) (q (q (w 0xc8a35ec4dd1466 0x1b665098a0b0c36 0x1cbe240848d0c15 0x25023aec3bb0955) (w 0x38a3b6c3810656 0x2c3a3d3c12105d2 0x1f063ff88050e6e 0x20e23e6c64b10b5)) (q (w 0x3123ecc857161e 0x281c4b84809982a 0x120430285330b02 0x30ca302cbaf0956) (w 0x212e0458c5f03d6 0x18ec31f87e502ee 0x281c2f6880d04de 0xea42b8872f0a66))))) (q (q (q (q (w 0x18145d7802f1672 0x18fc2a289c71012 0x2ad400648538c76 0x12042998a0712e2) (w 0x21ae5d784af08ca 0x26c459cc1b0bd9 0xbc42986590122 0x202431f860510d6)) (q (w 0x26e2a2863b138e 0x3214357866d18c1 0x6ca302c80d0116 0x1f94149829f1a76) (w 0x17b4137837f0c0a 0x292c2d08533140e 0x18ec4e3809b0d7a 0x15140bb8baf0c7e))) (q (q (w 0xac01384b28137 0x1f64329877c8c0b 0x10c2404c85b18be 0x18ec404881f0362) (w 0x1f6438d8d668863 0x1ec2404c07318be 0x1c8c0d6868f15ce 0x4ac6a789c50f2e)) (q (w 0x1ffc40287c9100e 0x142c04d84310fce 0x89a04dc63f0c76 0x1742f6823b053a) (w 0x2ed42408533140e 0x1760058545035e 0x317c3ec864f0ef9 0x142c02e881f10be)))) (q (q (q (w 0x142c404863f0c76 0x17631d81770c7e 0x292c1d484850965 0x17440644318c76) (w 0x18fc2a28baf0862 0x17604d800b000e 0x1f9204dc07b0f21 0x6b43e244318116)) (q (w 0x266c3d580ed090b 0x1f7442d83d71a9e 0x142c3fc88571072 0x17440681770c76) (w 0x1824157405d8c7e 0x2bb424484af001a 0x1f943048b86855f 0x3946bd84af0966))) (q (q (w 0xf5c391899b0d1e 0x215c41c8c5f0fb2 0x18ec28582af000e 0x203402e8177175e) (w 0x5f43c8405d8c7e 0x265c3f242af830e 0x317c39b87d88913 0x18ec28588571072)) (q (w 0x12ac1c6854f0832 0x182602e8ba30902 0x1ffc3e4812b0f81 0x1204255838d0c12) (w 0x1742a78ba30832 0x17631f863b0a16 0x1464497807b0f39 0x13fe09b84fe8c13)))))) (q (q (q (q (q (w 0x5dc0d38a470f55 0x2eec5d984128e6f 0x22fc39b854f0832 0xf5c09b85010e3e) (w 0x1cde42b883910b6 0x1e5c14480ed15b1 0x68c0d387fb0f62 0x13fa3e0c1770352)) (q (w 0x39422188710e36 0xefc5a688390956 0x153c4e38177162a 0x1cdc294850b1286) (w 0x174294863b0a16 0x70a02ec63f101a 0x27e43dc43bf8552 0x2b6c6af47379afa))) (q (q (w 0x20e43d583d700f6 0x18ec285884510ae 0x62c40b480980ba 0x2042435c83d10a7) (w 0x1ee2469c82f0316 0x23b66b288130306 0x24ec479c2030385 0xab40a881a51316)) (q (w 0xa7c440490f8c76 0x12043f284190a5a 0x1cb42578cfd0a7e 0x1c8c46480e50d1e) (w 0xf5c0c58a1b1336 0x211442b8839103e 0x142c404890f11aa 0x202602e852f0c76)))) (q (q (q (w 0x215c41c8d591511 0x18ec2858809108a 0x17631f880d00ba 0x217c1a7864f06ed) (w 0x1c8c37187dd103e 0x215c1378137161e 0x136c4988b151072 0x2114285854309ba)) (q (w 0x1c62404c63b00ba 0x207c58a8909122a 0x20e428583d710b6 0x18ec26e84db10ae) (w 0x1c66404884500ba 0x1eca3e7c17d0f9d 0x1eb2404c7cb02f2 0x2c540d548c98306))) (q (q (w 0x242642284df09b6 0x1f9238cc05d0e32 0x2c54137829d1096 0x18ec2a184db1262) (w 0x212e38c805d0c7e 0x4dc3cf8cd30e45 0x20f4634890f1436 0x142c425852f105e)) (q (w 0x1fe2297c7190c76 0x22b43e680ed0046 0x215c41c885f0f8a 0x211428584dd09be) (w 0x1c6402e863b0a5e 0x1f12297c05d1212 0x1b8c1bc471989ca 0x12dc29e87351097))))) (q (q (q (q (w 0x24c4137881f0316 0x14d429683fd0a16 0x14bc4c9805d090e 0xf5c21188ca915b) (w 0x232e42b883910b6 0x18ec2858993115a 0x22b6297805d096e 0xefc18a863709ed)) (q (w 0x18ec4e389310546 0x14d429683fd070a 0x22b402e84870a5e 0x13dc6ac88ca89ef) (w 0x12dc31d850b0a5e 0x17631f880d00ba 0x1e7a27bc6191425 0x31e06387b9032e))) (q (q (w 0x22020cbc1cf11c9 0x2f3441e452d87fa 0x14d618b81c28a5f 0x153a440c31d10d2) (w 0x6a467048ad886e 0x239607687c69197 0x286a484c6051431 0x217a487c18b1402)) (q (w 0x54447e49258f9a 0x23260be88c892b3 0x23ea4adc4231069 0x27ca47dc3150aee) (w 0xe842984971886e 0x204c0be87d08a63 0x23740b7453b8a76 0x262614f8cf492ef)))) (q (q (q (w 0x40606b81010241 0x204a1b9c27f06e5 0xcfa063c0c71156 0x6c445648ab91a2) (w 0x23460d28c86915b 0x1eb244fc89f1031 0x193c40f48e591ca 0x313c6bd499390be)) (q (w 0x20224cbc7dd10ae 0x120450f48099192 0x1f740be881e9193 0x1f744e288569337) (w 0x26a659888e49343 0x1e524dcc12b15cd 0x2ed24dec7a1039e 0x6f425a49c59912))) (q (q (w 0x27ce0f28b1a896b 0x20024a9c44312a5 0x153a4fcc7fb0316 0x108c42849fd89be) (w 0xe8c0f285809403 0x10541eb8a008747 0x3b46014a01882e 0x28665b3881e9417)) (q (w 0x25250fc2210019 0x61c51440958902 0x21240e787f49443 0x291e6ac8844946f) (w 0x300a544c07b0f2d 0x210a546c0ed11ba 0x73c5464a9b8316 0x2ad642387bd1567)))))))))) (q (q (q (q (q (w 0x2b361eb8b6f09f9 0x1744fb809517a5 0x2e74083800c95b3 0x3bc4704adb8602) (w 0x2b7e4be8ad891c3 0x9a43f24aed95a2 0x2bc6039807d15df 0x308c42786f70939)) (q (w 0x27664ec849e8def 0x1f9257bc2490bd9 0x31d43f34aff853a 0xc5c50b81c29637) (w 0x1b0e0e786c29663 0x177606885dd0afd 0x1c34064816118bd 0x308c30584431642))) (q (q (w 0x1fe407985dd0abe 0xb9c17182e9060e 0x101c2df85cd0386 0x12dc31b81fd0bce) (w 0xf5c31f880d105a 0x18f441c863b10ae 0x13c43e2897509ba 0x101e31b85ee8193)) (q (w 0x16fc3f2808b0e99 0xc40038a270cb2 0x3244ca83a50056 0x13741eb840704de) (w 0x215c4a1863d1072 0x13b431f880d0c76 0xa8c34a402b8c6a 0xe540a684168193)))) (q (q (q (w 0xae0158bc8829b 0xe963fc83130f89 0x1fe2203c0fd01de 0x139c2a445dd9a16) (w 0x308c25146358056 0xacc30584430d2b 0x317c34485dd0e1e 0x1f82386c55f1796)) (q (w 0x20b4386c70d1512 0x1fac31d863d0c7e 0xc342a581770352 0xe1c35e8a4f063e) (w 0x185c31a843b0832 0x26a3a6c02b09ce 0x1c5434781731456 0x46c24984430946))) (q (q (w 0x341a04dc1770366 0x21c40b7886d0102 0x1c5434786c902e6 0xba424984430946) (w 0x26c0d1832305b6 0x26e0bb83950ff2 0x46e0b988711511 0x113c26280171345)) (q (w 0x12842b68b5b0822 0x1c3c4b388bf0946 0x1f1408d86890d16 0x101c04d83130c7e) (w 0x18e42c188a108da 0x152c0bb83950c2e 0x213c21d841909ce 0x18d43a6882d149e))))) (w 0x217401583870d7a 0x57 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,693273021171997288913306787847),(1,282282671486287045049480241184),(2,220453289410566),(17,136352395354240),(21,9187564039927376003163),(25,693273021171880193123770572810),(26,46524764912514074712604728224410419217),(27,16644833409),(29,65289410570967669760229511),(30,114910240563337),(38,71334740861516989502693515),(46,133605495619799),(48,74961887142613322904313953),(49,14631256091),(50,108203325485551235583762519),(56,544755279439118145865691332752),(74,1035949424760234184),(76,100953940049925980071526414),(78,2454456315757160032593616063086606),(98,972895730300936330),(99,1008911879848984609),(100,9187564032779745763501),(103,17833685210871661313736710),(104,9187564043226314383574),(105,8302003221998886633617),(112,911167394966457489529921871920),(120,102265050898493),(127,118477903405421912725274630),(128,65289927079803932852248712),(135,74961665925842512922214550),(142,13355960682153648021546),(146,224852074258438),(147,1085468127255675049),(156,3320675157441081655311),(158,864776900026572833),(160,34759827421229969580310534),(162,986388935453491335),(164,102265051635847),(165,119857237680263),(166,3837386691975114735630),(167,3383607),(168,106114483200145),(173,4462605538907061055616509398958228),(180,120408805597319),(182,32342123342418309883805710),(201,1089999768187879590),(202,8929206034601757237383),(203,4722830383870988599310),(213,10470228001),(219,4543774792309250173201555955736712),(221,222104838832168),(228,31131758528153741401669642),(234,10847144907794660253719),(235,14631010331),(237,792729753027223687),(239,127008761110697),(245,128655343083563),(248,891425031574052344718489616454),(252,8855202846491604951089),(258,596758433233548811791408177292),(264,17531121683048928624328710),(274,1058442681200550027),(276,1053939631262097546),(278,321265438430319699119964784956359499186314),(293,9150666050922934640728),(299,576487143736950822),(304,58337570675922776699854991),(325,33851841631294956146851856),(339,106114953126033),(343,85771571175457),(348,616567590663134072626495529160),(361,851282596369686674),(364,8929061901822569136274),(400,16711516313),(403,136352328237208),(405,136351657074840),(406,8486488680434569994374),(427,2250764014361208225820),(434,1288061930967343126),(441,11806492730053185994799),(446,96768768434215),(449,220457719136328),(457,9187568551772603121808),(461,38884381549102805915778324874065657998),(465,1040455773166362759),(466,16710549528),(478,576527280341049432),(479,1085473625149415596),(480,109412682498185),(481,136905439715529),(482,66524815949856),(486,1049465169229701254),(487,7969930299079226892424),(505,1639371844329545772),(507,119860794843274),(508,70126220897290829648224390),(514,995390085313699978),(515,16710819863),(532,279803768429039432424491483185),(534,981846848354623505),(536,1425423),(561,8080646800015084404883),(563,8043744303020015943879),(565,70730278001252019729522835),(571,1085468127255666827),(575,73148498570861897797746822),(578,123705863839768),(580,869288196302815278),(581,8633913992243559088167),(587,38689205310399632579715104),(595,14564253847),(600,968382781602865235),(602,1085496168560328873),(617,36271058496239748084465688),(633,136903761952921),(635,9187573055923462799541),(639,1558296054712647739),(651,1837521980522823709),(652,576510784042172438),(658,121510733349021),(662,132505983885488),(663,70730425165314363635752986),(664,968386083560824967),(666,136902151078056),(669,123158188490785),(699,869290946961080477),(702,70126220951342823417364654),(708,11585037213481465954351),(710,981868291314892833),(712,36271648864101102147436584),(718,1121523315976298665),(721,1085495617529675945),(726,85772108693537),(733,911193387461906544011992899632),(738,7464226349789387355817909219360840),(745,1080994216724144288),(748,38690090848694061415014432),(750,819702964292943898),(757,75264561576132710787383496),(770,118761685377159),(772,8043429004856409718806),(777,4132561606655254822952),(778,112443752355270242096021554),(783,134706416476340),(784,7969961829224621981831),(787,1121528814071259303),(788,75264524655623515695136942),(790,70376865300568),(804,3539072),(811,213856219643910),(812,8633913992245169733770),(813,216055242899462),(814,218254266155014),(815,213308745809960),(816,34456525915544702910005266),(817,222652312666118),(818,224851335921670),(819,224853617901608),(820,3449143),(821,38689795660247138023374880),(822,3514655),(823,3547451),(824,3383424),(827,576522879072854048),(829,3449113),(830,3514649),(831,3547417),(832,1734183115005916004366),(833,3547421),(834,3383583),(838,576510782230208526),(839,3547423),(840,1013430876867133593),(841,13208332681419566800943),(842,1540357522237046806),(843,7342514559495806952394095774220328),(844,1771099123350495248401),(845,3186983),(846,986407080079843475),(848,17531343052985563827470346),(849,1288149350665551919),(851,1860013037537542158),(854,166578159271950),(856,3547439),(858,1842034374364004401),(859,3186995),(862,75264598474121708652110024),(863,2810167),(865,31131869222130632009891854),(868,3547447),(869,576493741612089370),(873,1121528813870096557),(874,9150548930945954291766),(876,5050916748232006472816148891484312),(878,3088705),(879,2213875031463086571546),(880,2892097),(881,3547457),(882,218258695880776),(883,3099395317538511470598),(884,3318091),(885,222656742391880),(886,3210003717241516040217),(887,576514084523163665),(888,224306009833544),(891,8485970702149616328786),(893,3383631),(896,360328654267564046),(897,3514703),(899,34457559077345613054541842),(902,182604675714092287084306192173606788796384658801819670),(903,3449175),(905,3514711),(907,132505379938449),(908,136903762042904),(909,2842911),(912,3514715),(915,3431499767861029175324),(917,4722776358269995270214),(919,1094498969097773234),(920,3514721),(921,4722848424660730306640),(923,123155504037921),(927,576519582283071558),(928,3837386676579804241942),(932,33853797224871843798024232),(936,3481963),(942,972895731106586825),(944,103915594293390),(945,360326455244308497),(946,3416435),(947,3449203),(950,614076597019353569527541760152),(952,1558304301049856026),(954,1585320401054597185),(955,1558304301049856059),(957,11806492703664504045597),(958,2842752),(959,576493741612023834),(960,576496490458251296),(961,194069171585038),(962,3408000),(963,3440768),(964,3473536),(965,4722884453457749278807),(966,576519582350270546),(969,864786795631353905),(973,74962293200719306162569384),(979,534854175943384603354314457224),(986,10469253145),(992,557129238669591931213530480695),(998,16107184249),(999,981870486714064929),(1004,1558374128561127450),(1009,9150639005139001606187),(1013,117659959230487),(1022,1008892084880678937),(1028,105563586494497),(1037,599233709660938544266187636774),(1044,837769592356388891),(1061,1950129011758071840),(1065,1053947873035296801),(1072,1094495120404390089),(1073,12322934004627232448586),(1074,14832836817),(1075,2629919),(1076,1085473624679514269),(1077,1053965470992777249),(1078,170430141227058),(1079,871584749912845593437014818848),(1080,1288079525166710806),(1081,2941215),(1082,4722659243235851026446),(1083,3449209),(1084,1008908577555570715),(1085,8966176093294126874824),(1086,119311441690777),(1087,1035947773545725979),(1088,1121528811319722141),(1089,9150666050926625685601),(1090,576514084792107040),(1091,1085496168560468137),(1092,576514084523606048),(1093,3481959),(1094,4722884455657577693222),(1095,70376865202264),(1096,9150666051479267770566),(1097,576522881690370096),(1098,11142297321521979711530),(1099,3506304),(1100,12322934004627232448526),(1101,70372435574806),(1102,96768164479022),(1103,8855301932278463569979),(1104,136905573990569),(1105,1288079525166710798),(1106,11142315338119512449038),(1107,123158188392481),(1108,1855549571292594208),(1109,1292565532004139034),(1110,1013428676904624273),(1111,132506722082992),(1112,118211527385238),(1113,72846414644858892733243558),(1114,166578159304718),(1115,1288082823433101326),(1116,102266796662930),(1117,1044962122311065775),(1118,103914385440826),(1119,3481935),(1120,576517382991380494),(1121,93693927983656080322551830),(1122,1085491219751575712),(1123,31133049948863736691679246),(1124,8486515705333017125064),(1125,1121520016233603229),(1126,27808651491857247890653210),(1127,3416379),(1128,869298093920854161),(1129,1008926176184057889),(1130,15033958529),(1131,599232499111764944048062873734),(1132,1040432131049119914),(1133,3481903),(1134,157783609884694),(1135,7084387477404552478753),(1136,3247018808625516986393),(1137,157783609982998),(1138,819740904289173527),(1139,4722830383871055749134),(1140,1950085030084919310),(1141,2810191),(1142,123158188458017),(1143,1040432131183337622),(1144,9150593984536427307062),(1145,15637840044),(1146,106114953125934),(1147,106114751733806),(1148,213310893555784),(1149,869290946088640665),(1150,12953419929),(1151,11585073225236054728730),(1152,3416411),(1153,34760011924706101771681818),(1154,136904835915888),(1155,106114751266862),(1156,534855084408654759800486330503),(1157,2744607),(1158,157785287868430),(1159,316941969902793786245742338107),(1160,8486466127799199137824),(1161,1040432130981970062),(1162,85766269542459),(1163,8929206021953145167936),(1164,1085466478122492072),(1165,8634085096041432768608),(1166,66196252509633430609363084),(1167,1008926173768187931),(1168,842269899086766219),(1169,1771099121151471960078),(1170,16644964481),(1171,972895731307430035),(1172,118211795427475),(1173,9150670557827942449320),(1174,1035930179346415643),(1175,70370891841550),(1176,1085489020795486384),(1177,3481969),(1178,11806492703663698739217),(1179,132502963200105),(1180,130307833077932),(1181,1085496168627437740),(1182,1085496164869308585),(1183,8486484158686758821927),(1184,103916332482716),(1185,132506252378321),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1188,13872528070710057959509),(1189,1693419988130209817),(1190,11142315338119445266446),(1191,1396172513025081391),(1192,32340979549720044529565710),(1193,972895727079022663),(1194,13355929156955450859567),(1195,3416427),(1196,106113409425553),(1197,1080983763846643793),(1198,4722848401019082522671),(1199,1085497268072161446),(1200,557135888315051691075982991500),(1201,1080987620124303517),(1202,1080969473349263407),(1203,3449191),(1204,1013431426891849928),(1205,118211594215559),(1206,118211594494102),(1207,8855301946026721869968),(1208,1013428676904296593),(1209,123709622509772),(1210,136904298930380),(1211,247718872374001686),(1212,8154433776310325674119),(1213,1121529363693240532),(1214,123709890977992),(1215,8634112159971199967296),(1216,2744635),(1217,9187577558973267247304),(1218,1914089222441615402),(1219,1914056233065988110),(1220,1085494517279613073),(1221,106115020226720),(1222,123709555318944),(1223,9150598488137598763160),(1224,123709823721632),(1225,16644571265),(1227,8633778838621582123040),(1228,1288077324331466777),(1229,12886179873),(1230,1013430876196315281),(1231,576511335945879578),(1232,1558374124400377947),(1233,3357685765020355543046),(1234,127007620407462),(1235,1292566082363932698),(1236,708156714352098731040415342606),(1237,1121520016703504534),(1238,170976205783054),(1239,247725469443735566),(1240,1013424279059169433),(1241,130307833176236),(1242,7505387856700126030729720984199195),(1243,1085497268072095913),(1244,1288079524898250777),(1245,1121528813870252208),(1246,8486322008206566809616),(1247,2744448),(1248,123709622419609),(1249,931027632500442595834974445600),(1250,7969961829223347151000),(1251,1085496168627806416),(1252,106114416181401),(1253,1288061931168702486),(1254,1085491220019675289),(1255,842273747645841542),(1256,316941969902793790644325449754),(1257,70371898556442),(1258,109960827576454),(1259,1585329197751697440),(1260,3247018815224130453526),(1261,70373710807054),(1262,70370891874326),(1263,247725469443768342),(1264,70370891841553),(1265,284753715345052492021656395793),(1266,111229698818183583327068231),(1267,1085494518957400233),(1268,1585333595798052896),(1269,10552519497145680920590),(1270,576509136654090262),(1271,576509136654090295),(1272,9187577559523492823249),(1273,1040428282691068039),(1274,576493191252230170),(1275,1035946675981140168),(1276,1008911882129981473),(1277,123709823778849),(1278,1013428127618302105),(1279,1121520017039089872),(1280,100954161428872561898864654),(1281,1540287703315832914),(1282,1288077325875019802),(1283,130307229155533),(1284,13208413754460270772294),(1285,1288059733152104473),(1286,1121523315976364201),(1287,13208386729564038815782),(1288,1044962122311319752),(1289,1121530463808970968),(1290,9187514500331140169928),(1291,1085495066498539680),(1292,16107700353),(1293,1558296054712582203),(1294,576514084792041504),(1295,842269349062525062),(1296,157234525061137),(1297,1058442681200779406),(1298,34456525915544701768908806),(1299,1121528814205984976),(1300,157232310468625),(1302,34760417753075723381850138),(1303,1085496168627699916),(1304,15090724729618744590346),(1305,9187573055923462799573),(1306,3210111812980367835146),(1307,8855473083357954695207),(1308,576519582283071502),(1309,1013430326641533073),(1310,123708816728209),(1311,70373106647072),(1312,186368428949510),(1313,127558852591655),(1314,360328654267564049),(1315,16107962497),(1316,1013430323420274833),(1317,9187564044875917402320),(1318,136354475982937),(1319,9187573055923462873301),(1320,12885696545),(1321,1508769654561849426),(1322,284758551638698843234070356050),(1323,70373106745376),(1324,9150521906047507890285),(1325,118761684787223),(1326,792729753094414482),(1327,1932092624492707862),(1328,27506272508045244336586758),(1329,3357699280767241740306),(1330,1666466560019808338),(1331,1666466567536140370),(1332,4464503924086947323918),(1333,34760602292582301121052759),(1334,1080987619922960528),(1335,8486488680986473832648),(1336,70370891874321),(1337,8892199938872944361518),(1338,8892199941622461694112),(1339,1288061931168702481),(1340,1085473625619144864),(1341,708171223601909577270332014624),(1342,9187564043226314358984),(1343,8929174493463661822102),(1344,1085496718383251629),(1345,118211594018951),(1346,14462706768234112671750),(1347,1639371844329496620),(1348,102264245534735),(1349,12765664862997775466555),(1350,247723820579029017),(1351,8929206035155875692742),(1352,1085494518957662409),(1353,224851335962634),(1354,1085473625686147217),(1355,9187573052624927908041),(1356,132506990485680),(1357,1117015860943790113),(1358,12619077197077225750535),(1359,972895730301067417),(1360,183624683593798),(1361,15090940898555117887506),(1362,6936745975222539288715),(1363,869298643475431581),(1364,6937411063155642406598053234081868),(1365,118207567044679),(1366,1630361895557636173),(1367,856757874586225719177231654945),(1368,127008761258150),(1369,463901001343303705),(1370,70730646634335134282014752),(1371,1085491220020101280),(1372,1085491220020125856),(1373,1089990971021205705),(1374,8929264583050610270409),(1375,1085496168560591049),(1376,157785287901198),(1377,8560329705972183711912),(1378,1540294300318351379),(1379,1121528812594897041),(1380,136903762043084),(1381,1040450275608289415),(1382,3948017612972844777486),(1383,1121529363693281496),(1384,9187568552323835470040),(1385,1121529364297220297),(1386,8892389116998885998797),(1387,576524531696156754),(1388,8486497689285307326664),(1389,7932924208295196278922),(1390,842273746773524627),(1391,8486515705333084250312),(1392,12618090917005437370455),(1393,132506990280785),(1394,1085496168560664777),(1395,1288059731944095769),(1396,13208413748962376736809),(1397,1288077325875019790),(1398,616567288468550136919527973064),(1399,96768432914478),(1400,96768431890447),(1401,132506722107561),(1402,10551947485560669921312),(1403,1085481872090595501),(1404,1089990971155439762),(1405,12618090910408166268950),(1406,12618090910408166268998),(1407,132504104607790),(1408,247725469443760142),(1409,238047958712342),(1410,8892375600151817486536),(1411,1121528813870399686),(1412,1657386792259428400),(1413,12765561280206010277917),(1414,1013428126947156118),(1415,1558304301117038618),(1416,224854087524358),(1417,1747432393037717551),(1418,123709890822301),(1419,11806492703664504217632),(1420,1819489987075645487),(1421,4665414777546231610184400822984736),(1422,1085463728873414798),(1423,1085463729074946190),(1425,9187564045425740357849),(1426,1085463728604979342),(1427,1044962122311000233),(1428,1630361895557619754),(1429,8117409665079062012051),(1430,106115557032093),(1431,1040428282691272873),(1432,9187564043773855203488),(1433,96218677100583),(1434,9150670557827942441133),(1437,1035946125889290383),(1441,1085495065357689003),(1442,8523413684433464967302),(1443,1040455773166289031),(1444,968382784086392978),(1445,1396179110363324454),(1446,128107534688406),(1447,777520040665260331767813251119),(1448,127008760782983),(1449,8486511180284925698087),(1450,1121528813870399654),(1451,30829600828698431366184966),(1452,1121528814205796553),(1453,1504258906229702670),(1454,13577380161131920097297),(1455,70371898556438),(1456,1008885488952279121),(1457,391843407506702350),(1458,1080966175620202523),(1460,1504264404458881038),(1461,164378196393990),(1462,1932164099391881230),(1463,190770636734478),(1464,1035933474257379361),(1465,56826413423925238221193362),(1467,136352328212647),(1468,1040455773099180166),(1469,1094503917571063974),(1470,11745444009),(1471,995415378779332754),(1472,6862977020473640075402),(1473,119857237205085),(1474,9150670557278186635437),(1476,12987084350772745011232),(1477,123159598211216),(1478,104580717454782197068726298),(1479,9150634525731381903510),(1480,1085495068646342832),(1481,9664061455),(1482,126456052375686),(1483,1504261105521393734),(1484,1504261105521393678),(1486,968374537145409671),(1487,16711688364),(1489,8302016736649549185180),(1490,56826413423925238221193367),(1491,8486321992267675230262),(1492,3357699280217485934598),(1493,842269348727054478),(1494,103916399616169),(1496,123159933321309),(1497,1179663),(1498,7969961829223346929810),(1499,1040455770549117063),(1500,127558852501670),(1501,123709286916241),(1503,1062978720112394410),(1504,128655344132265),(1505,1085496168560730313),(1506,1121528814205984944),(1507,8486466127799199408160),(1508,1085491220020134100),(1509,10552519480646496944150),(1511,72845455256526777952116878),(1512,9039918025895102906524),(1514,16108036313),(1515,13355929156955920621615),(1516,9150422813659485626426),(1517,1693419988130340967),(1518,118761685573767),(1519,74962293182682366792278184),(1520,1117015867252736089),(1521,15704219723),(1522,13208337187767973240879),(1523,131955691233424),(1525,1049465171511795922),(1526,96768768655499),(1527,8486475169636828758150),(1528,941344690761965702),(1529,1085491218744606873),(1530,128104850071694),(1531,1121528814071316649),(1532,1085473625149415592),(1533,132504104632497),(1534,837769596718465051),(1535,157233317101590),(1536,1013428127618662560),(1537,157233317150742),(1540,1013431426891849943),(1541,1085496714558021774),(1542,9187568546825404866761),(1543,15033663521),(1544,73146875099735434166681735),(1545,1121528814205870256),(1548,8043483056850581823569),(1549,8744810635517526139046),(1550,792729752825946256),(1551,74962293200719305290121384),(1552,96768767614991),(1553,15435751495),(1554,74962292998031483535220909),(1555,74962293209700666021634215),(1556,792729752825888902),(1558,9150666051479267508390),(1560,136354877808745),(1562,106115154411688),(1564,103371644061172647422779414),(1566,1058442681200779430),(1567,869298644482097320),(1568,106115557187752),(1569,1008927826593251472),(1570,842273747646120104),(1571,18438258805648117498970122),(1572,1841985993033531402),(1577,1085481873164337325),(1578,1040437628540108969),(1579,8080516174183870578843),(1580,1396179110363324438),(1581,576510784042172430),(1582,576510784042172433),(1583,119857236893723),(1584,10552519480646496944142),(1585,75264524642109965081100456),(1587,8486484121854260568154),(1588,1008926170479853643),(1590,70729023428980979902242951),(1591,183623811121169),(1592,837755298705260571),(1593,963872585039691799),(1595,36574249204354882725945358),(1596,183623408468015),(1597,170430141227046),(1598,1288061932712206361),(1600,1441222253865304089),(1601,968358042658816138),(1602,747786514375139103323181146126),(1603,869298093920878737),(1605,869297544030847121),(1606,1288149352678817824),(1607,238047958810662),(1608,1044962122311319761),(1609,74962256293718159898493070),(1611,1914089222441812010),(1612,213858971246598),(1613,576522881220673568),(1615,127008760971369),(1616,75264524655624065786445995),(1617,1085497267669303441),(1618,6510092348),(1619,1013428674152865937),(1620,123705595469969),(1621,9187573055923462774873),(1622,9187573055923462873297),(1623,106114617417881),(1624,96768768655375),(1625,106114751783065),(1626,792729753094307879),(1627,2213875024314650247182),(1628,1013428677642551441),(1629,213858702778378),(1630,792729752825872427),(1631,123159664599129),(1632,1049465169229701263),(1633,4722641234886199042070),(1634,162181455118376),(1635,224307486441571),(1636,1121528813467541680),(1637,1121528813467697312),(1638,12322934004626560786446),(1639,123709823328401),(1640,4722884429816101527578),(1642,1288059732145324039),(1643,891425031574052344718489354278),(1644,130306960687304),(1645,767614100285683728870908674075),(1646,2176950012070290743302),(1647,9187564039926302974112),(1648,1121520016233332893),(1649,1675403390463221812),(1650,8195009592078595304595239553302568),(1651,222654258888719),(1652,1085491220019650705),(1653,70370489188366),(1654,1292559484488859662),(1655,74962293209700666021634218),(1656,8633913992795529773222),(1657,1612380482799722566),(1659,576519582752784426),(1660,1010267275345448851108805279782),(1662,1288079525166833696),(1664,1121520017038999712),(1665,9187564039927443488925),(1666,3288653839),(1668,11806492703663296086033),(1669,391843407506702362),(1670,95666101813270),(1671,131951059804241),(1672,12322825909438941159438),(1673,576496489585704977),(1674,842269349196734606),(1675,100065759387671),(1677,1288077325338148889),(1678,824254950418817166),(1679,1085466478122467473),(1680,132503232192657),(1683,200662080110598),(1684,4722848400468722704410),(1685,4722848401019082498074),(1686,91276150149420264703877134),(1687,981902378725490711),(1688,1558304301049856011),(1689,4722803382066446860314),(1690,544997681681260576),(1692,8154420235271450837128),(1696,111829881506892948957519927),(1697,1085496168627544240),(1700,98967926169768),(1701,108203104088588605979025455),(1702,1288061931168702478),(1703,508965587872096273),(1704,435805674616520401644369838214),(1705,123155772473377),(1706,869298093987930257),(1707,83568722632727),(1709,8855491099955487432747),(1710,1288131754116513806),(1713,837755302261776400),(1714,105563317608481),(1715,1288149352677900302),(1716,869293696008650897),(1717,85772108308513),(1719,1117012566838542363),(1721,136349643186265),(1722,130304208887976),(1723,1990714),(1724,106394622395774244099989536),(1727,74962256293718160435437736),(1728,3948017612969488891918),(1729,465519862336850895076083253388),(1732,1085473625686122641),(1735,8486466127797655748697),(1739,10551929455767185498137),(1742,614090803336724207551904940176),(1746,1288077326143430681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2174015863d1071 0x22c0e2889c8057 0x222c5ad856d00e6 0x26e1ca8419117e) (w 0x18e42f3861719b1 0xdc607883708237 0x105c2b680731665 0x7ac45f888b0fca)) (q (w 0x1f64466871f040e 0x203462f83d7069e 0x207c1ca88570fba 0x46c5258583109e) (w 0x217458a863b0c7e 0x20b441c802b0a16 0x167c31d89c68237 0x46e015885d0236))) (q (q (w 0x179a262c12d1199 0x46c4ba84030c6e 0xac42e805d0056 0x268404d871e8237) (w 0x213c2c185e50c76 0x185c527882d0c72 0x150c4a18b150d7a 0x217441c811b086a)) (q (w 0x70a08dc02b0a16 0x33245ac81fd048a 0x26cc2f84635886a 0x128a35ec1bd03fa) (w 0x186431a471f872a 0x25f4276859f0c72 0x46e015885d0236 0x18664128b630fe1)))) (q (q (q (w 0x1fb231ac1a910d1 0x1d043f387c7025a 0x22c2ee8619072a 0x7b404882670fca) (w 0xacc45c80090016 0xc34397882d0fd6 0x17b42968d750a66 0x157c31f81c10546)) (q (w 0x18ec4e385831496 0x16b43f5870c825b 0xc7c1868a13105a 0x18fc31d811b17a2) (w 0x2714305426790ba 0x292c30b84810abe 0x15140d8812d0a66 0x18ec18e81770352))) (q (q (w 0xa8c296830d063e 0x4b6015885d0236 0x17420c843b04cd 0x46c096854f10d2) (w 0xc740e1885d0056 0x217431e811b062e 0x18ec31b89c6825b 0xac096854310ba)) (q (w 0x4b656081728057 0x128a133c90b02e5 0x26e04d83950e22 0x231a2eec02903d9) (w 0x25f4680461780fa 0x186621a842f06fe 0x1fac04586ad1909 0x25f42a681771636))))) (q (q (q (q (w 0x1522356c4dd09da 0x19143568ad312fa 0xab4137831f0c82 0x186601585f30c32) (w 0x99e427826716b5 0x22c537882d0fd6 0x2f242a481770832 0x2e42356c97d0a96)) (q (w 0x332435684e70c6e 0x158c18f86290c32 0x1f9401585f30c82 0x7b46144619861a) (w 0x20b404d884e8d5b 0x160c22d809b8fd6 0x142422184830c72 0x1ab4003814907ca))) (q (q (w 0x6a40d88389061a 0x25f42a58bc90a92 0xc7c18e86410c8a 0x52630c829d1992) (w 0xf9614e8c1b1825 0x7b463689430191 0x524273830d07ca 0xa7418e86410c8a)) (q (w 0x11ac5da40c98c32 0x2e444ba845b095e 0x78c4578a1112fa 0x332406485950af6) (w 0xc7c2b18619053a 0x32601585f30c82 0x244508800b1769 0x994134856303ca)))) (q (q (q (w 0x70c6ba84830b96 0x25d418b8a13063e 0x17bc1ff8b910876 0x33242ca831d178a) (w 0xf9610b86468293 0x7b40148269173e 0x14d2273cbf70292 0x2fdc273826507ca)) (q (w 0x994660826887cb 0x172c10d85e909cf 0x17cc0a483e5173e 0x4b20a4c0c90056) (w 0x16b4085847f0fd6 0x1c005831f0116 0x10ec21783d107c6 0x17b45e28bbf0832))) (q (q (w 0x32401585f30b96 0x42e31a81490fca 0x1bc005804f16e5 0x191c0e0835d049a) (w 0x3242f6843b085e 0xac2f9810b0c6a 0xf5c04c8826809f 0x20c45ad882080df)) (q (w 0x22fc560806f0133 0x28543f581730d16 0x22c4f8897b0906 0x17cc20c85e10a8e) (w 0x5dc18f80c90056 0x20845f287ec849b 0x142c2a443e39062 0x1a244b383e3132e)))))) (q (q (q (q (q (w 0x2a3a29ac7eb02e6 0x22c29a89ff1192 0x32401585f30752 0x191a29ac31f0fca) (w 0x14d4004814b16e6 0x9342f785830c6e 0x13c124838102ee 0x18d4085856318c6)) (q (w 0xac2f981c1037a 0x5243f28cc90192 0x42e0648838809f 0x9360b7887118e1) (w 0xe345098a670af1 0x1c3c57d84a3096e 0x93434386890eca 0x12542ca830d0fd6))) (q (q (w 0x11340bb81a9035e 0x1c3c34a45358056 0x113429a824d0d12 0x14d60bb81a90056) (w 0x42c29a80ef0f89 0x2f22085c82d035e 0x22fc20a453595b2 0x18643458d5c8c33)) (q (w 0x10640a487e50116 0x284c29a848113fe 0xc3418b837f0c3e 0x12cc2578ad3071a) (w 0x3240bb810b09ba 0x1fe2085c02b0be6 0x5bc344866918b2 0x5dc186880d026e)))) (q (q (q (w 0x20e408580e50056 0x5243f2410b8192 0x20c41bf82f5039e 0x6bc3db87ed01da) (w 0xf9431445358192 0xf96321837f0ac6 0x5dc29a807b1359 0xac2f9810b07ca)) (q (w 0x1fb407681b10f3a 0x14d606481af0f6e 0x1fca31ac8730ad9 0x4b609683d7156a) (w 0xe3430c868b1351 0x22c09680e50966 0x10640a486430fca 0x14d456c89ff06fe))) (q (q (w 0x6bc0d4817707ca 0x17cc569810b0192 0xf9618684dd0056 0x1fac133812d1041) (w 0x8745e2808b15c6 0x4b60bb81c31aea 0xdfc096804f0385 0x3243f2831d062e)) (q (w 0x6bc08583e5061a 0x13c14e8148809f 0x1ec0b9404f861a 0x9e01381948193) (w 0x187a085ca5b0829 0x1bc2096ca1305d6 0xc8a0a4c4cb099e 0x189c5dc419585d6))))) (q (q (q (q (w 0x34210ec5950c86 0x158a133cb230ac6 0x27cc1328b790436 0x24c42a7437f8522) (w 0x132e083892687cb 0x13229ac08b0829 0x143c29f404d8b9a 0x2d342d246198836)) (q (w 0x1a5607386648c4f 0x1e4356cced02e5 0x1c005810c8e1b 0x11c405e86e68e23) (w 0x11ec05886e68e83 0x289c12289ba8163 0x1d362e58bc488f7 0x5d23f0c6b9058d))) (q (q (w 0x13bc45648258246 0x22e63648c7a90e7 0x15021e5c3cb007d 0x1eca3c1c4230f06) (w 0x240428148c98302 0x2d6c4758ae0919b 0x249e0f185809217 0x140a4cac44d133d)) (q (w 0x155442a4997889a 0x26b614c87e49353 0x99a38dc71b0a05 0x12dc48882678b2a) (w 0x28f40bb84f109ba 0x10bc08d85f319c2 0x235450c899312ea 0x203432188569223)))) (q (q (q (w 0x240c37b8c5f0aaa 0x11344278c230b06 0x100c41c8a270bce 0x12dc08d850b12d2) (w 0x10bc26e882d09da 0x235450c899312ea 0x27c0d949699222 0x153427885ed0812)) (q (w 0x28644c98975085e 0x1a3c6cb409f91aa 0x63c2c185690e8a 0x20342aa84f10f8a) (w 0x215c53588390c8a 0x286408d89750b92 0x20b4611809f0b7e 0x213c46a899309ba))) (q (q (w 0x1f7440f84b712d2 0x48c47047459222 0x1f1448887dd031e 0x1374416881f09e2) (w 0x238625b88d51326 0x127438a86e306e1 0x9bc47085090886 0x20e43228745115e)) (q (w 0x16fc2e4885714d6 0x46c4278c23013e 0x63c26e882d096e 0x13c43e289110fba) (w 0x264c4ba8969103e 0x17cc13388d51432 0x264c26e8a190236 0x349c2e3409f91aa))))))) (q (q (q (q (q (q (w 0x16d411a8045031f 0x1c4c4ab8a9d0b5e 0x11443a1873d0e06 0x160c37b8569029a) (w 0x46c42b85550bce 0xf441f484b70baa 0xfec5138c23109e 0x28644ba842f013e)) (q (w 0x23544c984dd105a 0x20e40958a2c829b 0x289c427814d0c82 0x1f7404f83d107f6) (w 0x20b425b811b1222 0x264c4ba842f09ba 0x203204fc8d51432 0x4441d2414d98be))) (q (q (w 0x1c3c0aa88ff0946 0x1c8c38e86830cde 0x1f7462f8b0b1206 0x20e4226881f122a) (w 0x23544c98a190236 0x556321880c8223 0x142c2a781770222 0x17cc568884f072a)) (q (w 0x46c416809f0a92 0x99e46a89931432 0x15241338ad312f9 0x27c46a811b0be6) (w 0x2c52133c9931432 0x17cc2a4826715a6 0x286404f88d50236 0x295442b42679326)))) (q (q (q (w 0x167c4be8839089a 0x142c41689c70b06 0x17cc2a48ad1109e 0x286404f88d50236) (w 0x2b3a133c2671326 0x264c08d83718be6 0xe9650c88d5013e 0x1bfc38784070945)) (q (w 0x264c427839516b6 0xfee0398419105a 0xa4c203c25b0fc9 0x70c2e585e904de) (w 0xe342bf81c503ee 0x1da435888bf082a 0x28442a985f90ed6 0xfec509860d0c36))) (q (q (w 0x106404f89930236 0x28641338943086a 0x20e21fdc07311aa 0xfec22684518c82) (w 0x23544c98a190236 0x2fc24943fb905a 0x29fc16c83010c66 0x17cc2a280fd0ff2)) (q (w 0x250c04f89930236 0x16d607288d51432 0x44409081130f89 0x152c2858b15091e) (w 0x128c40680e50b6a 0x20e4226890b0c86 0x259c2b681c50c82 0xe545ad86ff0e1e))))) (q (q (q (q (w 0x16542d0884f007a 0x46c03983fb0b06 0x1064416809f1326 0x28641338943086a) (w 0x240427f403d91aa 0xc6404d41118dfa 0x1f9460581c3060e 0x17940888b5b1726)) (q (w 0x2b3c450880d0b06 0xf421d84190c86 0x213c4a1848d0a16 0x113404f85f315a2) (w 0x99c21a897d1072 0x264c50c811b105a 0x1b2462c409b91aa 0x46c07e84a30e2a))) (q (q (w 0x44646a89931432 0x228a089cc0b0385 0x2e4c20a87050d1e 0xc4418381130fca) (w 0x10ec20c81110ff2 0x152c0bb803d04ce 0x190c406809f0136 0x20b43208839089a)) (q (w 0x23544c98a190236 0x9bc5c988e88137 0x17e42f487e50ed6 0x16dc0e281f70226) (w 0x15fc306861b0aa6 0x213c2ca8a131422 0x113404d838d072a 0x46c01e86411072)))) (q (q (q (w 0x10ec416809f1326 0x28641338943086a 0x2c1c427403d91aa 0x264c50c838d072a) (w 0x5dc68d409b905a 0xe94189854b0f8a 0x15a434985830ff2 0x215c416809f0aaa)) (q (w 0x1bfc4b387050d1e 0xf42b1809b082a 0x2e4c4c9811b0be6 0x106446a8a190876) (w 0x11ac086411184ce 0x1fe40a283130602 0x15bc15982bf038a 0x1bfc3b289670bf6))) (q (q (w 0x155404d842f0dfa 0x120c3068acf10ae 0x20344a1809f0c72 0x213c08887e50c8a) (w 0x17cc01e856314fa 0x235413384350236 0x2c7a086ca191326 0x1cc0e182931686)) (q (w 0x19145e0810d082a 0x4443f2809b0832 0xf42b18a7d109e 0x186c21a811b0be6) (w 0x250c4c9809f0c72 0x43646a8a1904ce 0x20e42268a53172d 0x27c31c860d021a)))))) (q (q (q (q (q (w 0x155404d8419105a 0x17cc2b18a7d109e 0xf442b8267086a 0x23544c98a190236) (w 0x1d0c3818c6e821b 0x106408685830ad2 0x155404d843b0f56 0x17cc2b18a7d109e)) (q (w 0xf442b8267086a 0x23544c98a190236 0x2f7450f8646807b 0x2e4c3f2826b15e2) (w 0x1eac08d85f300e6 0x179422f845b0876 0x23544a184830c72 0x286404f8993007a))) (q (q (w 0xe640e482108137 0x12411a80bb05be 0x17fc2b4856b136a 0x140c59485af0bf2) (w 0x24044ab876512ce 0xf5c2aa86fd0dfe 0x43404d8412821b 0x213c20c85ab07ae)) (q (w 0x160c22d88390886 0x2b4c50a84830c72 0x28644a1811b0be6 0x27c4c9803d11aa) (w 0x286421d8bb28137 0xb0c4d1410d91aa 0xf445df8207067e 0x24041c883990a06)))) (q (q (q (w 0x4dc3438763119e 0x190c406810d1146 0x20e44f8809b10ae 0x2854221845b0906) (w 0x46c2f98ad3109e 0x10644c9809f007a 0x250c236843b0f56 0x26e0bb88d51432)) (q (w 0x43603d890d0191 0x12bc25580e5071a 0x17cc0bb809b025a 0x264c04f803d0236) (w 0x286421d87ab0832 0x2b4404a409b91aa 0x2b4c4a1809b1572 0x235408d85f3007a))) (q (q (w 0x25650c8993013e 0x2b4c04a8aed0a91 0x46c2f9809f007a 0xf646a8a191326) (w 0x1f9204ac2bf100d 0x278c3dc409b84da 0x44615f89d8813f 0x43208dc1831a35)) (q (w 0x2fac31c414581de 0x5161ca814484cf 0xe4609b871b1145 0x22fc2a484190825) (w 0x5c46c0868b0a16 0x113425143a587ae 0x2f2c12687fe87f7 0x11ae0398760849b))))) (q (q (q (q (w 0x105a241c7130945 0x126e38181750936 0x128a037c06f0825 0x13fe2818175081e) (w 0x9922b7c35f11a1 0x31022dac5e50ae6 0x26143c445c98636 0x2fcc58a89cc8bcf)) (q (w 0x1a0e01e88968c37 0x2b2349c5990bdd 0x38a37bc0690866 0x65431c40e3891e) (w 0x9a42ee8264832b 0x177606582d6891f 0x25c233bc6530ced 0x7dc56144ef89de))) (q (q (w 0x7de3218bb90ac6 0x1d22330c2dd0cc1 0x68c30d471583e6 0x179e1eb85e68c37) (w 0x5c40b980f90249 0x1c6e0d787ea824b 0x1c761b183610385 0x1dc239ec9171719)) (q (w 0x1d0e3f687f3089a 0x6a43ca8a770f8d 0x1b9a3a2c1770362 0x286c05c846f008e) (w 0x543908d331616 0x277444b866d02e2 0x287444283b30252 0x12e425e86f08767)))) (q (q (q (w 0x1b6c3b989c28e93 0x1dae32887828ed3 0xe040fec1fd1a91 0x1e0e1ca89ec8ee3) (w 0x7da450c43512f9 0x137456f41f78c7e 0xf5c52248af93fe 0x23563d288511a1e)) (q (w 0x1f5a3bdc17d0ef5 0x249401148e182fa 0x240e1378a3e91d3 0x244a485c3ef0c25) (w 0xf43c2490d96a2 0x1f3e3e788109223 0x245640e817d0fb5 0x245e41a8137100d))) (q (q (w 0x26ca4b4cd651025 0x222c5f249718492 0x264e15f89f4930b 0x6ea4dac299165d) (w 0xd2c32f49c58696 0x226c0b58cbb0676 0xf4324866f019e 0xf451f49d986da)) (q (w 0x258c21e49e386da 0xfde02b83f6887b 0x2112491c0791245 0x219449849ed96d2) (w 0x49c48c82649263 0xf45af49f18596 0x246e48d883a942b 0x2c5451e81a71a01)))))))) (q (q (q (q (q (q (q (w 0xfee1ca83fa9433 0x207a513c7131871 0x20fa515c85b04fe 0x1ee2516cd0f16c2) (w 0x255c5944a3f81de 0x24cc2dd885a94a7 0xa443f245bb8f12 0x28cc27583229267)) (q (w 0xc8e0de81c1158e 0x1052275ccad08f5 0x1ec3ca4a55884e 0x1c5a88b8094b7) (w 0x8a533c1e316f2 0x4a434c4a6b806e 0x20b403c8c768d33 0x217c3d587c51072))) (q (q (w 0x168e2d18b9094ef 0x17ba547c4bf0a79 0x1ec3d44a9d8b42 0x2b0613f8d5a956b) (w 0xabc3e5817b0f31 0x2b561c48ad4855f 0xcb2027c04f0079 0x2e7c01e432d8012)) (q (w 0x2bb63288b8895c3 0x14c2030c64d00c1 0x193c6844531870a 0xae61c382b88c9f) (w 0x1af2487c655121d 0x6040a246bd8406 0x19ae329866a828b 0xdd204ec0ef0139)))) (q (q (q (w 0xe1c21e46538ca6 0x176632a85d8887b 0x92a070c64d01c1 0x63401a424b8f9a) (w 0x63632685ba806b 0x2efc2f485730b79 0x9942e58b1f00ae 0xdda02bc2930436)) (q (w 0x24921bbc36d007a 0x188c03045bb95c2 0x195661f803c80c3 0x206a1dec64b0779) (w 0x5e404e464b807a 0x19463288c9a813b 0x343221ec3890879 0x188c12547cd807a))) (q (q (w 0x26ec19189388497 0x3f438f4323978a 0x206e1378cb08e3f 0x152a301c6030955) (w 0x4a44d349398352 0x2bc60bb808b1a9a 0x153c1e4837b0be1 0x1f941a4897115e2)) (q (w 0xdee011892514d6 0x217253aca751249 0x1040e4863d0586 0xb0e31e885c8393) (w 0x8b42df8bd70aaa 0x1f9429085230392 0x9740e1880d10ae 0x255c46d8303067e))))) (q (q (q (q (w 0x1a1c345826f119e 0xd446a686990252 0x2bc404587ab06a6 0xdec53a81770362) (w 0x1f94184880d03d6 0x213c45085230fba 0x148428f838b1786 0x19145358023124a)) (q (w 0xe5431a8da48393 0x2d34322882b1016 0x9943e181c505fa 0x213460f823f035e) (w 0x2f0c54c88c50b06 0x25f44988b910b46 0x1484291851f0fb6 0x8c49281c9053a))) (q (q (w 0xbf45c7422d94d6 0x5dc0d78bc704ca 0x23144568c1f047e 0x2e442d18bc31532) (w 0xa74116897d1262 0x2494290851f0392 0x2f1a0e4ca6b0046 0x8b60bb81af0362)) (q (w 0x1bb20e4c6410391 0x299c3ee87e503d6 0x1f144c581c310d2 0x284427483490bca) (w 0x2adc2a68a75105a 0x191440681c91572 0x18f42b188871786 0x29ac01189250c82)))) (q (q (q (w 0x1f942fa8bd68607 0x20b4533862f14d2 0x16fc2e6858312e6 0x203415185ed0bde) (w 0x241a1a8c07b096e 0x30d21a9c26f114a 0x1a244ab887706a2 0x1eac03d8d4d0d0e)) (q (w 0x6c42a387c50fba 0xc0c0bb81af0352 0x217c42b8645101a 0x21743208563110e) (w 0x29ac01189250c7a 0x1f940f5825c8607 0xe342c081c503c6 0x4a4345876311b6))) (q (q (w 0x1f743d5807b1a9a 0x24e420c843b02ee 0x158c18185490a96 0x1914320863d101a) (w 0x29ac01189250392 0xe1c537822c8607 0x1f121a8cbc90a96 0x20b42748419028a)) (q (w 0x51655c8ab70a9a 0x5141bdc43b0f55 0xd4c5c841458a9a 0x136c2d384d50baa) (w 0x1a2c46d8309045a 0x6a43ee812902e2 0x1eac03d8177101a 0x213c1a881450362)))))) (q (q (q (q (q (w 0x217c0e489250606 0x215a1a9ca6b0046 0x136c2d3835315aa 0x514116830912e6) (w 0x217c1818351109e 0x29ac01181c9124a 0x25546bb41458c8a 0x20e453b885710ba)) (q (w 0xd1c40541c992ae 0xbe46308053045a 0x1cc014809103c6 0x1a8c3f2826904ca) (w 0x6c40d48177028a 0x2364116402994d6 0x1a1c0e4885f0fca 0x51411f82490052))) (q (q (w 0x29ac0d881af02ee 0xa601189250546 0x1ec0778ae302d9 0x1f743d5882d10ae) (w 0x6bc0bb88390f8a 0xa8c01481b10352 0x5145358023124a 0x14e62989728053)) (q (w 0x1d6402983f30051 0x144c2a384210dd6 0x36041d28a450a2a 0x215c095807b07ae) (w 0x51441c87dd0f56 0x29ac0d881a902ee 0x2494151822f0baa 0x27441640298046)))) (q (q (q (w 0x14e42f87c50fba 0x1cc0458a230fc9 0x1eac3128034813b 0x39442f87c50fba) (w 0x154c2b985f905b2 0xf4c3b2867b0b7a 0xe44343868907a2 0x110c3f2880d19fa)) (q (w 0x342498057043e 0x250c23684cb01be 0x151404e80531596 0x18742f686430a8e) (w 0x172c5c285e910ba 0x8bc15180290c76 0x6a40d781770382 0x20e44928a6b0362))) (q (q (w 0x30d2014c1450046 0xa601480358612 0x5ca02bc06f0131 0x1be257868f01ca) (w 0x29ca04cc0ef0f6d 0x1eac64389250ec2 0xa4045807b0fca 0x2c7c3f2409d80e6)) (q (w 0xa3c3b0838081bf 0x8e04e802282db 0x27612382490409 0x7261518af70701) (w 0x215c0f583d70989 0x2dbc28042058fba 0x15c42558052843f 0x317c10f83d10b7a))))) (q (q (q (q (w 0x8f4185863b10ba 0x1204285880d1072 0x14cc2a1892b142e 0x29e40e48419085e) (w 0x29ac0a2802310d2 0xc2415183810492 0x33bc3f2422d8052 0x21a4285822d040a)) (q (w 0xe04124823d0692 0x20340a288390546 0xe02102c02914f2 0x8b601482a3184a) (w 0x217a029c0531071 0x21742c185f70c5e 0x82c42b863b142e 0x21dc19e833b0a06))) (q (q (w 0x1bf437f866f1202 0xd2401184130e0a 0x72420c82a30702 0x8142a584b71072) (w 0x317c11687e514d6 0xa44348a79101a 0x14c42e422d828a 0xf5c42b8ab90c76)) (q (w 0x8c41c8205045a 0x51401488690616 0x8e474803514d6 0x1282014c1d90fc9) (w 0x1f46118ccd11d6 0xd63d5882d109e 0x2d6c416405390b6 0x8164df8056828b)))) (q (q (q (w 0x8b642b83d71071 0x2002011c30d0045 0x1ff43dc430391be 0x3b43f643099ad6) (w 0x268441c430b8f6e 0xd4603187d8861b 0x20320adc15b02b9 0xe42b88390006)) (q (w 0x5760f481f50969 0x7a659381ff165d 0x20d20facd150fc9 0x86c24741ff91aa) (w 0xe1e076868086a7 0xe46004800b0121 0xe9642d822d13d9 0xfce0bb815f0a75))) (q (q (w 0xeca25aca9b1039 0x22c58043b38a22 0x1e6462e87fa898b 0x216a26dc03d1022) (w 0xa6448c44e98ed2 0x145618a87368a27 0x2a4053819f0781 0xbdc35f84a28153)) (q (w 0x17fc15988ee8a3f 0x15862f985530ac2 0x15ce19f82bf10b9 0x2c122d1c0fd0fe1) (w 0x1e7a2fac48710ca 0x4f43e888130322 0x6460398416827b 0x201a30ec08702e5))))))) (q (q (q (q (q (q (w 0xa6454e46258846 0x18d62c18cf28c5f 0x127c24e83950b45 0x338421b8a18893b) (w 0x2eec21d843c886f 0x10f651e8c0112e6 0x2b422d1c05d0c8d 0x231a2fac5950bea)) (q (w 0x1fca34cc07d0502 0x1fd43e387951a9e 0x1afe17481208d47 0x1cf2375c17d06f1) (w 0x126a376c03d0efa 0x28a43ca449b8cda 0x277444b80fd0cda 0x1bfe59787e48dfb))) (q (q (w 0x1cf6344866918b1 0x1d6640881870f39 0x212a3b1c8290fd9 0xf44b287a5030e) (w 0x346c3d947699032 0x1f4601e83748efb 0x2444341849b1199 0x20c224dc08b07ae)) (q (w 0x20dc419882100ca 0x1dd425e85168fb7 0x306444447fd8a7e 0x17cc5694829910a) (w 0x2f141ff89ba9057 0x117426c84ae90cb 0x21a64438bf889b3 0x21de40285551005)))) (q (q (q (w 0x22223f9cba70fe5 0xedc05848c7897e 0x164e3a58592919b 0x25f210ac6a50429) (w 0x16146a546a589de 0x20640c387a491ab 0x1e6430d88c891b3 0x61c30d878e9193)) (q (w 0x9aa464c8c90306 0x66444448df984e 0x80c6224199884a 0x27c41148e98602) (w 0x27e3cf882f1082 0x30423cfc1830f85 0x18c4cc47c38012 0x11c422b48238f8a))) (q (q (w 0x85c14982649083 0x6fc4b748eb83c2 0x2d440f28c92920f 0x15ec1018c2c9233) (w 0x446226811092ab 0x25be20c89ff1459 0xe2c1dd86031521 0x284c1c58a97145e)) (q (w 0x16544328ac91466 0x268626e854e8c07 0x27da2d0c5a115e5 0x13744a1843508ba) (w 0x1d763ae89f6886b 0x18e20cac4a70329 0x129e2a58ba3091a 0x23ca2e4c5c90701))))) (q (q (q (q (w 0x25da479c98b14f2 0x32624f6c265038a 0x1de0b9816f00ee 0x350a21ec1a70879) (w 0x9943f24a238406 0x28f658b8cdc945f 0x1c32533c18714e1 0x238c5734a6981da)) (q (w 0x26744ba48e381da 0xc5c3b849758a96 0x29ae1af8d88933b 0x29be5f9897d1399) (w 0x332c2908cdf12f9 0x143420f86f094e7 0x18640a488851112 0x153253ac8970e62))) (q (q (w 0x2e428143e587ca 0x225c390813113ba 0x277419982f294ef 0xcce32486c901da) (w 0x13fa54bc25f1275 0x23ba227c44f01ee 0x1a540a444ff85c6 0x2a762ca8ca08d2b)) (q (w 0x182565c1e315b9 0x31ea569c1e103c6 0xfdc2de4ad5838a 0x165464889ba87ef) (w 0x27746618a5695bb 0x26c2571c36d007a 0x148c2a549b1835e 0xfe64f983f895cf)))) (q (q (q (w 0x3224f9c023103d 0x4dc0ba4af18302 0x2bde369836895e7 0x1b9415d844b0bfd) (w 0x184c3aa87570cae 0x8e40f985d70b8e 0x95c1d880470032 0x19243588a0f04ba)) (q (w 0x1e143b287891116 0x662aa8cf707de 0x24ea11cc63f10b9 0xaee011829d0656) (w 0x1d72225c27d0f1d 0x11762a48bc908ba 0x175e02e886112f9 0x322309c1e317d9))) (q (q (w 0xe4a085c07b0216 0x2ea420846e587fa 0x1e0c25184bd0a72 0x225c3898703072a) (w 0x2ee05d85fe8823 0x14e6286850f11f1 0x21723abc18b0f71 0x3cc3fa47b98c76)) (q (w 0x19342a048618f7e 0x1edc26388368c9b 0x2c1625084a3089a 0x14d2583c00716f1) (w 0x2b32585c68b117e 0x17455c4acd889a 0x71c07489469637 0x19fc12d80330002)))))) (q (q (q (q (q (w 0x1f74391807d0d62 0xf401187f90fb2 0xd1c0918857041a 0x19543d582db05c6) (w 0x9bc15482ad0386 0x1484201850b0bda 0x250c55c83e90a56 0x13544928a7912e6)) (q (w 0xf426e84df0f8a 0x271a000c4b7040e 0xc5427a80e98792 0xf262a18487007a) (w 0x29e41e486bd0385 0xf262a1803d124a 0x14a201cbfb0079 0x8c3fc882d01e6))) (q (q (w 0x8c0fb4053807a 0xf24127803d0c6e 0x53c33c44d58002 0x28dc3ee803305ea) (w 0x1fd43df87a510c2 0x14ac201803d0046 0x12dc42b820d07d2 0x41e484f1105a)) (q (w 0x121c1c5803d054e 0xce00083c909da 0x70c3e28c8b00a5 0x12dc26a80330baa) (w 0xf2401e831d09e2 0x17c42dd40338002 0xcc1c0835d12e2 0xf242a1803d0c6e)))) (q (q (q (w 0xf41e483170002 0x185c42740338002 0x17943d581f70ff2 0x15342dd84190876) (w 0x8c0e0898b04de 0x24f2029c24f007a 0x29e40e1814f8552 0x70a153c03d124a)) (q (w 0xd21e4c03d14f2 0xf4011882d1a2e 0x70c64581f710b6 0x13c431b831d0792) (w 0x14c25b824f054e 0x8c000882d0066 0x53c01e4001807a 0x20e4566885c8067))) (q (q (w 0x1064450863f00fa 0x2a542a7850b0f56 0x29e40e1865500a6 0x29e442b8033007a) (w 0x1d72019c001007a 0x70c4c585e503ee 0xd601e8a790046 0x120401a888715bd)) (q (w 0x153c2a588c51286 0x93c01e8033105a 0x322c2dd40338002 0xff4492803d0726) (w 0xadc4a340358a9e 0x71c0e680538582 0x1fe20a7c2f505e6 0xe4e01e81cd8046))))) (q (q (q (q (w 0xcc31f80350a95 0x2e7a000c1eb0002 0x291c01b803d14f2 0x8e2000c00103d6) (w 0x3b43e24033829e 0x7ac0198856806b 0x6bc3e240338cd2 0xf2601e8037029f)) (q (w 0x5dc01986891805 0xc7c3e240338002 0xff601b803d07d3 0xe4c01980ed029e) (w 0x335a000c03d0002 0x310401e40338e8e 0x121e17181c28807 0x135601e82a30552))) (q (q (w 0x1eac38680ed0ff1 0x8c0bb804f0792 0xd417944f5807a 0x1e412c86ab0cd2) (w 0x16ec15087ab0a43 0xc7c1c9826f0566 0x1354492803d0002 0xa0458087be89ab)) (q (w 0x1fe2290c52100f2 0x1eac1e480791602 0xf40d881770046 0xe4c29087aa8a57) (w 0x6bc0d8852b009e 0xe4a290c177007a 0xdc18f87c5098a 0xf41c081770a42)))) (q (q (q (w 0x131626a82b30002 0xa06356828110b5 0x6bc0d887ab006a 0x13561c9803d02ee) (w 0xa063d5817b0501 0x32e45dd84f112c1 0x6ac0a68d0a8a87 0x249401e81b1086e)) (q (w 0x2cb43ee45f18726 0x1eac03c8281063a 0xc7c41687eb0be2 0x30c065863d1356) (w 0x24941a082d305aa 0xacc000803d0046 0xb52061c4c505ca 0x8c01585f30682))) (q (q (w 0x30c26282e5007a 0xe343038b448197 0x24ac2f684190a6a 0x2419c86cf117e) (w 0x92416982d5101a 0xf401181c306ba 0xd241598001049e 0x32c06184c505ca)) (q (w 0x32c51184c48197 0x9041df40cb8186 0x1314172803d0196 0x1b4c42740c38186) (w 0xcbc4a8836b039e 0x32e1c980370692 0x213c36180ed07f9 0x401e8403110e))))))))) (q (q (q (q (q (q (q (q (w 0x30c1c984c50566 0x213c44381c28503 0x254406581cf06ce 0x22c1c98281101a) (w 0xb941a482b3007a 0x291c0618857098a 0x19a45a540c38186 0x73c15f83390d9a)) (q (w 0xe2c65584a08197 0x7142bf89a5071a 0x1d3c364870f18f6 0x16c441687eb0ea6) (w 0x21942df8603063e 0x17a42f785530ac6 0x1654314831710d2 0xc22140c03d0046))) (q (q (w 0x22c34081771102 0xa0442781cf007a 0x93c0008857006e 0xa061c987c501da) (w 0xb5609489a718f9 0xf401b831f0501 0x262c5ef81c28503 0xf40d7831b063e)) (q (w 0x24f2172c5650502 0xf401183290656 0xac06587f88673 0xa0400080230672) (w 0x32e173803d0692 0xe1a172c2e5101a 0xe4c3d581cf00f2 0xce60bb804f0792)))) (q (q (q (w 0x1aac334803505e9 0x73c18d807d04ba 0xd741c986550f56 0xb96000803d05ca) (w 0xd7432a8887109d 0x18a44274387807a 0x8c01585f30ac6 0x93c14082e5007a)) (q (w 0x4a40768cb68057 0x6a41e487dd00f2 0x104a1dfc393007a 0xf5c19e807d1302) (w 0x72441c8c5f0832 0x262c3b681c314de 0x20341df803d0046 0x213c4438857165a))) (q (q (w 0xb941c3802b0f56 0xd241408001007a 0xc6c065884e8057 0xd9c45e81c3110e) (w 0xac0d8898b06da 0xdaa065c03d0502 0x70a153c1bd054e 0xa9e01e82a70392)) (q (w 0xc7c18e809d0385 0x6c44c580cb054e 0xa04015843b007a 0x6c419c884e8057) (w 0x401e88870702 0x215a04ec02b0502 0x440682bf0d2e 0x25c29a40cb8726))))) (q (q (q (q (w 0x12dc2c08117071a 0x32c31f8a070ac6 0x9e413985bf0ba2 0x434081c5109e) (w 0x1a2433d868712ae 0x3b40b9868b117e 0x64a04bc0790726 0x242c06541938c7e)) (q (w 0x434209838d0326 0x22fc04b85ed0832 0x714343868b12ae 0x1e4076868102e6) (w 0x9e4290884f05b6 0xce41c9832904e6 0xf2427a832b0f56 0x5dc0d781b1009e))) (q (q (w 0x401e80230702 0x27401582810baa 0x13e58d882c8057 0xe3411480071689) (w 0xf5c0918417068e 0x1c0c01e8023161e 0x96435486af1202 0x17942a6850b00fa)) (q (w 0x215c3d5802303ee 0x4156826f09ea 0x20e431f85630502 0xa8c15486550c8a) (w 0x30c127803d0056 0x155452986a8812f 0x20e404b884f112a 0x431f864510ba)))) (q (q (q (w 0x215c1c9802b04de 0xe54027885c812f 0xf5c59484170aaa 0x10640a2404f89f2) (w 0x153a04ec54d1572 0x274450897d01d2 0x1c0c03e804f1072 0x225435486af12ae)) (q (w 0xa0413784f5109e 0xab43d583930002 0x13e42b803d0056 0x2c5441c8c5f161d) (w 0x5d204ec50b12fa 0x30e1c9813701fa 0x179431e85631585 0x20b406188390a9a))) (q (q (w 0x2404336809d1572 0x1f412c86a90d5e 0x13d4154824f0046 0xab43d5800104de) (w 0x203442b803d0056 0xa040278bc3012e 0xe040d783288057 0x2a52027c03d0046)) (q (w 0xe4a04bc03d0362 0x4a4455409d9aae 0x2e4c00084d48187 0xf40158a470362) (w 0x1f1416a880c8197 0xd241b3835d0fba 0xc7418f83810386 0x2494000803d1316)))))) (q (q (q (q (q (w 0x32e065802b0726 0x3a601e82a10b75 0x1eac1f4818114d1 0xf4065826f01d2) (w 0xac1c989250002 0xe54226851e8003 0x12dc253402b81e6 0x340c1f184a10b06)) (q (w 0x1b1c665888b0e26 0xe5401582f70d8a 0x18ec42e8641039e 0x8c41680f30002) (w 0x217415f884f007a 0x8c3fc80010c76 0x4321880d007a 0x2c8c5688cca8057))) (q (q (w 0x32e000863b0b2a 0x2b642a5402b8056 0x32c01584dd118a 0x3542015c0010c82) (w 0x8f4123857107ee 0xa8424083810956 0x1694372838b12f2 0x2b3c2e983c30b76)) (q (w 0x152c4c6854f063a 0xcea065c03d09ba 0xe04467834918be 0x2c5417982a10d82) (w 0x153c1e184410b76 0xafc01e854b131a 0xe4a074c85d0726 0x20e407484b70222)))) (q (q (q (w 0x2034065882d013a 0x190431d885d0056 0xae3e280010c86 0x217404ecc591019) (w 0x19a4076863b0c86 0x2e4c07681730d12 0xf40d881770002 0xae1c987c50056)) (q (w 0x32e01e80230651 0x1eac07681811245 0x262c1378925055a 0xac1c987c5007a) (w 0x51646e817281d3 0x1eac03c819381da 0x1f1407481770362 0x1f72074c03d0726))) (q (q (w 0x2c5462f82bf11c6 0x18ec4af880d10ba 0xe4c00086430c82 0xafc0aa42298f8a) (w 0x40c08b0102ab 0x25c3d587c50726 0x25e000863b10ba 0x12dc079811108a1)) (q (w 0xe4c55c854b105a 0xf41568ca28223 0x14ac114811084e7 0x25c1ad880d057e) (w 0x18ec42e87c5038a 0xac1c981cf109e 0x1eac03e8001007a 0x10ec1f2409784e6))))) (q (q (q (q (w 0x5540004111855a 0x429587b90726 0x17842f183e482ab 0xf40118ac28453) (w 0x25c0aa82290b6e 0x73c4278001049e 0x249401580e90726 0xf401183290056)) (q (w 0x2acc42740978056 0x2a32074c7c50726 0x106420a838d1486 0xaa407486930b32) (w 0x22fc04b803d124a 0xe4c07681730d16 0xf92074c02b0f8a 0x55601e843b0362))) (q (q (w 0x1f140c0807901d1 0xf415481550f56 0xae0158925012e 0xac01e81af1399) (w 0x29e44e44079924a 0xf204bc03d035e 0x26dc0e1802b062a 0x20b2074c925007a)) (q (w 0x15c43b384ab1a82 0x23fc2de86cd0aa6 0xf440278349047a 0x317c03e821f10ba) (w 0x250c58a863b0902 0x17a454c89310832 0x3a40e082a30bda 0x29bc41c80790a16)))) (q (q (q (w 0x9cc3d58393035e 0x26dc04b880d0002 0x1e60158925007a 0x8a418d85b71585) (w 0xf40d7824f0046 0x4015892500f2 0xc6c4e4803c80f3 0x2fcc2d38a17007a)) (q (w 0x249418d8079035e 0xac18f803d0056 0x2614362402b807a 0xf41518a8080f3) (w 0x25e0458af280fb 0x18ec42e80791695 0x213c0e78643101a 0xa8c5e2807d0b06))) (q (q (w 0x2b8400083930b96 0x39404b4079807a 0x20b432088390966 0x19b42b6838d00f2) (w 0x2d2c36286c71116 0x190c31d880d10ba 0x160c42781cf0c6e 0xa8c2e5807d178a)) (q (w 0x401e839315c2 0xac01b802b148e 0x137457d882c8003 0x1ec666402b896e) (w 0x2df42dc85e880f3 0x249414e82031782 0x1f601e80010fca 0x3a61c088f31a85))))))) (q (q (q (q (q (q (w 0x249418d86430575 0xf403e80010fca 0x262c065407d8406 0x43f28925053a) (w 0x13a065c07d007a 0xa7401b81c30492 0xf400087e5124a 0x71417a415580fa)) (q (w 0x249414e8265043f 0x1a2433480010fca 0x6c43d5807b02e6 0xe4c01b8035007a) (w 0x1f72114c0cb02ee 0x1ec0d48cb70252 0xd401e81b10f56 0x9260658393006e))) (q (q (w 0x71413285b91835 0x5cc344866905ea 0xd40d887ab00f6 0x32c0bb8393006e) (w 0x43f28925053a 0x154c5a84273807a 0x88c60f88570b62 0x2fb4103809104e6)) (q (w 0xbd40e2826504d6 0xa742df81550382 0x1f400087e5124a 0x1a24334868712ae) (w 0x6c43d5807b02e6 0xe4c01b8035007a 0x23e2139c0cb02ee 0x116c32b882d071e)))) (q (q (q (w 0x124c41c82c1003e 0xf6c1ea8b0105ea 0x217417582e91732 0x88c31f81c310ae) (w 0x1a2433487c5042e 0x104c2a2854700fa 0x1ec0b9868b117e 0x1064086894308da)) (q (w 0x249414e82730bda 0x6c43d580010fca 0xe4c01b8035007a 0x8aa13cc0cb02ee) (w 0x71442e8bed16f6 0x13c0e082f518b2 0x9e440682490692 0x5cc3448669040e))) (q (q (w 0xe3403e892b00f6 0x9cc2f68419021a 0x43f28925053a 0xd401e81b10f56) (w 0x32c0bb8393006e 0x1cbc2a5404f8452 0x1b7c16982bf10ba 0x250c0e289c10722)) (q (w 0x4dc13285b5085e 0x2cd40b681c91946 0x55441c823d142e 0x29bc40683490386) (w 0x6bc2e483811316 0xe4c01b8023009e 0x1f94492803d053a 0x123a01bc07d0002))))) (q (q (q (q (w 0x64c3e2404f8da6 0x71401b8177063e 0xa74134807304ca 0xe4c01e80010fca) (w 0xc740278ae080fb 0xdc011807d0702 0x43f2803d053a 0x203409489ec809f)) (q (w 0x15dc1ae87dd0356 0xe0418f85bb006a 0xdc01e80010fca 0x51203ec04f0726) (w 0x7140bb826900e6 0x1f41c981af006a 0x1f94132804f148e 0x16ea03ec03d0002))) (q (q (w 0x1f94027807d051e 0x16ea027c03d0002 0xd9203ec04f047a 0x13c10382bf0186) (w 0x1eac31e842c8187 0x216c061885d0362 0xe4c18f80350f8a 0x6a43ee821b10ae)) (q (w 0xf401b807d133a 0x16ec10b880d148e 0x1f600087e5009e 0x30e0e581d3019d) (w 0xdc1c0823d173d 0x1f9401e829d009e 0x110c69840cb8002 0x30c31e860b1072)))) (q (q (q (w 0x240442e833f0566 0x25dc343873d119e 0x8bc0bb820702de 0x18cc42b8217101a) (w 0x2f142af884f0bd2 0x3b410d829d047e 0x1f94027831f0f8a 0x32c1c9803d0002)) (q (w 0x2e02061c03700fa 0x222c0398a0f038a 0x316415f86c51602 0x85c406821902ee) (w 0x17a42c1821b10ae 0xa7411f8bc5109e 0x13c18f87c501da 0xe4c01e80010fca))) (q (q (w 0x20e201ec0370196 0x30c09b803d0586 0x43f28217101a 0xda000c07d009e) (w 0x1e0c000c00115c2 0xf62138698806f 0x442a8a39106d 0x10642138a58809f)) (q (w 0x215441b804f0bce 0x186c01a404f8002 0x5642028b2a80fb 0x70409d836101b2) (w 0x227c47087808187 0x32e00088071032 0x202415781771491 0x11ec27b81c281b3)))))) (q (q (q (q (q (w 0x51610185a8821b 0xc220aac00113a5 0x64e0bb89690aee 0x70a0d5c7570f65) (w 0x1f920e4c291052e 0x41b941d3811a 0x86600088928407 0x225a10dc6a30fd9)) (q (w 0x44f042298002 0x61c0c1878e845f 0x9ce49387e48493 0x1eac0318a67103d) (w 0x453842798002 0xa4600088c08503 0xa8e09a83d90a05 0x104a153c131089d))) (q (q (w 0xa4c61e42bb94c6 0xb56230885c85a7 0x158a172c55d10b9 0x180442e43398be6) (w 0xd6e0008378867b 0x11a216bc5f305ad 0x42a043658be6 0xdce000853c86cf)) (q (w 0x18aa1bcc0010c61 0x119442e43878002 0xe4e00085da871f 0x191a1dfc0010a7d) (w 0xb4442e43c98be6 0xdd6000837485a3 0x24ba1ecc0010bbd 0x443a43e38002)))) (q (q (q (w 0xff6000894887ef 0x2212201c5f312f5 0x437744058002 0x10be000889a885b) (w 0x27ba227c00113a1 0x28cc42e44518002 0x1196527885c88c3 0x19c2234c0010e55)) (q (w 0x4316446d8002 0x129e00086488943 0x1e12262c0010f0d 0x43c444d58002) (w 0x13de000878c89eb 0x277228fc00113e9 0x17cc56845218002 0x14f62f98abc8a57))) (q (q (w 0x2aea1e1c5f30785 0x17cc606453f8be6 0x1576000878a8a83 0x235a2afc001162d) (w 0x17cc16c45638be6 0x15c6000888885b3 0x2b5a2d2c0011119 0x45ae45a78002)) (q (w 0x16d643d885c8b53 0x1b2a2dbc0011439 0x464045bb8002 0x172600089da8b7b) (w 0x1e022e5c00112b9 0x412b45d38002 0x125e000849684af 0x239a2edc0011269))))) (q (q (q (q (w 0x45af45df8002 0x18060008d328be3 0x21ba303c0010efd 0x4668460b8002) (w 0x18ae0008d788c2f 0x344a316c001111d 0x17cc32546318002 0xae615c885c8c67)) (q (w 0x146231dc0011105 0x17cc01345198002 0x18f62f98a7e804f 0x217223fc5f308fd) (w 0x40cb405d80ba 0x18fe000899e832f 0x17aa304c0010c11 0x43e045eb8be6))) (q (q (w 0x4b62f9812c8c8f 0x212a30cc0010c31 0x44ca46498002 0xdfe2f9837e8c97) (w 0x1dea30fc5f30c3d 0x44c946558002 0x19ee000868c8ce3 0x179a340c00119ed)) (q (w 0x41d945e78002 0x1a1e00087328767 0x33aa344c001151d 0xc8c42e468b8002) (w 0x13ae275885c8647 0x812346c5f315f1 0x441442058002 0x1a5e00086fc8d27)))) (q (q (q (w 0x1baa34cc5f30dd9 0x452b46a38002 0x1aae0008d288d53 0x316a2b9c5f30ae5) (w 0x43fe46ad8002 0x1b0600089028d5f 0x34aa2fac5f30be9 0x17cc04f46c38002)) (q (w 0x14be000852e813f 0x2172362c00114e9 0x17cc3e14435886a 0x1b36656885c8d97) (w 0x28f226cc4d910b9 0x17cc2ee46cf8002 0x180e301885c8bbb 0xcca0ccc0010331))) (q (q (w 0x453b43338002 0x1bae00088c68dbf 0x217200cc0010031 0x439f445d88ba) (w 0x175e2eb885c8ddb 0x10422f9c5f30dc9 0x44df44118002 0x436086885c8003)) (q (w 0x333a203c793080d 0x227c40346a58d4a 0x1bbe0cf891c8dcb 0x204237eca6d06c9) (w 0x3a2386c815023a 0x35cc42240e9853a 0x1cae48084d48e47 0x325a397c2bf085d)))))))) (q (q (q (q (q (q (w 0x16c2399c4f50aaa 0x13d43a885e718ce 0x1cfe2aa884e8e7b 0x16fc27a87510b62) (w 0x1d1e2dc8857040e 0x35d42f183071afd 0x78c45d81df04d6 0x8fc11380550672)) (q (w 0x16e442b474f8b72 0x2d5412f8a9c8ea7 0x1dee54b857a8eaf 0xafc3bfcc8f094d) (w 0x2fb40e2880d0ff2 0x173c3a7877b0bc6 0x8fc11387470672 0x3f417b42278b72))) (q (q (w 0x15223bdc2bf0e9f 0xfcc202478189be 0xfcc3e64783896e 0x1e0c257878581ca) (w 0xc9a3c1cbb118d2 0x1e061b287830f02 0x12dc316804f0f51 0x5dc3158c690a92)) (q (w 0x58406d80a90116 0x1cc4322878102be 0x13d43a885b30452 0x18b442f404f8fca) (w 0x18ac6348549096e 0xc540bb83c1014e 0x1d442d9804f0702 0x35d411484f50e62)))) (q (q (q (w 0x2de42c185990bc6 0x18a40ae8b450af6 0x1d1c19c82070b7e 0x16400580070ea6) (w 0xd0c322805500a2 0xffc1c489b30442 0x16e411385cf0ba2 0x71412b404f847e)) (q (w 0x29c13785e31772 0x14410381b30fca 0x2adc011822100aa 0x26cc1ff85490796) (w 0x1d1c19c804f13ce 0x17441c480070b9e 0xc142dc823f044e 0xce402789e71aea))) (q (q (w 0x8fc2dc85cf0e8e 0x279c1828d748153 0x173c3a38339009e 0x27a0aec23f0b72) (w 0x29c1f987e50d26 0x8c5088be10bc6 0x27e19c89e7007e 0x191404f8785021d)) (q (w 0x164054815d0046 0x26cc1a1805500a2 0x19141c4836507fe 0x279c6ba83070016) (w 0x173c2e88385009e 0x1c1138221047e 0x1562dc83390e8e 0x35d402a82e902c1))))) (q (q (q (q (w 0x26cc2e7804f13ce 0x16402882270686 0x1d1c2dc8339047e 0x1c845d8830c809f) (w 0x191411640518452 0x16fc27a87510b66 0x13c1158753040e 0x215a027c23f0b72)) (q (w 0x16e410385bf0bce 0x13e02782c31072 0x283a02ac1af0069 0x1c4c114409f8b0a) (w 0x2a62158428814f 0x205440b8d4b0fd1 0x5760bf87d4821f 0x5d2113c2bf0d55))) (q (q (w 0x296c356422b810e 0xc360538afa847f 0xc921b4c24106d1 0x1a3c253432585ce) (w 0xf2e045868a8783 0x1721f9c1a7194d 0x68c34843ff8a46 0x166644584f48853)) (q (w 0x16e60de8217091d 0xe1e1c386dd06e9 0xbc22e8c9d51a71 0x1fb20eac2f303aa) (w 0x229a2f1c7e70d5a 0x19c05645158a2a 0xdbc5a745e7854a 0x159c2bf88148dbb)))) (q (q (q (w 0x1c0c2c1840714aa 0x129c11482190d62 0x109c3ef85d512ca 0x11e42d342198f32) (w 0xe3452a4407888e 0x11e63b384c4888f 0x70a2b3c4b70619 0xa641498a1305d6)) (q (w 0x29f4068882a8533 0x3c6078881e81a3 0x1f922bfc05d0a95 0x42436545a78be2) (w 0x2a605485b68213 0x2b9a365c35f0701 0x3944124747834e 0x19dc3fd475380e6))) (q (q (w 0x120c1144781900e 0x1e0e03185208907 0x1f923c2c36500b9 0x39434547878796) (w 0x1e2e52683788f13 0x1bde0d282ad0ded 0x149e1c485270f09 0x5623c6c1a91319)) (q (w 0x2c5455b415981b6 0x70a1c2c389070a 0x11623c9c98b1782 0x120c23780bd1482) (w 0x10c0438395006e 0x45a05ec3e30a42 0x11661f88115119a 0x1e4a15dc2bb0829)))))) (q (q (q (q (q (w 0x206c0b9446f8aee 0x1e4e371868f06b6 0x5c2233c4a508cd 0x3122252c081026a) (w 0x4c454947a581ce 0x12943d2816f07c6 0x204c3d988ed0d8a 0xce23d4c4a70d1e)) (q (w 0x27fa3e0c2390c86 0x1c5c2f647c39776 0x1f6618281c28f9b 0x278a34cc699101d) (w 0x17fa3efc289030e 0xd6a2b4c56912a6 0x9223fec17110ce 0x203e4768809087a))) (q (q (w 0x1f921a9c1bd06a5 0x6043cc47938f26 0x2a240dc2490f66 0xa1c1ab851106de) (w 0x10f43d540a98506 0x1ed40c28181108a 0x11b436d87d086df 0x22404186568a23)) (q (w 0x5540248cba8107 0x2c4c041825d0113 0xbc41e280b705ba 0x1fd451b885905ea) (w 0x236c26286690cee 0x20e1b6851109ea 0x1b9a288c63d0a11 0x13f428180431542)))) (q (q (q (w 0x130c25d89a30b92 0x12fc32644c3889a 0x129465d85388c9b 0x1014336841f0f6b) (w 0x1bb23e8c2290ae2 0xebe29b8539075e 0x105c32d841f1509 0xf8c38180f90826)) (q (w 0x81c28f45378452 0x14d43818682904b 0x68c10081009053 0x23bc3f2420189be) (w 0x206437286a89097 0x19b41298d4c90bb 0x201c11480cb0c0e 0x206447086e50fae))) (q (q (w 0x2064470885c8197 0x181e0aa87e484a7 0xaea372c6410671 0x1ed23ebc2290e06) (w 0x2c0c25347b593d2 0x21763fa87e5146e 0x2dfa005c00b0185 0x8c38d40c38f0a)) (q (w 0x1d1601187448e37 0x33c23c2cd031995 0x5fc1d9486198da 0x1db6011876c8767) (w 0x5c4433cd2d06ed 0x129c33686e30d62 0x232415748698d06 0xdaa43ac8a710df))))) (q (q (q (q (w 0xa6c643898b08de 0x220616082f690f7 0x2a8425e84b90e4d 0x13d445f85b70eea) (w 0x1c523bac46d0e5a 0x278c20f82e1046e 0x1bac250862d194a 0x194442d47158316)) (q (w 0xff416086e69107 0xa8447e43fd85e6 0xe403480a30543 0x6240c587ab103e) (w 0x28e0bb8845181e 0x28c442c4df1319 0x5dc00685310716 0x28e1b787c509b2))) (q (q (w 0x35c0b1831b1659 0x1eac40f806900ba 0x211460781890316 0x25b4257838b09be) (w 0x5dc05180d7871e 0xb0c1b787c509b2 0x13640bb80d68147 0xe9206bc36f0f8a)) (q (w 0x1bdc3dc80018002 0x6240c587ab103e 0x21f426f8845181e 0x35c00686050042) (w 0x1f1416180a300e6 0x256440f402186de 0x1eac0c287c50316 0x2aac20a40a38312)))) (q (q (w 0x21140518c0e81af 0xdbc44287c48147 0x303a051c1770146 0xe963e2838f92b2) (w 0x5dc1c780d31361 0xfcc422438f8146 0xe3c40f899b0316 0x28c1b787c510fa)) (q (w 0x4041b284ac871f 0x2c5429483c70776 0x211449c89b10a46 0x61c0c487dd103e) (w 0x21f41c787ab02f6 0x84051836f0f8a 0x2182ee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1080992568463540238),(1,579421831705429227799002341408),(2,220453289410566),(5,6899897523071393882256),(12,284759156212289103443089768486),(16,118207567446049),(17,1581239),(19,981902925864427635),(20,100616656707630),(21,103372345069028722682322966),(25,960749673774033640112840310822),(26,10200997911),(27,56630755123222),(29,65289410570967669760229511),(30,4169428079252425007121),(38,72845898136035275971076235),(39,1941675),(40,128657894621340),(41,284758549830683712087677796358),(42,1013416029835419671),(43,100953940049995807582715918),(46,121510666362994),(48,1035928528602734689),(49,14631256091),(50,108203325485551235583762519),(55,15975853263563576836110),(56,544755279439118145865691332752),(59,14352854951277199802385),(60,1504264404861640721),(62,1085491215790956567),(65,74962256289190363632361504),(68,14351814613166945730583),(74,8855274888140710928435),(75,1288079525166833686),(76,981868287690989591),(77,93469629595694),(78,1396218146784206870),(79,108203325485551235583762470),(83,343),(84,2292152473086421863684081531125809),(88,28110329535413350150782982),(93,13651108582383788711955),(94,4206321569051258912790),(97,995415378645115026),(98,972895730300936330),(99,1008911879848984609),(100,157232310435857),(101,72542633564357355064647706),(103,17833685210871661313736710),(104,9187564043226314358899),(105,8302003221998886633617),(107,12323393397627210563598),(108,1013430325567782945),(111,1085462629361762350),(112,111226488611836796655640624),(113,995394484165582994),(116,8892384591956231446688),(120,105565599793213),(127,118477903405421912725274630),(128,65289927079803932852248712),(132,7932937721842857205875),(133,100955858448327420332474385),(134,75264524642104469267742834),(135,7261682063566002567025611843829807),(136,1085491218207735953),(137,8892389088408227872910),(141,1288077326546231321),(142,13355960682153648021546),(146,15090724712026558668814),(147,1085468127255675049),(150,9187564043225643245683),(156,3320675157441081655311),(158,1008911880117420065),(160,34759827421229969580310534),(162,136355549880520),(164,1837521980254421017),(165,119857237680263),(166,119859250954267),(167,123708011454488),(168,106114483200145),(170,3154378778),(172,56826191963904516446953612),(173,544751652587908354480348020884),(174,1053928081825996833),(180,120408805597319),(182,869290946961080462),(198,8855473062467838156848),(199,33853944681715447718035462),(200,183628039012422),(201,8264929570074625835041),(202,616564264604325957923587162263),(203,463901001343385614),(204,53332219731985),(213,1008911879848075288),(219,4543774792309250173201555955736712),(221,222104838832168),(228,98967926202513),(230,1581110),(233,79724190720046),(234,93702598165046504173453352),(235,14631010331),(237,792729753027223687),(239,127008761110697),(244,1040455770481967273),(245,128655343083563),(248,891425031574052344718489616454),(250,842268247806033966),(251,1044962119693811886),(252,8855202846491604951089),(254,12081045675),(255,594281949060858983821166772250),(256,8302003200008452776083),(257,1441214007528095791),(258,8634112174271494750222),(264,17531121683048928624328710),(266,14905446625006609326090),(268,490282290416566705421927579662),(269,72544183234989031347585078),(270,1121528813870080169),(271,170435509936150),(274,1058442681200550027),(275,4243233054552609906714),(276,428),(277,157231907782663),(278,15705260107),(279,2147663889),(284,1532018),(287,6715263411208357068832),(292,83572547919905),(293,131956831363160),(294,10552519497145680920598),(297,1080969476168712304),(299,26391433527334),(304,58337570675922776699854991),(307,9187577553474769576146),(313,1040455772025577518),(316,119859653853328),(320,2147696657),(325,33851841631294956146851856),(328,56630687957006),(332,9187564043225642967215),(336,106114751602833),(337,190221619183627),(339,12766687287315840819219),(343,105563586428961),(348,75264487744117670493724786),(349,100948663637102303664816142),(353,1794162),(360,100617327632498),(361,1085496714558021798),(362,120410953375858),(363,819754100241612915),(364,6863013045421294633075),(370,129208120270962),(385,8265006138415116664865),(388,123155772538913),(389,981884784526180375),(390,517963990832963606),(400,16711516313),(401,5050916749138885196864423306862706),(402,1116998273389215912),(403,136352328237208),(405,136351657074840),(406,1035948325248360595),(409,274752016553869337),(412,15705333875),(414,16443531378),(424,1558374128561897564),(425,8671005642625155195053),(427,2250764014361208225820),(429,175926222913568),(435,1585320401054597152),(436,864795044787683505),(439,14428676121),(440,1121523865396904051),(441,1585320401323098144),(442,175926223011872),(443,1441187618913386528),(444,206716307046488),(445,132506252353552),(446,96768768434215),(447,69823362077433436214272115),(449,220457719136328),(450,1085491219013042333),(451,4464634540573453680672),(456,9866182799),(457,1657386792527921232),(461,38884381549102805915778324874065657998),(465,1040455773166362759),(466,1008912429134127128),(471,14315155339691296514137),(473,53332421337117),(478,66528037625944),(479,1585320401323032608),(480,287),(481,136903225057395),(482,66524815949856),(484,128657491705971),(485,3154329622),(486,1049465169229701254),(487,7969930299079226892424),(492,1657386792259289136),(497,2147663886),(498,1085491219214500000),(500,16711688216),(505,123709554925713),(507,292760366205812750),(508,574474001590606476478321647761),(509,12618090917005437362198),(510,511836189888384429389050451772266369859590),(511,1013431426622922866),(513,1121523865061326963),(514,53332488683552),(515,517967839459205205),(520,31133418933302397962993670),(532,1013430876867109017),(534,53332219740177),(535,3691397142),(536,1425423),(538,75264524637605817912795250),(539,1121520013012082833),(542,123709487816849),(547,1504311684532150286),(549,5608458752491461664792),(551,29319845736440270149648410),(552,48384350666807),(556,46524866334467123999770030479937454086),(558,72846267147486191104483442),(560,9187564043225643262066),(561,8080646800015084404883),(562,9187564043226247241842),(563,8043757813818898055367),(564,409875400350056518),(565,103915594293263),(566,413),(567,70729281728434558066753693),(571,1085468127255666827),(572,371),(573,1121528813870252205),(575,69521278376613707965841523),(577,47834259308566),(578,123705863839768),(579,12013895848),(580,869288196302815278),(581,8633913992243559088167),(583,8486322025807343861928),(587,3579082731498989117472),(589,7084031659498214383642),(590,12618608874393092939858),(592,8121122904),(594,157236269940747),(595,432),(600,968382781602865235),(602,1117015865776078881),(609,57495885442121480643095490468843241478),(610,420),(613,972895731307700371),(617,36271058496239748084465688),(618,416),(621,8043645209530065223712),(627,8597218666330316988586),(628,124527033810838601637306400),(629,9187564043226246914162),(631,123708548259985),(633,136903761952921),(634,424),(635,58830046847058),(639,1040432131384664214),(648,4462672391598191393412995985096819),(649,132503232192687),(650,123157450194977),(651,1837521980522823709),(652,50031738748950),(655,32438948806682),(656,2147696662),(658,121510733349021),(659,8154429270511741804690),(661,9187564043225978830963),(662,132505983885488),(663,8634085085595334041626),(664,118210990121095),(666,183623811121199),(667,2069045965934727234568959230590986),(668,1747449987975569480),(669,123158188490785),(670,8523377665534265466995),(671,981902930294153331),(672,9187519000082476769395),(673,616562149463684912947823517836),(686,517970588104065111),(687,1441187618846318624),(688,111834013960417611940257874),(689,569508639874179046496250413171),(691,977344347165614102),(692,61484056442545548688442607980019204146),(695,869297544165040273),(696,53332220182560),(697,11585073224686030372890),(699,869290946961080477),(702,70126220951342823417364654),(703,8302016736649750511730),(708,11585037213481465954351),(710,981868291314892833),(712,36271648864101102147436584),(713,15053083657681976754216),(716,359),(718,1121523315976298665),(720,136905372598441),(721,1053963823471059130),(722,517972787932479526),(723,11677204502),(724,1657386792259026961),(726,85772108693537),(730,8671014676764995158130),(731,53332488618016),(732,8486344547104082747565),(733,32989308665882),(734,175926223011865),(738,7464226349789387355817909219360840),(740,4966629390),(741,481918149437308975),(744,547233880043450850055872970886),(745,35738154827808),(747,1013431426623348850),(748,4464621025927824416800),(749,1441187618040840209),(750,950359589014364275),(751,463901001410535438),(753,8043618185727237685262),(755,72845455256526777952116872),(757,75264487744115471537471603),(760,3154378774),(761,9187559534127987425395),(762,9187564043225978699891),(768,436899196801646618),(769,9187564043225575850098),(770,118761685377159),(771,11677204506),(772,981863887563653142),(773,106394622792095407274688544),(777,1040432131049119883),(778,112443752355270242096021554),(779,517946946456313882),(780,1585320401255899168),(781,132506251927705),(782,157232310435847),(783,134704335847539),(784,7969961829224621981831),(786,1080966171660525626),(787,8855486620552029077654),(788,75264524655623515695136942),(789,12987624804171660402720),(790,8121024600),(791,1121528812326477993),(792,35737282281489),(793,70730646814484068185931814),(794,1612416770911297606),(797,1117024664419754081),(798,7785363769252576936051),(799,50583642456090),(803,68008940267284170283630647),(804,238048629882912),(805,517964540790104090),(806,12987052816778589241376),(807,11806461178465904492561),(808,62128917250080),(809,1441214007528095776),(810,175926223003677),(811,213856219643910),(812,8633913992245169733770),(813,216055242899462),(814,218254266155014),(815,213308745809960),(816,34456636623030742931537938),(817,222652312666118),(818,224851335921670),(819,224853617901608),(820,3449143),(821,4169432579004432777248),(822,3514655),(823,3547451),(824,517946396431958042),(827,62126769430560),(829,50029926785038),(830,3514649),(831,3547417),(832,58830449360938),(833,3506368),(834,3383583),(835,481941791085092944),(836,12987052816778924843040),(837,1745010702),(838,981904029939548275),(839,3547423),(840,1013430876867133593),(841,8043483056850581782560),(842,29319734988387194905903110),(843,819734302857363482),(844,70730204191747825176412186),(845,3186983),(846,986407080079843475),(848,17531343052985563827470346),(849,175926222913565),(850,123709756219537),(851,1860013037537542158),(852,4362567712),(853,481917599077490714),(854,50031738748942),(855,1010265461108056599137121206301),(856,3547439),(858,1842034374364004401),(859,3186995),(862,1085496167889502377),(863,7969808679346279465096),(864,11878801440),(865,481918149437284378),(866,1837521980388278297),(868,3547447),(869,869297544232173725),(870,9187564043226247209074),(871,792301272364126094733240131590),(873,1121528813870096557),(874,9150548930945954291766),(876,5050916748232006472816148891484312),(878,6369444173129997105282663248683041),(879,50032745381907),(880,2892097),(881,3547457),(882,15235506291),(883,3099395317538511470598),(884,3318091),(885,544988887064903712),(886,58829979648070),(887,542279700448223087761007190156),(888,224306009833544),(893,3383631),(894,72543851193611646823170163),(895,1040428282355720238),(896,360328654267564046),(897,3514703),(899,34457559077345613054541842),(902,896338109720888330699430953002),(903,3449175),(904,117657945956491),(905,3514711),(906,36574138573435537686454337),(907,132505379938449),(908,136903762042904),(909,1013427576855863319),(910,103916399558813),(911,1540287703248683063),(912,3514715),(913,136354475475033),(915,3431499767861029175324),(917,347),(919,63225878470678),(920,3514721),(921,517973337956999210),(923,123155504037921),(926,8486484121854327742506),(927,126451555590243),(928,28110587807869520008265734),(929,856725237389530740534217719834),(930,10552551026191698976822),(931,1013430327178403985),(932,1837521980254511180),(934,9187564045425672847533),(935,1396163716932059174),(936,3481963),(937,157240565883023),(939,75264524655623515695079595),(940,981890281547448353),(942,1035946675981140177),(944,103915594293390),(945,981886985562406939),(946,3416435),(947,3449203),(948,15975961337305821478959),(949,4169401058205423108110),(950,74960522097085759171559576),(952,869298094256513184),(954,240187571662398897769781919772),(955,1558304301049856059),(957,11437499287489785290790),(958,86445280336765266870788128),(959,3691397158),(960,8855301948767513993248),(961,119859249938454),(962,1121528813467205789),(963,11677155350),(964,10133651470),(965,13873068559296835297384),(966,1013428677173059741),(969,15975628001107830374422),(973,74962293200719306162569384),(975,1116976278525190177),(978,224851805790218),(979,534854175943384603354314457224),(980,1008911879848550464),(986,7140116318761444357324303755378711),(988,1925234),(992,1859771),(993,9187491979584224264337),(998,1085497266796888209),(999,981890282352754721),(1000,3579078226247946600471),(1003,3357699280767576850446),(1004,100616858042521),(1005,7261716727097430492021553269448794),(1007,7583834129),(1008,14757908699015465558034),(1009,9150639005139001606187),(1013,117659959230487),(1017,8634112154473641828406),(1022,292760366205845518),(1028,105563586494497),(1031,968379483202002977),(1037,105563317993505),(1041,10552519497145412935712),(1042,94012204007450),(1044,105558485549103),(1045,1121528812863561843),(1056,12470512455318239862802),(1061,1040432131183132718),(1065,1053947873035296801),(1070,8855473083362115977238),(1072,8633913992795529773191),(1073,12322934004627232448586),(1074,1121528813870227632),(1075,6491118808599484406086204083363854),(1076,58030837683970552075911182),(1077,1053965470992777249),(1078,170430141227058),(1079,1085491218140495905),(1080,1288079525166710806),(1081,1013420430030217361),(1082,132504037228577),(1083,8634112156672665083962),(1084,1008908577555570715),(1085,70729281728434008109613201),(1086,119311441690777),(1087,1035947773545725979),(1088,11437499269896189689875),(1089,131947905613856),(1091,1085496168560468137),(1093,3481959),(1096,9150666051479267770566),(1098,11142297321521979711530),(1100,12322934004627232448526),(1102,96768164479022),(1105,1288079525166710798),(1106,11142315338119512449038),(1107,123158188392481),(1108,1855549571292594208),(1110,1013428676904624273),(1111,9187514500331140153544),(1112,118211527385238),(1113,72846414644858892733243558),(1114,166578159304718),(1115,1288082823433101326),(1116,238050106335270),(1117,1044962122311065775),(1119,3481935),(1121,93693927983656080322551830),(1122,1085491219751575712),(1125,1121520016233603229),(1128,869298093920854161),(1129,1008926176184057889),(1130,886401642377635721902182293551),(1132,1080969473349779489),(1133,3481903),(1135,74962293209700666021634190),(1136,1080949679992610849),(1138,819740904289173527),(1140,8597025012095827361942),(1141,8892172917275381571719),(1142,123158188458017),(1144,9150593984536427307062),(1146,106114953125934),(1147,106114751733806),(1148,213310893555784),(1149,869290946088640665),(1150,12953419929),(1152,3416411),(1154,136904835915888),(1155,1080969475833340048),(1156,534855084408654759800486330503),(1158,8523413676186657964167),(1159,29319845736435871566536763),(1160,3408064),(1161,1040432130981970062),(1162,1116998271174115361),(1163,1080983769819512859),(1164,9150666051479267565703),(1165,8634112177563386011744),(1167,1008926173768187931),(1168,842269899086766219),(1171,1040455772025577647),(1172,118211795427475),(1173,9150670557827942449320),(1174,1035930179346415643),(1177,97318390079534),(1179,132502963200105),(1180,1013430876934512797),(1181,1085496168627437740),(1183,8486484158686758821927),(1184,103916332482716),(1185,132506252378321),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1189,1693419988130209817),(1190,11142315338119445266446),(1191,1396172513025081391),(1194,1117024664487215270),(1195,3416427),(1196,106113409425553),(1197,1080983763846643793),(1201,1080987620124303517),(1202,1080969473349263407),(1203,3449191),(1205,118211594215559),(1207,9187559533578634264657),(1209,123709622509772),(1210,9187491979582747443345),(1212,8154433776310325674119),(1214,123709890977992),(1215,8634112159971199967296),(1217,9187577558973267247304),(1219,1914056233065988110),(1220,1085494517279613073),(1221,106115020226720),(1222,123709555318944),(1223,9150598488137598763160),(1224,123709823721632),(1227,12765664862997775466522),(1228,1288077324331466777),(1229,12886179873),(1232,1121520016703488160),(1233,3357685765020355543046),(1236,9150638968851158327395),(1237,1121520016703504534),(1238,132503030800430),(1239,247725469443735566),(1242,1085494515534741673),(1244,1288079524898250777),(1245,1121528813870252208),(1246,8486322008206566809616),(1249,931027632500442595834974445600),(1250,14905261979072161218600),(1252,106114416181401),(1253,1288061931168702486),(1255,842273747645841542),(1259,1585329197751697440),(1260,160950038792278780000107315206),(1263,247725469443768342),(1265,4362469408),(1266,111229698818183583327068231),(1267,1085494518957400233),(1268,1585333595798052896),(1269,10552519497145680920590),(1272,72844680538322124993282214),(1273,1499200),(1275,1035946675981140168),(1276,1008911882129981473),(1277,123709823778849),(1278,1013428127618302105),(1279,1121520017039089872),(1280,100954161428872561898864654),(1281,1540287703315832914),(1282,1288077325875019802),(1284,13208413754460270772294),(1285,1288059733152104473),(1286,1121523315976364201),(1287,13208386729564038815782),(1288,1044962122311319752),(1289,1121530463808970968),(1290,105556270645270),(1292,1121520015696437393),(1293,1558296054712582203),(1295,842269349062525062),(1296,157234525061137),(1298,34456525915544701768908806),(1299,129665780637790831972638742),(1300,157232310468625),(1301,131954280636463),(1302,131956428898385),(1303,96768433111086),(1304,15090724729618744590346),(1306,3210111812980367835146),(1307,8855473083357954695207),(1309,1013430326641533073),(1311,1008889885857865751),(1312,186368428949510),(1314,360328654267564049),(1317,9187564044875917402320),(1318,136354475982937),(1320,12885696545),(1325,100065222246415),(1326,792729753094414482),(1327,1932092624492707862),(1328,27506272508045244336586758),(1330,1666466560019808338),(1333,1085473625619013777),(1335,1085491219952566425),(1337,1121528813467689120),(1340,1085473625619144864),(1341,708171223601909577270332014624),(1342,9187564043226314358984),(1345,118211594018951),(1347,1639371844329496620),(1348,102264245534735),(1349,12765664862997775466555),(1352,1085494518957662409),(1357,1117015860943790113),(1359,972895730301067417),(1360,183624683593798),(1361,15090940898555117887506),(1362,6936745975222539288715),(1363,869298643475431581),(1364,6937411063155642406598053234081868),(1366,1630361895557636173),(1367,856757874586225719177231654945),(1368,127008761258150),(1370,136349106503695),(1372,1085491220020125856),(1375,1085496168560591049),(1376,72544183090809514660061227),(1377,8560329705972183711912),(1378,1540294300318351379),(1379,1121528812594897041),(1380,136903762043084),(1381,8523238035801190350995),(1385,824254950284402785),(1386,170435510198327),(1389,7932924208295196278922),(1390,9187564043226314358960),(1391,8486515705333084250312),(1393,292766415063351318),(1394,1085496168560664777),(1396,13208413748962376736809),(1397,1288077325875019790),(1398,1585329197751664672),(1399,96768432914478),(1400,157231840673809),(1402,10551947485560669921312),(1403,75264524642091273853288628),(1406,12618090910408166268998),(1407,132504104607790),(1408,247725469443760142),(1410,846825948315481241548315213846),(1411,1040455773099180171),(1412,1657386792259428400),(1413,157785287868463),(1414,1013428126947156118),(1415,1558304301117038618),(1416,224854087524358),(1417,1747432393037717551),(1418,123709890822301),(1420,1819489987075645487),(1422,1085463728873414798),(1425,9187564045425740357849),(1426,1085463728604979342),(1428,1630361895557619754),(1430,106115557032093),(1432,9187564043773855203488),(1437,1035946125889290383),(1443,1040455773166289031),(1444,968382784086392978),(1445,1396179110363324454),(1448,127008760782983),(1449,8486511180284925698087),(1450,1121528813870399654),(1451,30829600828698431366184966),(1453,1504258906229702670),(1457,391843407506702350),(1458,1080966175620202523),(1460,1504264404458881038),(1461,164378196393990),(1462,1932164099391881230),(1464,1035933474257379361),(1465,56826413423925238221193362),(1467,136352328212647),(1468,1040455773099180166),(1470,11745444009),(1473,119857237205085),(1477,123159598211216),(1478,104580717454782197068726298),(1480,1085495068646342832),(1482,126456052375686),(1486,968374537145409671),(1487,16711688364),(1489,8302016736649549185180),(1490,56826413423925238221193367),(1493,842269348727054478),(1494,103916399616169),(1496,123159933321309),(1497,1179663),(1499,1040455770549117063),(1500,127558852501670),(1501,123709286916241),(1504,128655344132265),(1505,1085496168560730313),(1506,1121528814205984944),(1508,1085491220020134100),(1511,72845455256526777952116878),(1514,16108036313),(1515,13355929156955920621615),(1516,9150422813659485626426),(1517,1693419988130340967),(1518,118761685573767),(1521,15704219723),(1523,131955691233424),(1525,1049465171511795922),(1527,8486475169636828758150),(1528,941344690761965702),(1530,128104850071694),(1533,132504104632497),(1534,837769596718465051),(1535,157233317101590),(1536,1013428127618662560),(1537,157233317150742),(1540,1013431426891849943),(1543,15033663521),(1550,792729752825946256),(1551,74962293200719305290121384),(1552,96768767614991),(1553,15435751495),(1558,9150666051479267508390),(1560,136354877808745),(1564,103371644061172647422779414),(1568,106115557187752),(1569,1008927826593251472),(1570,842273747646120104),(1571,18438258805648117498970122),(1578,1040437628540108969),(1579,8080516174183870578843),(1580,1396179110363324438),(1583,119857236893723),(1588,1008926170479853643),(1593,963872585039691799),(1596,183623408468015),(1597,170430141227046),(1601,968358042658816138),(1603,869298093920878737),(1605,869297544030847121),(1606,1288149352678817824),(1608,1044962122311319761),(1609,74962256293718159898493070),(1612,213858971246598),(1615,127008760971369),(1617,1085497267669303441),(1620,123705595469969),(1623,106114617417881),(1625,106114751783065),(1626,792729753094307879),(1629,213858702778378),(1630,792729752825872427),(1631,123159664599129),(1634,162181455118376),(1635,224307486441571),(1636,1121528813467541680),(1637,1121528813467697312),(1639,123709823328401),(1642,1288059732145324039),(1645,767614100285683728870908674075),(1648,1121520016233332893),(1649,1675403390463221812),(1650,8195009592078595304595239553302568),(1651,222654258888719),(1652,1085491220019650705),(1660,1010267275345448851108805279782),(1662,1288079525166833696),(1666,3288653839),(1672,12322825909438941159438),(1677,1288077325338148889),(1678,824254950418817166),(1679,1085466478122467473),(1680,132503232192657),(1686,91276150149420264703877134),(1687,981902378725490711),(1688,1558304301049856011),(1690,544997681681260576),(1692,8154420235271450837128),(1696,111829881506892948957519927),(1701,108203104088588605979025455),(1702,1288061931168702478),(1705,123155772473377),(1706,869298093987930257),(1713,837755302261776400),(1715,1288149352677900302),(1716,869293696008650897),(1719,1117012566838542363),(1727,74962256293718160435437736),(1729,465519862336850895076083253388),(1735,8486466127797655748697),(1742,614090803336724207551904940176),(1746,1288077326143430681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca42d782350421 0x166450740a387ae 0xd960918154846b 0x10940498bb30521) (w 0x17dc52f4291905a 0x3cc250842f0452 0xe3e356883881e7 0x8e440684a19766)) (q (w 0x8c40f81870126 0x5dc274885e89b3 0x2ae425b854709ba 0x11762ea805d08ba) (w 0x15b422e8c231059 0x22cc2f781c50b06 0x13d421d829f1116 0x8e426c87ab08da))) (q (q (w 0x1ee44278023103e 0x2ae424d882c88bb 0x286c1c7850b02ee 0x8c116808b0e56) (w 0x1f9442b8839101a 0x8e403187b908ba 0x206403c8798871f 0x146441b445d902a)) (q (w 0x13a608d87b089b3 0x46e3e283c10235 0x1e3a1e0c08f1649 0x31cc1fd452981de) (w 0x4e22b6c7ff1006 0x16661fd8395158a 0x197a065cb650195 0x32a43df46f79976)))) (q (q (q (w 0x23640c58183107e 0x2c2395c81911c2 0xd9c1db80110a1e 0x1cc408b811506e6) (w 0x277c02186c70cfa 0x3b40c28b0105e6 0x4409a84588087 0x5bc45b837306ce)) (q (w 0x19f43368731022e 0x113a008c0ed030a 0xb2409a850f0bee 0x19d435b86570706) (w 0x2cc23e80d50ce6 0x45c08a83b90026 0x2892009c2df030a 0x5c28783b507fa))) (q (q (w 0x22dc1b98367026a 0x19fc342873502de 0xbd416f80130cf2 0x1de4363894b06f2) (w 0x61407680430022 0x185c3fc401189a2 0x5e00c87328027 0x8c14d8b9504d5)) (q (w 0x10e1ca85c88033 0xd6a04ac0950fe9 0x2b2450940b18db6 0x35617580b390ca) (w 0x1ed208ac0730ff9 0xbc208bc66d0e62 0xcfc1038265038a 0x5be15f86c70da2))))) (q (q (q (q (w 0x114c37883dd0cc9 0x18fc3008501002a 0x1c84095867b0a42 0xfb42db42c98452) (w 0x8a4381841b0826 0xb1416e837485bf 0x21c1cc8416858b 0x28044ad841485e7)) (q (w 0x204409b87fa867f 0xde632b853886cf 0x21c4043865b01fd 0x101207fc4a51146) (w 0x23e21c1c8f90992 0x129465d87d10992 0xa2a1dac2290cda 0xbc41a5834d03de))) (q (q (w 0x2d1a1dbc375078a 0xe435f41e783ce 0xab43b643b98206 0x148c29f8b1487bb) (w 0x113e072872e87fb 0xff62a783fd07fd 0x18e4255857504c9 0x22b456f848d0902)) (q (w 0x91c26e854312ea 0xdac3b681bd047a 0x10f464382e70536 0x91e1b787c4837b) (w 0xffa132c65b0de5 0x152a1b5cb150a7e 0x1eaa1b7c4df07fa 0x91c1b787dd02f6)))) (q (q (q (w 0xa6c49043fd82ee 0x8c3e08ac3001a 0xa6c1128c8288a7 0x168c26f854f01a6) (w 0x114c0a683cb0fca 0x25e456f86a50636 0x34c0728929131a 0x152c5dd831f028a)) (q (w 0x21cc26f854f0876 0x5dc12383fd01a7 0x51612383fd1952 0x91a112c31b048d) (w 0xa841128b2d1aaa 0x5146074225848e 0x6243d14225844a 0x138c081803a8543))) (q (q (w 0x21140c487aa8077 0x5160a2822507fb 0x1492112c43d1035 0x514476853b0a62) (w 0x114c604854e88a7 0x11664fd845382ee 0x1a405285071505 0xe40bb853b10fa)) (q (w 0x51422c88a711da 0x36c322836888fb 0x2b423e86ef02be 0x114c0bb887d00d2) (w 0x23b445380390a76 0xf3a0afc14508b2 0x19c1c581c30742 0x1814052406780d2)))))) (q (q (q (q (q (w 0xee409080dd00ce 0x229c081803902be 0x5dc22c88ed0a76 0x5dc484415f828a) (w 0xda42a788a686d3 0x23b21b4c14502ee 0x5dc1b483a18a9e 0x5dc1d04369828a)) (q (w 0x55c01d43a1828a 0x19a01dc551162a 0xe41dc812101ba 0xe84081803b114e) (w 0xee0a2817706d2 0x5dc01d854f0a75 0x2dc441d403b828a 0xc14192816280cf))) (q (q (w 0x179c15581c301b6 0x5dc01c80ad09ca 0x229c29d887d00d2 0x36e0a2803b09be) (w 0xf9c20482450b9d 0x9c29380db0f72 0x57c00480071506 0x5dc01c80a5015a)) (q (w 0x229c29d887d00d2 0xee01d84df028a 0xec404822511d9 0x2c542a5403b828a) (w 0x206c45382af09be 0xec1e3814502ee 0x23b421e88088077 0xee0a2803b0072)))) (q (q (q (w 0x1a60a282251011 0x29613581fd04d9 0x148c58a80c30c41 0x48400480dd0a96) (w 0x5dc03484df0206 0x38c2a540ad8076 0x137c35f8121015a 0x240bb80690206)) (q (w 0x1c010403b8076 0xec0a288ed0206 0xee52888448043 0x5dc3484069828a) (w 0x51411280690a46 0x51406c40ad80d2 0x152a056c069015a 0x20a206dc97306d6))) (q (q (w 0x317c30b40dd871a 0x40e0be87c881c7 0x4860a2843d1335 0x2fc20abc1451335) (w 0x840bb81010402 0x2634220402189be 0x22c426f81770203 0x394397857e82bf)) (q (w 0x5dc0c3879702be 0xabc30d84df015a 0x57e0a281211036 0x30c1dd87890959) (w 0x2f9c4c6854b0882 0x57c1b3879900f6 0x186c26f80ad02ee 0x48440d82af0042))))) (q (q (q (q (w 0x22c40804021828a 0x186c01087f9020a 0x48440d82af09be 0x51401d814502ee) (w 0x2b613187e48043 0x91c010817713f9 0x1f92010c1450076 0x51440f40c3853e)) (q (w 0x55c32280da8203 0x203c26f854f131a 0x1a4010814502ee 0x36c60040218202) (w 0x36e4ac885280d3 0xa8406d81850f79 0x1bd41ef40db82ba 0x18641da41018cba))) (q (q (w 0x416236872d0a32 0xbda090c0871621 0xf8c36480730916 0x4c42904145894e) (w 0x124025868082af 0x3dc24c8aa282bb 0x7f614987e482bf 0x1f92100c2170fc9)) (q (w 0x3bc26c421791d6 0x192c4084225898e 0x9bc1ad424586ce 0x98e48c87e4848f) (w 0xd4a150c6e10ca5 0x1f92155c023051e 0x12c02142af8c5e 0x280c0a0808102e2)))) (q (q (q (w 0x1c3c45f8aa1083e 0x10142b880fb0d1e 0xdc25384c509ea 0x198c34f4325872a) (w 0x5140e28b0686d3 0xe8643c882e86d7 0x35fa1dcc0c90f2d 0x2a8455443cf83be)) (q (w 0x114e4eb8423072a 0x16e222cc0fb0cc9 0x194442442938526 0x2d6c04386e688fb) (w 0x114c5508ac507b6 0x275c1ca88630846 0x10ae215857088a7 0x71439989370469))) (q (q (w 0x111c10c448b840e 0x1c0c3b486490f32 0x259412d81c50452 0x86625386b10fca) (w 0x20e43fc8af51019 0x12365028742888f 0x16da24cc23d0385 0x108c34344c79762)) (q (w 0x20dc42c884d10aa 0x136666281d489a3 0x57e381815f0e91 0x138e12e8ac104b5) (w 0x141e41880971005 0x13fe0f184ff0149 0x1f9c3e383b30fd9 0x16dc20585008a4f))))))) (q (q (q (q (q (q (w 0x140629387ee8817 0x13fa293c0f10d51 0x14840b880e500e6 0x2032298c2290cda) (w 0x14fe41c8531026e 0x202c3f389e90769 0xed611487310c32 0xebe3e88cbb075d)) (q (w 0x1fe21dbc2bf076d 0x1484205885f022e 0x45e114866d02e2 0x24444808063108a) (w 0x12dc085453f8a7e 0x154600e85c88a87 0x1f940458b6d0451 0x183c1a583868aff))) (q (q (w 0x1d2c3788b130b1e 0x9dc00d86650cae 0xf7c00e8c78870f 0xcdc67286e90cc6) (w 0xed4400458f84ba 0xec29f857e876b 0x1f43fc453f9072 0x3c407187f880fb)) (q (w 0x1f9427f851900fa 0x1ab40aa80e500e6 0x14fc40681370a32 0x142c25b8aae80fb) (w 0x15342a789010e26 0x21d421d89110452 0x1f40bb8021105a 0x111c22b407d8a7e)))) (q (q (q (w 0x1b7c23880050e12 0x215c1eb8777161e 0x1cc04387e509fe 0x14643568cfd01ca) (w 0x19b4252880d026e 0x1ee448882291202 0x2b9458a45a380fa 0x266c21d854d0a9e)) (q (w 0x1ee42d1817710ea 0xf9203ec53f00fa 0x1eda29fc43b034e 0x20443e781830c36) (w 0x1f603e88388b47 0x1f622dcc39105b1 0xc3e0f1830f06fe 0x27121bfc5a311a5))) (q (q (w 0x198c1ba864f069a 0xb1c67386ba8b47 0x1f92163c2dd016e 0x4dc0aa42dd8a62) (w 0x179e0aa82dc8b9f 0x173c3f281370a61 0x11414386f68bef 0x1ab428c834d0696)) (q (w 0xafc2dd851f13c6 0x16ee09b87f710b2 0x41608284cd0fa1 0x2032302c28713b1) (w 0x1f442d45f78bee 0x1fe430283c48c43 0x2040438013069a 0x4dc2dd86210d5a))))) (q (q (q (q (w 0x20e403e85f7101a 0x4c03e872a8027 0x39451a84828b77 0xf3c2a98561080e) (w 0x17fa2b0c021105a 0x3ec1988665198e 0x9fc5ff820304b2 0x15942b087e50116)) (q (w 0x1a3c35886e3105a 0x1cba101c021094e 0x18163fc825981fa 0x1ddc15183d30406) (w 0x1c843b282a70a06 0x2444325868f0e26 0xe8422684a70452 0x20b403e89f911a6))) (q (q (w 0x16ec00980210316 0x155c203851c8407 0x195c33287250e76 0x15843f2809701f6) (w 0x159415387770546 0x1d9438984a70d1e 0x1c8428183ed1222 0x20b4325844d0452)) (q (w 0x62c03e81370042 0x1f6009880d02fa 0x25e3ac8ca90f6d 0x4c0c1807d0f9e) (w 0x1cbc406407d8406 0x8441680fd0407 0x4c03e87f907a7 0x41428c4013903e)))) (q (q (q (w 0x4162fb883880fb 0x10bc0ea80f906d1 0xa0c14386df0cc2 0xf141ba8d3507ae) (w 0x1b8c40587e7100a 0x129c34784a50d92 0x115c07e87f886d3 0x1b7c23886650e16)) (q (w 0x215c1eb8777161e 0x4dc3568519010e 0x129c34784a506d2 0x41441c82290e42) (w 0x4c2b286210f72 0xfb61b385e686d3 0x2e34587870b1081 0x3d407e88570cca))) (q (q (w 0x1c8404380810f72 0x1fa411486ad0a32 0xd9c408801307da 0x1ec21b4c3690ff6) (w 0x266c4fc87971952 0xfb61b48183030e 0x17c38882e702b1 0x244c27f81c900b2)) (q (w 0x1660f1826b0cb2 0x3407282d10601 0x1cc046808f02ea 0x5dc0f1827900b2) (w 0x1ee4253868f0042 0x4c4cd83ed026e 0x126c42b405986d2 0x4dc3dc80590fca)))))) (q (q (q (q (q (w 0x4c010882d07da 0x25c469405986d2 0x60c4cd805900bf 0x4c3dc405986d2) (w 0x14742ac8aac811b 0x199423887390e52 0x8ac3bb80810cc6 0x21ac29782a70d16)) (q (w 0x266c0a989f90742 0x1a3c41687f901fa 0x8a43908713094e 0x23e010891112ae) (w 0x32f204bcca90f89 0x25c13c415984de 0x4c4cd8565011e 0x62c02c808d0306))) (q (q (w 0x60c4cd805f06d2 0x13fa009c81f06d2 0x163a02cc1e30b72 0x1c0c099812f070e) (w 0x129c35883e30452 0xb7c0aa827104ee 0x219c236872d13d2 0x211425386b10dc6)) (q (w 0x2dac109405f8116 0x1a3c3818542811b 0x23e25382290ae2 0x554488876500bd) (w 0x25e320801280bf 0xd341a5828709b1 0x194425f871482eb 0xb0409c41c9897e)))) (q (q (q (w 0x21d421d854c8273 0x1cbc3cb421382ee 0x1a2442242798ff2 0x20b4236872d10be) (w 0xb0604b83391522 0x1cb442d89d71089 0x149c29282c108da 0x2112160c50b0026)) (q (w 0x18f2160c2c10316 0x16c32c42d18952 0x6c5ab405b9226 0x4cc09788a503de) (w 0x179c04585f1129a 0x1ac4176856500be 0x64402d401b894e 0xe34168850907a2))) (q (q (w 0x14c449381e30246 0x13e442f801b0fca 0x4c16083390baa 0x6e04b82290e06) (w 0x28442c1878b10bd 0xce423687730036 0x2afa00dc097101a 0x6c54885971922)) (q (w 0x23a00dc0970672 0xedc3fc405f884a 0x4cc0978386811f 0x17c44a6815505be) (w 0x27a402f808f0116 0x19a4236872d0db6 0xf1425386b1098a 0x215c42f880d108a))))) (q (q (q (q (w 0x25c00d85d50aca 0x217c0e488448037 0x6e2b2801b105a 0x22c13f86a70161) (w 0x23e3f288590fc6 0x25320c8cd35100d 0x4bc13f8851070e 0x27a443482df0266)) (q (w 0x159404585e70be2 0x11b439684a70d62 0x72433b883e8393 0xf3c3f2808f0322) (w 0x23e00d80970672 0x1a6c64c815503a9 0xd2c07c81ef0cbe 0xdd45718b4b069a))) (q (q (w 0x1b6c3fa8095078a 0x256262866908da 0x6461fa89e51541 0x64429381530e4d) (w 0x27a44eb865108ea 0x1cb419c801309f2 0x8a4381846d0ebe 0x6462b28097012a)) (q (w 0xf1415f817506e9 0x2540c887ef1a6a 0x1b6c334885f101a 0x6c047846d098a) (w 0x327c3c5401b8aca 0x1f94045894d038a 0x11b43b98339061e 0x23e01084a70d62)))) (q (q (q (w 0x27e404ac6051059 0x229c435808f0042 0x6c47689f9096a 0x4c161881f012e) (w 0x11b436d86548037 0xf8c0908520811f 0x6c29185268243 0x184c3f241758026)) (q (w 0x3940b9808b001a 0x1a745e4845b095e 0x12dc2a389c28323 0x278c1378ab90322) (w 0x1dcc36d833903ce 0x646114866d08da 0x1cc04588df0fc9 0x72468883e28393))) (q (q (w 0x152420c85e10bca 0x18b41148703096e 0x6444168a110b06 0xce442f8bc302ea) (w 0x5d600980970036 0x219a0c8c677100d 0x64404581711456 0x1ac40ba83cf0fca)) (q (w 0x8a425386db0cda 0x27cc04b833908da 0x25f20bac0130586 0x138a0e4c2131786) (w 0x75625386b10116 0x77e0e281df1859 0xce41e787e503aa 0x205c0ef894c83ab)))))))) (q (q (q (q (q (q (q (w 0x1ac40ea808b0ff6 0x7241e784a70fca 0x6c04b80130672 0x5d600982c302ea) (w 0x10bc1f181390a41 0xdd209cc1530e5e 0x10a441641c981e2 0x1fe409c80fd006a)) (q (w 0x11b436d81c90a46 0x5d400d801309f2 0x72640f80130586 0x9e439786a50f61) (w 0x3f40c381830ff2 0x5d43fc8021105a 0x207c009801b0392 0x20ba009c0130586))) (q (q (w 0x424030401b8a5e 0x1cc65e87e482eb 0x4dc35685890ce2 0x726253866f057e) (w 0x275c4f484c90b89 0x9aa0eac4230ca2 0x2ecc3f2829f15a6 0x19b43568cfd00e6)) (q (w 0x203442f88390452 0x1c8409b811683bf 0x77c08bc8390452 0x1eaa0efc845101a) (w 0x2b4c0ba83c10522 0x19040ef417580c2 0x1cb43af81d483bf 0x213c42f885b08da)))) (q (q (q (w 0x21140ef80130b56 0x5d60ba884e83ab 0x21a43aa82710b8d 0xfbc0aa808b1932) (w 0x1f940f58bd70d02 0x1754030800f02ea 0x255c42788570aaa 0x1c2c22a41759222)) (q (w 0x3d423986670392 0x17ec1a5834d038a 0x9bc217886d0bfe 0xafc1ba8b4b15d2) (w 0x1d9c0ba87f9078a 0x131437186c912ce 0x217c42b84a70aaa 0x4c0ea880d109e))) (q (q (w 0x293454f872282eb 0x12c20e4c651096e 0x17fc2ec878b01ca 0x7243fc82bf085e) (w 0x15546188a09071a 0x213c42f885710b6 0x1d9c4b3846d0ee6 0x4c4068175098a)) (q (w 0x1a020bac84503aa 0x185419885b1150e 0xd34333875b0ede 0x72626287670696) (w 0x7240f981ef0469 0x7262aa86a913c6 0x1b3c331807502e1 0xa2c03b80eb01ce))))) (q (q (q (q (w 0xfca03bc1bb0cbe 0x18b4073c7ab096e 0x1eaa075c58b050a 0x3ac03b86310a7e) (w 0x186c3e289e304de 0x1754078834b069a 0x19b423686db101a 0x316203bc6a90452)) (q (w 0x1dc42740eb806a 0x1de0ba885f0026 0x3c412587df01cd 0x217c0ba86a910b6) (w 0x20b203bc0770026 0x1dc40f40e789be 0x5d607e8ae280ef 0x75603b82c300c5))) (q (q (w 0x204143828313b1 0x1d42d141df93c6 0x278c0ac851e80eb 0x1845698b9d0566) (w 0xc1468f41598c0e 0x67c01c8bcf0156 0x193403a87ab0832 0x564416882301ee)) (q (w 0x211403083b30fba 0x1ab400a8073071e 0x11b439686db1072 0xe629082290cda) (w 0x1b7c2388a4108ad 0x215c1a8822d0eee 0x1ab400a80810f72 0x148411487211072)))) (q (q (q (w 0x1dc0ea880d092a 0xd2c6718b0e8157 0x1dbc1ba855b17b6 0x20450486650e76) (w 0x3dc42788391846 0xe442d80ab105a 0x20e4356801500ee 0x11b43b986db101a)) (q (w 0x13144b382290e42 0x75442f80130a42 0x211455c885a8073 0x1ab402e807d03be) (w 0x1f143d5819f1072 0x3b441687dd00ea 0x1fe4223808f01ea 0x5436d866d0072))) (q (q (w 0x1ab423682290a42 0x75403b885f1072 0xe603b82c3101a 0x1ee203ac0770585) (w 0x12c080407d80ee 0x2ae5ad841707d6 0x1ab411487210815 0x27a405c83788203)) (q (w 0x545c681010102 0x1cb440885190d5a 0x406114872108da 0x20720accd311975) (w 0x1f43fd83670202 0x333c3d941018072 0x1c2c22b80ef033f 0x2e4238850b0cca)))))) (q (q (q (q (q (w 0x136c5c68b0f0102 0x1ab400a881706ce 0x1c843fd88110a32 0x40440981d58452) (w 0x1d401c807700fa 0xfec07d84c28073 0x19b42ae8395054e 0x8a439087130e06)) (q (w 0x17041f8839280eb 0x1f601d803880ef 0xe5402184fb0945 0x1de03b86f08203) (w 0x1eac3e28ca91335 0x1f401c8183030e 0x18c2164039903e 0x1f625b88450f56))) (q (q (w 0x79e2ca8b8b0806 0x79c0f5c6c11375 0xa7c2bf41e78072 0x2840b042139376) (w 0x93457b812302b6 0x39417584910a42 0x135c09684af1426 0x17d438b82290cda)) (q (w 0x20e2050c0390786 0x18342fc815b889a 0x92e26287671426 0x13cc3c18571147d) (w 0x32442a9824b096e 0x106421980a1105a 0xe42ca81e70426 0x4362d0810c8143)))) (q (q (q (w 0x1eaa0f3c03900fa 0x1b6c34286fb0216 0x84e301826f06b6 0x284c109833d1921) (w 0x2840f384190b2a 0xe203ec07d0072 0xc3f241e783d6 0x1b0419182ed07f2)) (q (w 0x1c5c21c846109ae 0x2843dc807d03ce 0xe2b280390b2a 0x1f6356801503bd) (w 0x28639482df0a35 0x18720f3c28706b5 0x7ae0998b110f4a 0x1fe4031807d0a41))) (q (q (w 0x41442d880d1072 0x21c66a40038006 0xf24183811280fb 0x1cc5d987e51a3a) (w 0x203409b86ad02aa 0x1f8428f41058072 0x1b7c1a58207000a 0xa7c11686a904d2)) (q (w 0x2045d987e50f72 0x1ab40aa801500e6 0x203409b82ed0a32 0xea2082c839020a) (w 0x1a5425984d30756 0x12dc28680e5002a 0x14643568601094a 0x108c33685710b6e))))) (q (q (q (q (w 0x188c084885b0452 0x173c3f28137092a 0x41401c8003101a 0x19943a48afc8227) (w 0x11c00a80f7146a 0x146435686010a1a 0x203409b84971516 0x20b411487210e26)) (q (w 0x12f422940478226 0x11c41c4113905a 0x14640af8650808f 0x143c42d84230452) (w 0x11c3dc415f892e 0x19b434a80fe808f 0x8a428c86510dbe 0x1c042878081010e))) (q (q (w 0x8b442d8423121e 0x20341768495026e 0x3fc0af882c81ff 0x20e40828047101a) (w 0x81c65a4047908a 0x278c2b982f104de 0x5543fc87e5057e 0x19a4356813700e6)) (q (w 0x20e4253866f098a 0x3fe3dc8047101a 0x1fe41a884a5075d 0x1464336872110ae) (w 0x3fc41c880d0452 0x14aa023c845008e 0x12ba07fc5f509c2 0x21940598ac90c3e)))) (q (q (q (w 0x2cc13786488167 0x11ec20c85350e0a 0x2d5418381c305fa 0xe3445d87e5141a) (w 0x4162ca83390af2 0x4120afc641008d 0x1b9406841058c82 0x41601c8047020a)) (q (w 0x14944eb80f10541 0x9fc33542138a16 0x12dc03787048497 0x1be211876b082a) (w 0x1cc489805b0735 0xb44482821300de 0xce40f18927071a 0xe202dc0390b36))) (q (q (w 0x108c125406f920a 0x160c02d87e500de 0x15f202dc15f008e 0x14d4576838d096e) (w 0x9fc32487050e6a 0x22ec3f2885b0846 0x4140af805b0672 0xf541fa85b280b7)) (q (w 0x12f419a872710ae 0x194432989d70972 0x1cb436d84f910b6 0x20b42f3812908da) (w 0x16c488895702be 0xb0c082880d008e 0x20ac4fb405b808e 0x142c2828405096e))))))) (q (q (q (q (q (q (w 0x116c26b89f680df 0x57e270882a820b 0x134109c3070385 0xf8425b85710832) (w 0xb6400684b303b2 0x13608483e301ca 0x6de38b829f036d 0x3423b803f0f56)) (q (w 0xea402f804d00e6 0xcb4084831300de 0x16c0af81050716 0x1b3a026c039008e) (w 0x9dc1388563001e 0x17c443486db01ca 0x1f94045846d02aa 0x16c406832d009a))) (q (q (w 0x1d24202404d808e 0xf440e2851080df 0xe5402180ab0b4a 0x2c44037850b109e) (w 0x39407b80fb0246 0x13e416f83e302e2 0x10e11487030cda 0x10340378ac50cc9)) (q (w 0x8a438985b70836 0xc92037c081010e 0x2b1433280f78e92 0x1bc42783951542) (w 0x1c0c02180870102 0x13441682290e26 0x10e02d8047101a 0x21c3a080bb0cc9)))) (q (q (q (w 0x5243d281730a42 0x133c4028877155a 0x343d880410c82 0x16dc19681090626) (w 0x8a433686250ae2 0x255c08984c50ece 0x11d439687030e26 0x11b411489110fca)) (q (w 0x18940c885b70ae2 0x13e401c8803100e 0x1ad42c880768083 0x19042af84cf108e) (w 0xa1c14183130f76 0x11f405889d708ea 0x1cb436d86231092 0x1942026c46d0ebe))) (q (q (w 0x39442d842301ae 0x1be114870307c6 0x11b439689d710b5 0x1a54090814880ef) (w 0x215c2aa8aad0f8a 0x1dc42d86510626 0x1bc04380810c82 0x104026891112ae)) (q (w 0xe4023805b0086 0x3ec58880f6809b 0x19b416f83e302e2 0x106c3ba406f8452) (w 0xe5412980f702a6 0x108c357877480ef 0xe54236872d00ee 0x1bc04380810cca))))) (q (q (q (q (w 0x8a43898395158a 0x104026882d109e 0x16c02384f90086 0x10642280470586) (w 0xa7c06a844f0165 0x10e3fc805f0f56 0x10c32083390c51 0x203404a880d0072)) (q (w 0x50420d86ae8087 0x120c04085990cca 0x281403e84bd158a 0xc941ca80fd15d6) (w 0x11b439688030fce 0x13611487130cda 0x311c35082310ba5 0x16bc11a83db0396))) (q (q (w 0x16fc2c182db0e66 0x1f3456385ef0386 0x1c5c127829f0c5e 0x9dc044803280b7) (w 0x73c0cb89e30be2 0x21dc02d87e50116 0x17c3208797100a 0x175431188030fce)) (q (w 0xce08284c512ce 0x190442b81c9109d 0x213a02dc5d50c46 0x16c019406f832e) (w 0x1814026403382be 0x24444ab8033105a 0x10402380390086 0x77c58881708067)))) (q (q (q (w 0x10e114866d00fa 0x27dc4c1844314c9 0x9fc51b8b4a809b 0x16e262866913c6) (w 0x77c02184750141 0x11b4396865113ae 0x8a4336807d011e 0x10602087f88087)) (q (w 0x13e4406804310b5 0x11c01980410087 0x10e02187f88083 0xa7c4c485b50645) (w 0xb0c02340778b2a 0x3aa04ac0410113 0x131433480a189be 0x24e402a824c8163))) (q (q (w 0x120429940bb8a96 0x12bc2a5898d00d2 0x1a206bc0e500aa 0x35c12681a90f1a) (w 0x1a4058880c80d3 0xfca058c2290cda 0x1cbc3ff87970ace 0x20b407e824d0192)) (q (w 0x1fe4114866d0162 0x10f430440b18046 0x15dc43d879681d7 0x9343f281a901d6) (w 0x1f1401a8a0b15e2 0x8a433680bb09be 0x3ae058805d0f72 0x44e43d86090f2d)))))) (q (q (q (q (q (w 0x6a406487e50aee 0x1484336814d1806 0x3ac41680fd0452 0x8c3fc80b10f72) (w 0x152c1cf897c8163 0x39402a8035161a 0x13143348c5901d7 0x131433480b10142)) (q (w 0x6c435281bc8143 0xf8c3f2807b0f2e 0x2c407581218be2 0xd409040eb8142) (w 0x2c405080eb09be 0x1ec45ec80f28143 0xf8c03d87970d4a 0x20b412c880b01fa))) (q (q (w 0x25f2075c0b10142 0x1fe2079c54b115a 0x2c4161802301d6 0x3ae0d880f28163) (w 0x1e5a034c4dd00d1 0x32439780f3886e 0x20b407e824d0352 0x2c4114866d00d2)) (q (w 0x5b40894121839a 0x1cc0d487e50192 0x3f4575824d1806 0x8a43368069105a) (w 0x1fe409087b90162 0x2c616180698046 0xdac3bd40a18142 0x3f42628669057e)))) (q (q (q (w 0x21ea089c339105a 0x3243cb81b102da 0x17c43f286410226 0x20b407e8aeb00e6) (w 0x1a4114866d0142 0x1a601187f90162 0x1e74468831d1659 0x24c3f28871049a)) (q (w 0x8a433686091806 0x8c08b88448127 0x3b41f440a180d2 0x1ec2049c0930163) (w 0x19943628113863e 0x8a433684a502ae 0x45c0768112822f 0x24c40087ff00fa))) (q (q (w 0x24e114866d00d2 0x14e41c140a18142 0x12941da81570cae 0x1ffc4f4861900fa) (w 0x24c050880b1002 0x11b4114872d0cda 0x8c3fc80690046 0x1a603488448127)) (q (w 0x1cc134829b1765 0x19b43388171040e 0x217a050c7e50452 0x107c47c81138c1e) (w 0xe342fe84151932 0x1c0c25784b30886 0x45e26287670452 0x1d0437881130bf9))))) (q (q (q (q (w 0x15c4202841f1622 0x5ac16f8117096e 0x3e407280a10266 0x2862628767057e) (w 0x19444eb84750a35 0x22940e38237051a 0x14dc1ef85cb129a 0x4cc37c87290d66)) (q (w 0xb7c6a68b111932 0x1ac4050808b02aa 0x129c02f872d0cda 0xdb415f846d0452) (w 0x3d407e84f90aca 0x3f4416880d01f2 0x1a6101809300d2 0x1a4049c2c30125))) (q (q (w 0x286657878e80d3 0x44e0d2815110f5 0x2c403440a18142 0x24c2628669013a) (w 0x6bc5374069839a 0x276657814c8127 0x2c606b84df0069 0x181206bc1a908dd)) (q (w 0x45e010882d0046 0x20b2090c069101a 0x1fe4010814184b2 0x15344c8844082a3) (w 0x1ec447d87c882af 0x6460bb818102f6 0x28ea0dec1671a59 0x5e43cb87c90876)))) (q (q (q (w 0x5e604987b10302 0x303a06dc0db1079 0x21140c281890142 0x48416140a180d2) (w 0x6040318bfe8303 0x1fe407e82290cda 0x1a4010882d0046 0x87c13541818fca)) (q (w 0x3f434580730313 0x8441684c50cd2 0x6020e5c0230ff2 0x28609087b90142) (w 0x7660bb8577154d 0x1a2c039816d1391 0x5dc18d88fb029a 0x20b409082c301fa))) (q (q (w 0x8c03487f90042 0x9b41748aa483bf 0x1cc0e281c30cb2 0x163409b868b18f6) (w 0x15dc14a829b03b2 0xb0c07e817701ae 0x28426286690242 0x1a43fc8021105a)) (q (w 0x11ac43d40a18046 0x5342d6868b190e 0x60416181df0142 0x8c3fc80fd02ee) (w 0x4840348021105a 0x1a640681210f72 0x89c66d81cf109d 0x82c3fc80a1857e))))))))) (q (q (q (q (q (q (q (q (w 0x129c35884c50cd2 0x35e011806910ae 0x33a090c1cf0ef5 0xb0a067c27b04ea) (w 0xbd20c0c7e501ae 0xb1c36141d9839e 0x1fb42f185190d56 0x35c42b80230ec6)) (q (w 0x95a0efc1810fca 0x1fc42d820b019e 0x1aac0b880f905de 0x8a433680630a42) (w 0x6043f2885703be 0x2f5c2e1835880ff 0x20ec424855902fe 0x339c0ec87390dae))) (q (q (w 0xad415e866912ae 0x1b0c26284d50d16 0x1fe403180fd0d56 0x60403f8021105a) (w 0x8c1b687e501ae 0x251203fc85700d2 0x15a405c82e10b0e 0x259c19d85ff0bf6)) (q (w 0x129c33784c50ece 0x32cc23740d781ca 0x1a449687bb0342 0x17ec239845482ff) (w 0x5fc2aa81818bfe 0x3e40768b110e16 0x4dc262876701fa 0x19a462c82bf025e)))) (q (q (q (w 0x1fc42b82c3098a 0x60203fc063039a 0x83c00287090e7e 0x13e416182bf0ce2) (w 0x217a0bfc4c50ece 0x35c32f871915d2 0x83c2fd8cbb05c2 0xafc33885550466)) (q (w 0x13143b389670c2e 0x35e29080ed01f2 0x1324383815911f1 0xc7c42f83bd099a) (w 0x35c41c87c50c02 0x2814390884510ae 0x3b407a82290cda 0x5fc427885b0a42))) (q (q (w 0x148441680f501f2 0x19b442b807f140a 0x1fe03481cd0452 0x21140c283a507f9) (w 0x64c0e1407f80fe 0xdb418f831d062e 0x566320807e81af 0x19043b1417f80c6)) (q (w 0x114119808c830b 0x5430b867101ea 0x19b40b887f9011b 0x16ac12785210452) (w 0x1ee40bf807f0046 0x24fc5a5417f80fe 0x19a43f28023026e 0x5640aa8069098a))))) (q (q (q (q (w 0x22520acc17f0fca 0xbc2067c337019e 0x19a40b58197066e 0x1a449f887f098a) (w 0x33a0c9c1370046 0x64c1f182f7010a 0x4cc43f8917127e 0x13143348023026e)) (q (w 0x55403484a70d62 0x5fc3f281590586 0x566266842a819f 0x6163f2818502a9) (w 0xb0c3b141938046 0x1fc0bf819283bf 0x230c0cb40cf819e 0x3f41e5417f839e))) (q (q (w 0x3f40b3817e8327 0x33a101c021105a 0x622067c02302a2 0x1ee20a8c4c50cd2) (w 0x1eea03fc07f019e 0x6042aa892d195e 0x3e40768b110e16 0x4dc15f806901fa)) (q (w 0xdf417b40cf825e 0x19a43b380cf028a 0x33e15f829d098a 0x9a20a2c07f10ae) (w 0x19b40b88073104a 0xa7415f814502de 0x7ac0a4414580fe 0x1e5452d82df0332)))) (q (q (q (w 0x32bc3d782290cda 0x28a401181290f8e 0x5143ca82290cda 0x17c3ce41458046) (w 0x52607e82c3105a 0x5140a482c30c11 0x2741854149826e 0x62601182c3013b)) (q (w 0x2fd45ee86371255 0x9ac02785e9079a 0x5c4416807304d2 0x8a4290866d01fa) (w 0x666034829d0046 0x77a0a4c07f0292 0x5243ca82810046 0x2c720a2c023028a))) (q (q (w 0x19b40b88073104a 0xa7415f80cf02de 0x2c942458b1c819f 0x44c3e38d4d00e6) (w 0x33c3f882290cda 0x33e14e80690046 0x19a4039821f1649 0x4dc0c484c507c6)) (q (w 0xb0c28041498332 0x33c0a481130046 0x33e42b807f028a 0x1314334820b0141) (w 0x28603484a70d62 0x5ac16181971061 0x28409b85f10227 0x1f940aa80690416)))))) (q (q (q (q (q (w 0x28642b80cf039a 0x28401186410139 0x308417b409d826e 0x274262866907c6) (w 0x1ee403f829d057e 0x73403f81990142 0x33e0e78b4a813b 0x1cec38581810aae)) (q (w 0x4dc15f80f91622 0x13143b38669025e 0x1f942d585a701fa 0x2743f28155025f) (w 0xcdc3bf41458142 0x4dc161893f0226 0x1f9403480230c0e 0x61404e81450b4e))) (q (q (w 0x21140508023013a 0x123a050c117013b 0xe044c58bc10932 0x5dc0348023053a) (w 0x1fe4101884e8227 0x1a401184c50cd2 0x1f94114866d17fe 0x20b407e807f0226)) (q (w 0x27401187f90042 0x20b203fc0a10f72 0x2763fc80210326 0x14a03fc07f1019) (w 0x19a41f182f7010a 0x198c10a4053898a 0x65c2ef80490462 0x12607a80f902d6)))) (q (q (q (w 0x2040b8804b16d1 0x1f9402481548097 0xc6c15589c88103 0x8c3f3803500d2) (w 0x1a440185ab0102 0x70a040c0230fce 0x321c15581db05ce 0x1e5c00c81b10536)) (q (w 0x17c406480730fca 0x8a4336808107c6 0xef2040c06900fe 0x21fc6b787b7044a) (w 0x2162908519122e 0xf1c1dd84630f4d 0x153c4c68be70882 0x20b435284df06de))) (q (q (w 0x1fc07e803500aa 0x2c441640a181ca 0x190403f811381fa 0x1d8a0a2c0230ff2) (w 0x190401185210e5e 0x20b20a4c081028a 0x53443f843d017a 0x1a429085190c12)) (q (w 0x514320814900fe 0x3ac3cb40818102 0x201c01b8079096e 0x20b407e807f1006) (w 0x8411487030ff2 0x1ffa05ec0690046 0x3164075c80307f6 0x129c38986c90c82))))) (q (q (q (q (w 0x20b407e80690452 0x8c04087f90042 0x29e05380ea8103 0x1ee20a2c8fd0b59) (w 0x6443cb40818102 0x286c22289a28293 0xeac285822b0c7e 0x36740ab8137054e)) (q (w 0x3f40bb898f0b1a 0x1c4c3368021105a 0x141a09bc2290e42 0x3f41f984b7006e) (w 0x1e5a0abc2290cda 0x218201ec803007a 0x6c414d801902da 0x3241f1879700e6))) (q (q (w 0x8a433687e70142 0x1fc011808100d2 0x28439782c28033 0x6600c80230ff2) (w 0x1fe405e82590585 0x8c00c8021105a 0x1f9405085f08033 0x6601187f90032)) (q (w 0x6405e81170585 0x4e408b81788033 0x13e43fc80350586 0x1fc00c80930046) (w 0x2f614e876c8143 0x22c01a8bfd02e1 0x29cc05e87e50be2 0x8a433680190126)))) (q (q (q (w 0x2f6050807f0046 0x19b429080c91ac5 0x1d143f341178452 0x2f40d8811700aa) (w 0x1fc01182290cda 0x29cc1ee40bd8142 0x28405e81770b5a 0x6603f80190126)) (q (w 0x200c40383bd1015 0xd407e80e68127 0x12dc04280928143 0x10dc1f9882d0fd6) (w 0x6a400c843d1952 0x216034807f0046 0xd407e836f1059 0x1fc0d480230ff2))) (q (q (w 0x24c30483b88127 0x8a43368019010a 0xa6c43f81ca810b 0x55c25b87e5006e) (w 0x3f4034801907e6 0x1fe40428021105a 0x1f92049c07f0046 0x1a44038149007a)) (q (w 0x21fa01ec021105a 0x1f943c3808b02fe 0x4da05ec4a70d92 0x2f42bb8caf173e) (w 0x20b407e8093007a 0x1fe40d480850042 0x1a400c807f0046 0x3f4069882c807b))))))) (q (q (q (q (q (q (w 0x53403f8521006a 0x8c3fc8019007a 0x26345f38532810b 0x19b405080bb0a9e) (w 0x53403f82290a42 0x86c0428019007a 0x640408023010a 0x1542904085807a)) (q (w 0x6c410d805580fe 0x20403f8023010a 0x21600c803d029a 0x250417a823d1969) (w 0x5dc2188c870536 0x1a2c03984a70d92 0x840a6882d01fa 0x6401e80230ff2))) (q (q (w 0x3f43458bb3010a 0x214010882d0ff2 0x64011803d029a 0x1af41738328807b) (w 0x10ec1568ce90702 0x6a43c2861b0046 0xf8c3048a88810b 0x59c080887e8127)) (q (w 0x54205ec021105a 0x1cc04587e5053a 0x163405e80d38d16 0x21411487130126) (w 0x1a43fc861b006a 0x6403f80230102 0x44403f4069807a 0x942564081807a)))) (q (q (q (w 0x2e8c2408d390ba2 0x20b433680bb118a 0x8a407280a1006a 0x53401185210d2e) (w 0x1fc00c803d00d2 0x8fc3f640258102 0x20401280858fce 0x34a012c0190046)) (q (w 0x8441687f901fa 0x53401e8023004a 0x212012c01900d2 0x940bb81b100aa) (w 0x8c00c8069029a 0x12fc441401980fe 0x1654598402590be 0xa6c3f2403d863a))) (q (q (w 0x20e421386ec80ab 0x1a642d87ab1846 0x1f9203fc2230fc9 0x7943f2408183c2) (w 0x24e11087e4810b 0x1f92050c1e30fc9 0xa5c3f240bb83ba 0x34e12f87e4817b)) (q (w 0x1f92073c28f0fc9 0x2eac3f241018ec2 0x4e652e87e4826f 0x1f920a4cb7d0fc9) (w 0x9843f2414d973a 0x55e5d687e482a3 0x1f920b5cb1d0fc9 0x22ec3f2416d9226))))) (q (q (q (q (w 0x5e662b87e482df 0x1f92093c1270fc9 0x93c314416982d2 0x61645987e482ff) (w 0x1f920c4cc870fc9 0xe8c3f241918b3a 0x66656d87e48327 0x1f920d4c4e70fc9)) (q (w 0x24343f241b18ade 0x73624787e48397 0x1f920edc24f03ed 0x27c43f241dd936a) (w 0x78649087e483bf 0x1f920f1c5130fc9 0x2edc3f241e583d2 0x7ae56587e483d3))) (q (q (w 0x1f920fbc2d30fc9 0x287c3f2420395a6 0x83e64987e48417 0x1f9210ac2990fc9) (w 0x1d5c3f2421b8526 0x3a607487e48443 0x2172111c3530fc9 0x93c10c4225849e)) (q (w 0x29605287e48433 0x1f92115cc550fc9 0x93c097423d8782 0x6de0db87e4825f) (w 0x1f9202cc0590fc9 0x1dc3f2423f983a 0x35e06b87e480ef 0x20b2084c1090fc9)))) (q (q (q (w 0x3504172424b8042 0x6401c424f8aa6 0x94e00c87808073 0x211212bc019103d) (w 0x10600c82570082 0xea097c12f02a9 0x10602082598032 0x17aa0d3c1a7086d)) (q (w 0x26842a5825f8786 0x191c293426189ba 0x190405342698032 0x9a4130882d01fa) (w 0x95c01c8041100e 0x18c04685208083 0x236253868f1ace 0x1062d580410c82))) (q (q (w 0x5dc081818701e5 0x1061e98040814f 0x94c176805b04ad 0x29c3fd40418082) (w 0x48440a405b8032 0x1ee41e98040814f 0x3f404384108083 0x92c40988191132)) (q (w 0x1e4a079c2290e06 0x33c427410381da 0x48625386c9019f 0x26aa111c1fd0445) (w 0x1fea129c82d01ca 0xce00c88010066 0x2b2441581050715 0x16ac046803284c3)))))) (q (q (q (q (q (w 0x6401d80410c82 0xccc2de408d8f72 0x9a623686db0f8a 0x104019812f0119) (w 0x6405387fa825f 0x62c12584a70d92 0x2d2a053c12f011a 0xbb4053880116a6)) (q (w 0x1ee404684a70d92 0x10ec08284da811b 0x57c56f88af1792 0x64046804109ba) (w 0x2bd440840a78072 0x1a3c053882d0c82 0x29e00c87fb094e 0xe4406832104d1))) (q (q (w 0x29c17680410446 0x41631887aa814f 0x29c090c1211019 0x16c01c40a78f72) (w 0x38a02dc0a7011a 0x64320805b01e2 0x23405381770f0a 0x1063dc80410072)) (q (w 0xd341a581ef09b1 0x1b2435489e31696 0x25a02dc2bf094e 0x2042046c0410032) (w 0x10400c87fb049e 0x203402d881e812f 0x104053c5650032 0x216a097c25901c7)))) (q (q (q (w 0x88e40f81ef8cee 0x4bc12c826b8032 0x64001881e825f 0x25a001c6410082) (w 0xc84181409788f2 0x11e4127426d8032 0x25c136818b105e 0xc010824b01a2)) (q (w 0x2340208641025e 0x25e13580e28007 0x1d3413789e304ad 0xc020808d012e) (w 0x58c08f8402849f 0x17d4063813d1716 0x1b4c1e182a50486 0x4bc2ca847b0e9a))) (q (q (w 0x64001824f02ee 0x26ba001c041011a 0xafc03d8b6304a6 0x4b400c87fb0f32) (w 0x2c8c1b885490876 0x25c04680410b2a 0x41407140c78006 0x2c8c1b885490876)) (q (w 0x25c04680030b2a 0x1ee41e980c70082 0xbb402188448007 0x95a020c019103e) (w 0xec00c8041008e 0x155402d40418032 0x13c413381408087 0x18342ff844304d2))))) (q (q (q (q (w 0x207c42b80430bf6 0xe415f84c50ece 0x203402080030032 0x33c406404187a6) (w 0x129c36480410087 0x4e00c80130083 0x11e00c80951089 0x29c020408d84ae)) (q (w 0x1eaa04ac2590083 0x5dc4cd8187086e 0x25412b8013012f 0x7bc009c0410032) (w 0xc42b404184ae 0x89c0de85ca812b 0x129c3588041012a 0x1b74009880d057e))) (q (q (w 0x19bc0208257101a 0x4e00984a70d92 0x222020c0831031 0x96404640898032) (w 0x148c223882c812b 0x68c670854b0bae 0xbb404787dd09e2 0x95c04a880d0026)) (q (w 0x9a4253868f0072 0x2912009c80d04ae 0x18c053c7ab045a 0x31e04b881e80c7) (w 0x4c04a80190072 0x9dc15b83568027 0x1aa44f182f1046e 0x4a04ac4a70d92)))) (q (q (q (w 0x72402d40338066 0x215c02dc4d512ae 0x4c2ea803304ae 0x10c01c86230006) (w 0xce12c84a70d92 0x175401c862300b5 0x203412b88570026 0x25c01c40438006)) (q (w 0x10c12b80330032 0x95c04480338242 0x6416181d480b7 0x1f72019c0330006) (w 0x4c04782690c36 0xce02d880d0066 0x1e1401c405b84b2 0xcc0bb80191336))) (q (q (w 0xf92019c01300b6 0xf9202dc43b0186 0x226137827d06f6 0x34203bc077114d) (w 0xc19c80430042 0x10e00980390066 0x9bc30181751059 0xe4019801313c6)) (q (w 0x23e406804304ae 0x10c047802100ed 0x4c01982ed0032 0xc8c3d540438072) (w 0xce44f185db04de 0x6423686db02fe 0xcc009804304ae 0x1de001803905da)))))))) (q (q (q (q (q (q (w 0xc643cb8d210645 0x644008303033a 0x10c0bf833904ae 0xe417680330026) (w 0x6aa047c0770006 0x229c0cd82a50642 0x2f5c2df8bc5108a 0x36c26a8957011e)) (q (w 0x10c0bf855300ee 0xc00982ed0032 0x10e12b80390066 0x35436c81190165) (w 0x165456e8b9109ba 0x17d466586c100ef 0xe417680190672 0xcc0218bc304ae))) (q (q (w 0x24ea047c0130006 0xc04784eb0d82 0x4c01980390b2a 0x1b32047c04304ae) (w 0x5dc6658a4b0bea 0xe40218bc3011e 0xe00980330006 0x332c26e821500ed)) (q (w 0x2f0c19c85f501a2 0xce1a786a88027 0x10e0b988a30131 0x57c56484cb0715) (w 0x23e63983e280ef 0x19204ccd4d0f59 0x1fe2032c4f51116 0x116c20140cf8006)))) (q (q (q (w 0x35626e89ab0c4e 0x1a3c21e89cb0fb9 0x3243d140e3894e 0x1341e18548820b) (w 0x136262876709ba 0x15540268523022d 0x1a3c40680e3020a 0xc4406a80e5094e)) (q (w 0xe404680cf0c82 0x24b421e87a0809b 0x1340468521045e 0x33c18880d501ca) (w 0x100a026c08d0072 0x26ac313847f08be 0x33c08484dd0622 0x356026808d0072))) (q (q (w 0x258c37e8beb0805 0x23426e824d087a 0x1a3c06a80e5020e 0x13401c80cf094e) (w 0x1f2c25b8746809b 0x1ecc0778da5006e 0x643fd845d0d4a 0x69c00c8526806f)) (q (w 0x22fc03c87aa81ab 0x20b401b80d509ea 0x129c34784f5117e 0xde0468039009a) (w 0x1e60d386a514f5 0x1e43d0828913c5 0x23400c8037102a 0xe402684a70d1e))))) (q (q (q (q (w 0x3ac1898c72806f 0x38e1148713105a 0x9144cc850b033d 0x232075c01906ce) (w 0x23407580d581aa 0x134253868f105a 0x38c25080370072 0xdc01c804d019e)) (q (w 0x136161803790b6 0x38e15c805d0f85 0x174071896f00c5 0x13401b808d0f72) (w 0x35400c81d480bb 0xdc02680390f72 0x1a442b4063811a 0x13402e882d00c6))) (q (q (w 0xde01b80390f72 0x6401b808b0431 0x13601c808d034e 0x1fec0458d4d0f95) (w 0x32c33b805d8032 0x64114866d009a 0x69c0784037806e 0x8fa026c08d0032)) (q (w 0x27cc05080590d82 0x323202cc037019e 0x194c02680590586 0x8a4236866d0db6) (w 0x13601c80cf13e6 0x2d9416181a700b1 0x23401b82dd122e 0xde0268039019e)))) (q (q (q (w 0x22c02e81a70431 0x64341866d011a 0xdc33b80370072 0x32c0d38768809b) (w 0xe402684a70032 0x152a01bc08d006e 0x13626e89a10be6 0x16668d808b0131)) (q (w 0x17600c803b006d 0x17421b83131011 0x1fe401c81770032 0x206a02ec003006e) (w 0x1fe401c80190626 0xde02e8003006e 0x17603082030479 0xc00c83130fd1))) (q (q (w 0x1f9c01987c680c7 0xdc30d83130006 0xce01c808d00c6 0xe2401f81d3036d) (w 0x9840af8799001a 0x5a4409805f065a 0x1ea440882c30622 0x643f480370066)) (q (w 0xc9201fc0390006 0xb0c01f882d0982 0x1ecc40987a91022 0x11c00c88150066) (w 0x42c20c89fe807f 0x69c26d87990a46 0x13d445f84a70d1e 0x11e01c84dd0032)))))) (q (q (q (w 0x30c21d8cc9115d 0x1f2c0948a290f32 0x1fec01f8037008e 0xe400c84a70d1e) (w 0x1f2c0d38798808f 0x20b40778da50192 0xe4253868f008e 0xcc3d987fb007e)) (q (w 0x167c1b840478032 0x27fc45783ff00c7 0x11fa034c4dd006e 0x4243cb860901ca) (w 0x1d74085845b0996 0x1a420c8943086a 0x1a3c26e8037034e 0x149c27a88bf094e))) (w 0xfc06780470032 0x998072 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1080992568463540238),(1,1523767),(2,220453289410566),(5,6899897523071393882256),(8,36573585121552287807012889),(9,5050916749138885345488708970635310),(11,34760565381062160053256230),(12,1581242),(13,8634085152665811779610),(16,1761313),(17,1581239),(18,1117024655493488672),(19,981902925864427635),(20,100616656707630),(21,103372345069028722682322966),(25,12483502112),(26,10200997911),(27,1966266),(28,2031802),(29,15033958433),(30,1121528813870129312),(31,1035951072080150560),(32,614090803521092559198371569696),(33,86446239567457099431804942),(35,1035930173171941408),(36,32040334510305875408936983),(37,12323713132860325232651),(38,75264487721594171107180659),(39,1941675),(40,128657894621340),(41,2332742040212813377453618920423446),(42,106114751537198),(43,100953940049995807582715918),(44,86443952171191959447527456),(45,1085491215993020462),(46,72846266958293768692572206),(47,118204009807889),(48,1035928528602734689),(49,9187564037728085024883),(50,4464630041924447559767),(51,1035951072483262497),(52,75264118786712700137717917),(55,1035858154019438606),(56,544755279439118145865691332752),(58,544998783743385687),(59,75264524570040276482154611),(60,47524951738822479951512691484620800032),(62,157233854021639),(63,129205167022126),(64,100616522227758),(65,74962256289190363632361504),(66,127004801294382),(68,8892344041409454940207),(70,15033909280),(71,7896044216645155291150),(73,102815813951534),(74,284745856220276237321774563356),(75,1121520015158812705),(76,1035946124277825568),(77,93469629595694),(78,100058712514586),(79,108203325485551235583762470),(80,127005875298350),(81,7342497225312351914061631659786246),(82,98967187734574),(83,8634058090385043095578),(84,2292152473086421863684081531125809),(85,55497419014481076904577284604984147974),(86,792727004046802990),(88,8302016736098517442583),(89,616566985868115293249096302707),(93,127004935774254),(94,97318121644078),(97,132503030603822),(98,972895730300936330),(99,136904298725409),(100,157232310435857),(103,1523894),(104,9187564043226314358899),(105,97318256042030),(107,1121519465469952033),(108,1013430325567782945),(109,128657893703713),(110,109414292521007),(111,1085462629361762350),(112,111226488611836796655640624),(115,106114751766574),(116,8892384591956231323694),(121,594278925786894596283524636705),(123,123314676815753222789103648),(127,9187564043225978822771),(128,103915459821614),(129,130872344585080295169196057),(134,9187564043225643221106),(135,7261682063566002567025611843829807),(136,1085491218207735953),(137,1013429775878250519),(138,644050484063371290),(141,83568722714671),(142,13355960682153648021546),(146,15090724712026558668814),(147,1085468126920122414),(150,9187564043225643245683),(155,842264400186425390),(156,792727003308638254),(162,869289296552656929),(164,11409891374),(165,119857237680263),(166,968374537145081902),(167,123708011454488),(168,58337570675911231357968430),(170,3154378778),(171,103916399566894),(172,544997683828957216),(173,119854485659731),(174,58830448975883),(175,1121528812796452979),(181,1085460978416599086),(182,1040432130646196270),(183,1044962122311065646),(188,8080516174183534911534),(192,916177787546131378791088799762),(194,72846414644858892733169710),(196,869298092914122798),(198,8855473062467838156848),(199,33853944681715447718035462),(200,1121523315976249390),(201,1040455773166034990),(202,616564264604325957923587162263),(203,463901001343385614),(204,7932924208294592069678),(211,136904298438801),(212,8597218666330316947502),(216,869297542956982318),(221,222104838832168),(229,8523413676186322133038),(230,8486322025807008301102),(235,14631010331),(236,1396172513025056790),(237,1044962119693811759),(238,1085494515199189038),(239,72844680538322124657705006),(240,842269897073451054),(241,132503232192558),(242,1040455770146414638),(243,1441214007527940128),(244,1040455770548789294),(245,8523238035799512604718),(248,891425031574052344718489616454),(250,842268247806033966),(251,1085496714423746606),(252,8855202846491604951089),(254,132503030833198),(255,594281949060858983821166772250),(256,102815948431406),(258,8634112174271494750222),(261,842267148361449518),(263,74962256293718159294316590),(264,17531121683048928624328710),(265,136901479989416),(266,9187564043225642967086),(267,8892172917275247042606),(269,8892366574258851520558),(270,1121528813870080169),(271,170435509936150),(272,75264524655623515695046702),(273,131954280620064),(274,8855473083357954695190),(276,428),(277,1040437628204556334),(278,15705260107),(282,517972787999858726),(284,1532018),(291,175933739245600),(292,83572547919905),(293,704545),(303,75264487744115471537545331),(305,9150666051479267237934),(306,179771359182854),(313,1040455772025577518),(337,190221619183627),(339,12766687287315840819219),(343,1121528812326428718),(349,100948663637102303664816142),(353,1794162),(354,792374110366181863118170488850),(356,2332742052908194906570832765779997),(362,120410953375858),(363,819754100241612915),(367,53331481591822),(377,183625354657799),(388,123155772538913),(389,981884784526180375),(390,517963990832963606),(400,16711516313),(403,136352328237208),(405,136351657074840),(412,15705333875),(415,100954161428939082754998286),(427,2250764014361208225820),(429,175926222913568),(434,10402258976),(441,1585320401323098144),(442,175926223011872),(443,1441187618913386528),(447,1085487369849356321),(450,1085491219013042333),(456,9866182799),(479,1585320401323032608),(481,136903225057395),(482,66524815949856),(492,1657386792259289136),(497,2147663886),(507,292760366205812750),(509,12618090917005437362198),(513,1121523865061326963),(514,53332488683552),(542,123709487816849),(549,5608458752491461664792),(552,48384350666807),(556,1842020077893992458),(562,9187564043226247241842),(563,8043757813818898055367),(564,409875400350056518),(566,413),(573,1121528813870252205),(575,69521278376613707965841523),(577,47834259308566),(578,123705863839768),(579,12013895848),(580,869288196302815278),(582,7018421895296153251793295267594266),(590,12618608874393092939858),(594,157236269940747),(595,432),(610,420),(611,8265123215509063073824),(616,614090803668837668365634642007),(628,86445058975836382423367727),(629,9187564043226246914162),(631,123708548259985),(634,424),(635,58830046847058),(650,123157450194977),(651,1837521980522823709),(656,2147696662),(660,684626314036174864),(662,132505983885488),(663,8634085085595334041626),(668,1747449987975569480),(669,123158188490785),(670,8523377665534265466995),(672,9187519000082476769395),(680,40683473846279),(694,6937153602761295773130352539394106),(710,981868291314892833),(713,15053083657681976754216),(722,517972787932479526),(724,1657386792259026961),(726,85772108693537),(740,4966629390),(745,35738154827808),(748,4464621025927824416800),(750,950359589014364275),(751,463901001410535438),(760,3154378774),(772,981863887563653142),(773,106394622792095407274688544),(780,1585320401255899168),(781,132506251927705),(789,12987624804171660402720),(793,70730646814484068185931814),(794,1612416770911297606),(797,1117024664419754081),(804,238048629882912),(805,517964540790104090),(808,62128917250080),(811,213856219643910),(817,222652312666118),(818,224851335921670),(820,3449143),(821,4169432579004432777248),(822,3514655),(827,62126769430560),(829,50029926785038),(832,58830449360938),(833,3506368),(837,1745010702),(838,981904029939548275),(839,3547423),(841,8043483056850581782560),(844,70730204191747825176412186),(849,175926222913565),(852,4362567712),(856,3547439),(864,11878801440),(868,3547447),(869,869297544232173725),(873,1121528813870096557),(874,9150548930945954291766),(879,50032745381907),(881,3547457),(885,544988887064903712),(886,58829979648070),(888,224306009833544),(891,2029376059480614297610),(894,72543851193611646823170163),(895,1040428282355720238),(897,3514703),(902,896338109720888330699430953002),(905,3514711),(906,36574138573435537686454337),(907,132505379938449),(909,1013427576855863319),(910,103916399558813),(911,1540287703248683063),(912,3514715),(915,3431499767861029175324),(917,131954281152545),(920,3514721),(921,517973337956999210),(923,123155504037921),(926,8486484121854327742506),(935,1396163716932059174),(936,3481963),(937,157240565883023),(946,3416435),(947,3449203),(952,869298094256513184),(958,86445280336765266870788128),(962,1121528813467205789),(969,15975628001107830374422),(973,74962293200719306162569384),(975,1116976278525190177),(980,1008911879848550464),(992,1859771),(999,981890282352754721),(1003,3357699280767576850446),(1005,7261716727097430492021553269448794),(1007,7583834129),(1013,117659959230487),(1017,8634112154473641828406),(1022,292760366205845518),(1028,105563586494497),(1041,10552519497145412935712),(1044,105558485549103),(1061,1040432131183132718),(1076,58030837683970552075911182),(1079,1085491218140495905),(1088,11437499269896189689875),(1091,1085496168560468137),(1093,3481959),(1096,9150666051479267770566),(1102,96768164479022),(1107,123158188392481),(1108,1855549571292594208),(1111,9187514500331140153544),(1114,166578159304718),(1116,238050106335270),(1119,3481935),(1125,1121520016233603229),(1129,1008926176184057889),(1130,886401642377635721902182293551),(1133,3481903),(1138,819740904289173527),(1140,8597025012095827361942),(1142,123158188458017),(1144,9150593984536427307062),(1146,106114953125934),(1147,106114751733806),(1150,12953419929),(1155,1080969475833340048),(1160,3408064),(1162,1116998271174115361),(1165,8634112177563386011744),(1167,1008926173768187931),(1172,118211795427475),(1177,97318390079534),(1180,1013430876934512797),(1181,1085496168627437740),(1185,132506252378321),(1187,32340684347767820887670790),(1191,1396172513025081391),(1194,1117024664487215270),(1205,118211594215559),(1215,8634112159971199967296),(1219,1914056233065988110),(1221,106115020226720),(1222,123709555318944),(1227,12765664862997775466522),(1229,12886179873),(1232,1121520016703488160),(1236,9150638968851158327395),(1237,1121520016703504534),(1238,132503030800430),(1244,1288079524898250777),(1246,8486322008206566809616),(1255,842273747645841542),(1259,1585329197751697440),(1265,4362469408),(1267,1085494518957400233),(1268,1585333595798052896),(1269,10552519497145680920590),(1273,1499200),(1279,1121520017039089872),(1280,100954161428872561898864654),(1284,13208413754460270772294),(1290,105556270645270),(1292,1121520015696437393),(1296,157234525061137),(1299,129665780637790831972638742),(1302,131956428898385),(1303,96768433111086),(1304,15090724729618744590346),(1306,3210111812980367835146),(1307,8855473083357954695207),(1325,100065222246415),(1328,27506272508045244336586758),(1333,1085473625619013777),(1340,1085473625619144864),(1342,9187564043226314358984),(1348,102264245534735),(1357,1117015860943790113),(1368,127008761258150),(1370,136349106503695),(1380,136903762043084),(1386,170435510198327),(1396,13208413748962376736809),(1397,1288077325875019790),(1399,96768432914478),(1407,132504104607790),(1410,846825948315481241548315213846),(1412,1657386792259428400),(1413,157785287868463),(1418,123709890822301),(1420,1819489987075645487),(1437,1035946125889290383),(1444,968382784086392978),(1448,127008760782983),(1449,8486511180284925698087),(1450,1121528813870399654),(1453,1504258906229702670),(1465,56826413423925238221193362),(1467,136352328212647),(1468,1040455773099180166),(1473,119857237205085),(1487,16711688364),(1490,56826413423925238221193367),(1496,123159933321309),(1497,1179663),(1500,127558852501670),(1508,1085491220020134100),(1514,16108036313),(1521,15704219723),(1527,8486475169636828758150),(1533,132504104632497),(1535,157233317101590),(1551,74962293200719305290121384),(1553,15435751495),(1558,9150666051479267508390),(1560,136354877808745),(1564,103371644061172647422779414),(1568,106115557187752),(1569,1008927826593251472),(1570,842273747646120104),(1588,1008926170479853643),(1596,183623408468015),(1597,170430141227046),(1605,869297544030847121),(1617,1085497267669303441),(1620,123705595469969),(1631,123159664599129),(1651,222654258888719),(1660,1010267275345448851108805279782),(1666,3288653839),(1677,1288077325338148889),(1687,981902378725490711),(1701,108203104088588605979025455),(1705,123155772473377),(1706,869298093987930257),(1716,869293696008650897),(1729,465519862336850895076083253388),(1735,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7c2047ca89011d 0xe543a585550842 0x1eec51887bd16b6 0x2884064813301de) (w 0x175404787ab00f6 0x22fc253868f006e 0x23e41684f51116 0x17bc1ca86350309)) (q (w 0x23c06180790876 0x1a3c27a888b0c82 0x188c01b882d094e 0x23e2b6882c80f3) (w 0x328a064c5290c11 0x3240b580c3009e 0x23c021807300f6 0x1a3c114871300f2))) (q (q (w 0x10e01b882d094e 0x1a3c02182c31045 0xfc0198039094e 0xfe04c882d008e) (w 0x250c5e48063115d 0x10e26e803708b6 0x20a44f5841900d1 0x64341866d0116)) (q (w 0x17c407284b3071a 0xe404684dd007e 0x11c02182d4808f 0xe42f880e51356) (w 0x1df2021c08d007e 0x69c22540478032 0x22c02c8d1b10d2 0x11c27486830cda)))) (q (q (q (w 0xe400c86830cda 0x23401f8033008f 0x70a019c043105a 0x284188833903ee) (w 0xc3fc816f060e 0x5ca01fc0370b2a 0x12ac072838d1616 0x4b420c808b1356)) (q (w 0xfc07f84dd13fe 0xdc01c8033011a 0x10c023882c8087 0xe401f80cf0626) (w 0x1fe201fc08d0066 0xc15781c3060e 0xdc232894309d6 0x13c441680470072))) (q (q (w 0x11944a1810d09ba 0xcc01c808d007e 0xc4c4764033806e 0x640bb899b0f0a) (w 0xcc01b80030ff2 0x109437540038072 0xce42a87a30033 0x2c1461c83951b1d)) (q (w 0xe65138228806f 0x213c42b8c230b49 0x10e1978002807f 0x275c20781250a2d) (w 0x15543408a090ff2 0x129c347846d0e5a 0x213c0ac84f51116 0x1914001404790b6))))) (q (q (q (q (w 0x2d40ae821080b3 0x2b4039817107c6 0x71400f826f0462 0x161404f8a091612) (w 0x1a3c236875f0aaa 0x10c27a888b094e 0x7e42d8047109e 0xa031c375103d)) (q (w 0xb3400140698596 0x2361b0800280f3 0xa047c6430005 0x51c001407f80fe) (w 0x3260a180028133 0xa065c13f0005 0xd7c00140cf868a 0x38e09d800281ab))) (q (q (w 0xa075c3470005 0xd0c00140ef8472 0x3fe100800281e3 0xa049c0930005) (w 0xb3c001410586ba 0x4261a08002820f 0xa085c3630005 0x10c108410d94f2)) (q (w 0x46609b8002822f 0xa08fcb490005 0x2dcc0014121974a 0x4a65dc8002824b) (w 0xa096c1510005 0x3114001412f82ae 0x4de62080028267 0xa09dc7c10005)))) (q (q (q (w 0x10c1ab413d82f2 0x5060fa8002827f 0xa0a1cc8b0005 0x1c740014147843a) (w 0x55e0d8800282a3 0xa0b1c1db0005 0x784001416983be 0x5e6535800282eb)) (q (w 0xa0bfc8e90005 0x7ac0014185842e 0x2e00580028337 0xa0cec20b0005) (w 0x1b2c001419f8436 0x3a607480028347 0x2a2001c9cf0005 0x10c05140a98086))) (q (q (w 0x6ae02182c48147 0x122008c0430021 0x10c04a40498086 0x2e43f985fe8087) (w 0x5c204ac0f5016e 0x2de253868f00e6 0x2b4137835b103d 0x2b623686db016e)) (q (w 0x23c425f871f1099 0x213205bc82d093a 0x1a344b540b99352 0x9c44e8031018a) (w 0x132416441b18012 0x1f742028839099a 0xbc43f841b79706 0x384427409f813e)))))) (q (q (q (q (q (w 0x47608e884e81c3 0x1cf426483f50e4e 0x216c32889d702b2 0x13d43a8846d0e5a) (w 0x694315415990be 0x11c0ac41a18342 0x34bc01c404790be 0x92c05b84bf089a)) (q (w 0x217c02380b78042 0x2114114871310ae 0x2a441c4159811e 0x11e02388568153) (w 0x56602c820702b1 0xe040c4826f0319 0x7c3ee80d50342 0x2dc42f846d0e5a))) (q (q (w 0x8a43898857108a 0x28ba05bc85f011e 0x714454818984de 0xd2407582b3013e) (w 0x27e236806310b6 0x222c25386c90dc6 0x215c27a881f10be 0x2dc40f818b011e)) (q (w 0x3bc02c8159108a 0x7fa0acc0cf016f 0xe04137805501c2 0x7c3ee80d50342) (w 0x217c236875f0e5a 0x23c0ac812310ae 0xdda00fc059016e 0x25408b82310466)))) (q (q (q (w 0x14840b880f9008a 0x7c3fc8047103e 0x1b8c3478767011e 0x48c02c84a7098a) (w 0x20d200fc0ef016e 0x308c22840458fb6 0x23c268824b097e 0x16400f87f90496)) (q (w 0x1b7c051401f908a 0x1554025807d008f 0x20e44278857045a 0x129c347808f10b6) (w 0x13d43a882290e06 0x12e02c80ef0ff2 0x62c03380f311a5 0x16402587f901ae))) (q (q (w 0x217a00fc845003e 0x24ea025c0d5036e 0x11a05bc19f0352 0x213c42b822d0aaa) (w 0x1a3c25284f50ea2 0x1a3c03e8047894e 0x1fe441c80ef094e 0x3ba070c08f00b2)) (q (w 0x8a407e871307f6 0x1fe4074806711a6 0x23c07081770496 0x209a00fc059003e) (w 0x6441040338066 0x112427b40198f3a 0x199432b86f10a72 0x186425289e90dbe))))) (q (q (q (q (w 0x1a3c019801907ae 0x66236872d094e 0x5340d889ad0265 0x64003c185000e) (w 0x66030805d001e 0xce06580e30019 0x217c02e88a70031 0x7c01180590c76)) (q (w 0xe642e44019811e 0x1b7c25280a3010e 0x246c63480750496 0x20ec417883d1086) (w 0x13d434787510032 0x3bc02c808f094e 0xc4407f82128033 0x1bb41cc804680bb))) (q (q (w 0x213c42b88390846 0x186047805910b6 0x1734035852d0811 0xc1c03b81c30866) (w 0x30c0ba83e7001a 0x1c188805f0f3a 0x155417980a280d7 0x1b7c427807787ae)) (q (w 0x129442b80a387ae 0x1c0c253868f00d6 0x23c27a87510452 0xa9c22c80f680d7) (w 0x1294423882707f6 0x20e425286190146 0x1c4c390875100d6 0x13d4347872d0e06)))) (q (q (q (w 0x23c253846d0452 0x7c00c805900c2 0x11341eb84688033 0x36c03388d3072a) (w 0x129403b40618496 0x13d433687030ea2 0x20f463482290dbe 0x18400c883b105e)) (q (w 0x7c0118059011e 0x1c3440b401981de 0x5cc33d830a803f 0x19ea030c2290cda) (w 0xc5447a406780e6 0x20e408e885680d7 0x23c27a8751040e 0x7ec44e40a380b2))) (q (q (w 0xb5a06dc93b183e 0x18447240f385c6 0x186114866d02e6 0x2bbc47b81ed0135) (w 0x4760a481cc822f 0x2cec0e183150fd5 0x39c47b80550dfa 0x5cc072811d025a)) (q (w 0x8a4336811700e6 0x20b43f58036822f 0xb4018806b023e 0xb6004809b15de) (w 0x5cc08e806b0fd5 0x45c0168073004e 0x1c4c33680a310be 0x9e02c80190452))))))) (q (q (q (q (q (q (w 0x9c40f809f10ad 0x13d436d86c91116 0x217c047846d094e 0x2bfc05b40278146) (w 0xc61e2881e805b 0x9c01680b704de 0x9e04780a310be 0x19b44168aeb0ff1)) (q (w 0x9c077402d8452 0x13bc0a58bee804f 0x9a01bc4df087a 0x1bf4257409f819e) (w 0x207c0fc80308147 0x1cc01b8ab50162 0x5c441680e5006a 0x6424687f90a42))) (q (q (w 0x19b404f80270246 0x16404782290e42 0x7b430d814a8063 0x2bbc52d89ad006a) (w 0x5c4039816b0136 0x19b409180190a42 0x27c02c80310452 0x192a013c0ef004e)) (q (w 0x216c02b87db02ce 0x152c2a7850b0832 0x3f402c8039096e 0x92c0bb801901d2) (w 0x1c0c01380210ff2 0x23c27a888b0452 0x1cac032884e8063 0x21ba01ac24b10ae)))) (q (q (q (w 0xd201bc17700b6 0xc401b885f011e 0x362013c019004e 0x9c07740318192) (w 0xd603585ac804f 0x213a02bc0ff173d 0x153a02dc83907f6 0x1960bb854b04be)) (q (w 0x1940cf8b9f006d 0x1ae00c802701c2 0x12dc27887eb0071 0x64013806b00b2) (w 0x3bc07080210496 0xe65f18996804f 0xd24035c6a9103d 0x2de01180eb013f))) (q (q (w 0x11340b2822d0a05 0x1c84389824b00b6 0x81202dc8390452 0x3ba03dc07b084e) (w 0x7a064c08f008e 0x8c27a87510d52 0x366047802701de 0x38618080e50f25)) (q (w 0x324043867b027d 0x8c00f8237050e 0x9c07784f50ea2 0x1b8c06c835b011e) (w 0x13d43a8801f094e 0x23c01380ef0046 0x204006408785b6 0xa404381c2801b))))) (q (q (q (q (w 0x129c41c80ff01c2 0x8c27a8751003e 0x16410380ef00b6 0x21e047802710b6) (w 0x21c001800f0191 0x24c077883900b6 0x3e02c8027011e 0x28bc04082ff08fd)) (q (w 0x2dc08389e304de 0x8c077881f0042 0x2bbc03387dc80b7 0x174c014826f02a2) (w 0x70a033c34901c2 0x1f74046810b025e 0x129c075806702fa 0x20b2033c023103e))) (q (q (w 0x24cc099403f807e 0x2040014087817a 0x21e0438175145e 0x114033807b0f56) (w 0x3bc27a888b00b6 0x216c0478059001e 0x174013400f804e 0x19e1a486a880b7)) (q (w 0x13c43c78a190f59 0x60c0be818709da 0x3aa032c01900ca 0x6244f1406780ce) (w 0x207c032806705f2 0x8c007805b01de 0x34c60f400f804e 0x129a014c0ff0052)))) (q (q (q (w 0x1d4413406781c2 0x16fc39e88471066 0x217c10284190bda 0xc06d800700e6) (w 0xa4033806903c6 0x3fc0498059003e 0x1d440118037040e 0x6400780ef09ea)) (q (w 0x1da003c08f004e 0x20441eb84a50dbe 0x1c0c3368815102e 0x7e27a87510452) (w 0xd242e9826f0f35 0xbfc23f803e8053 0x41c0b481c50102 0x16400f802901d6))) (q (q (w 0xdc0478007024e 0x6400780ef0046 0x1b8c1ba4007804e 0x3ac1a484a7003e) (w 0x3bc0118037011e 0x16c013801900b2 0x5a2014c00f000e 0x1c02d802905f2)) (q (w 0x1482003c027001e 0x8a43368171002a 0x560678006801f 0xa618087530231) (w 0x5c4039824715dd 0x19b400a80070246 0x207c25386e30452 0xa201fc0270046)))))) (q (q (q (q (q (w 0x1f7407180cb001a 0x8c40f803f02fa 0x9c114866d000e 0x8c04080ac801b) (w 0x11fc02380448053 0x39401480030132 0x540918521001e 0x1c08384f51116)) (q (w 0xe013808f001a 0xc4022822d132d 0x222c00180210496 0x6411484f50e42) (w 0x1c09180270046 0x7a001c0ef011e 0x5c40398aef048e 0x1b8c114866d0046))) (q (q (w 0x48c02c80ef094e 0x8c0018037000e 0x64013808f002a 0x16403286988007) (w 0x9c011803f0042 0xc0038123011e 0x37c109400d81de 0x8a4336817100e6)) (q (w 0xdc02d83110246 0x640038003001a 0x2552001c0270046 0x98c0ce400781a6) (w 0x3604783390006 0x215c42280590095 0x55c0058770801f 0x23f4305400b8342)))) (q (q (q (w 0x3c02c800b1706 0x8a439880ff108a 0x83a005c00d011e 0x1b241f18073043e) (w 0x1643fc8113094e 0xc04783390016 0x3c400383808017 0xce4001800b02ee)) (q (w 0x1cc19f4007811e 0x2e02c8003041e 0x2ec0e182db0151 0x14f4448838d0016) (w 0xc2ec84b70992 0x16411487030672 0x1aa442f885b078a 0x207c4228025105a))) (q (q (w 0x2e003808f01fe 0x20e40dd84a50cc5 0x10f43ee835500fa 0xf143ef82370f56) (w 0x207c0f382290cda 0x2de2007c4a70dc6 0x3c416801595aa 0x1643fc806b10be)) (q (w 0xce4001800b10b6 0x2404784a70d92 0x1e003800d015e 0x8412580150ff1) (w 0x1b240068009000e 0x23c0018339094e 0x5f43ee400781de 0x207c35481510013))))) (q (q (q (q (w 0x4ec1a481e5026e 0x2e001800701d6 0x28b41df81a11761 0xe040d78d55108a) (w 0x1e40e180e70656 0x164114873101e6 0xc115800b0212 0x39c243400d800e)) (q (w 0x42400681770702 0x1c00580030456 0x3e05e8390801b 0xce40018b771859) (w 0x663a787f8802b 0x23c00680150015 0xb5c007809a801b 0x340df80bb0dfe))) (q (q (w 0x3bc003800b0006 0x5e42638844800f 0x582005c4190876 0x6d421f8c430802) (w 0x127c17a86d4801b 0x8a425387130d92 0x314221871b105a 0x250c2a285470926)) (q (w 0x22740e28575001a 0x7a40ce800b0722 0xba402c804f0bda 0x24ec18a859705d6) (w 0x3a457f81c3026e 0x3fc0038003110e 0x2e03f83390126 0x1c5a006c61b064d)))) (q (q (q (w 0x1f143d585ed1252 0x2114008805f0d82 0xc0c9819d1072 0x207c0a9807f0672) (w 0x1c02c804f001a 0x363fc885f0016 0x3e03f805900a2 0x1064053812b1071)) (q (w 0x1b042f68ca30fba 0x164006881f009e 0x3c03f800b000e 0x31ec682802c801b) (w 0x1fe425383c50d92 0x34416885f103e 0xdc01d400b8016 0x2c006c17701d2))) (q (q (w 0x27a005c00700fe 0x3ac00181dd026e 0xe42007c00b000e 0xb8c57783291aaa) (w 0x77457f80f3026e 0x460058003000e 0x9bc17881c5145d 0x217c25383c50d92)) (q (w 0x44159881f0ff2 0x23c006800b001e 0x33c003c0ef000e 0x207c08187f88017) (w 0xc54315400d894e 0x23d452d80b1108a 0x3e114873100aa 0xcc3ee86a3103d)))))))) (q (q (q (q (q (q (q (w 0x64c577826f001e 0x12340b8882d00e6 0x1c09180030a42 0x19b402c83390016) (w 0x129c37182290e42 0x98c019400f811e 0x1cc24440118006 0x5ec01c868b0f3a)) (q (w 0x1fe4125812301fa 0xd200ac2290e42 0x1f7400a813d00aa 0x3c19c800b0022) (w 0x266a008c007011e 0xce400882630066 0x3c0038003011e 0x5601b88a68023))) (q (q (w 0x4e200fc08f01d1 0x5429d80c301c6 0x5dc008801f006e 0x3bc0058007001e) (w 0x4ec0508954800f 0x2de2005c003000e 0x4cc0bf802f0332 0xce44f3857b04e6)) (q (w 0x28403f80ff0126 0x3e00180070016 0x212c00a80e507ed 0x5a4039826f0186) (w 0x8c007816d145e 0x1c00580a113e6 0x1fe2003c0ef0006 0x12ca005c4a71172)))) (q (q (q (w 0x100a007c57917aa 0x117c007857508ce 0x312007c541019a 0x652008c57917aa) (w 0x20b400780110aea 0x71419082e90016 0xc5c02c80790126 0x1fc19c81910386)) (q (w 0x2e00380ff0006 0xf8c3818a010615 0x69c03f8229108a 0x1cc048832100c2) (w 0x2c2c0889d071a 0xce40ce809300b2 0x3fc001800700fe 0x1d7c584885a8017))) (q (q (w 0x3e137846d108a 0x10f458a89390561 0x1e444dc879c8023 0x121200ac055029e) (w 0x16a400a8907001a 0x1d7c1ec84191342 0x8a423687f90cda 0x216c26e801104de)) (q (w 0x160c5bc8059001e 0x2c069857b1562 0x1fc19c81910386 0x2e07f8003000e) (w 0x1fe407e815b0905 0x160402c882d071a 0xce400180850326 0x25c422400d80fe))))) (q (q (q (q (w 0x15c40f818b001f 0x33c003800d0016 0x2bbc039802c8017 0x460a88124801b) (w 0x58428584051089 0x2b2426e84b700da 0x560858007095e 0x71425386c90031)) (q (w 0x2fc00a882d16f2 0x3ac09082b30bba 0x79400881c30216 0x2c001808f0672) (w 0x40403980008023 0x247c00d40018386 0x177425784b706e6 0x2ec400080eb0242))) (q (q (w 0xc19c81e50022 0x23c11487310016 0x414031400180b2 0xce40f283490386) (w 0x4625386e30006 0x3ac09085dd1355 0x2c00380010022 0x9040064001811e)) (q (w 0x79400081c301d6 0x2c001808f0672 0x461598018801b 0x20b45bc81c5001a) (w 0xce425380010d92 0x3aa000c003011e 0x2c00082e705c6 0x1cc0a08bb28003)))) (q (q (q (w 0x70c114866d02e2 0xc047833903ca 0x3600580010246 0x148407683190f89) (w 0x400687f90246 0x4ec5a84001800e 0x3aa006c0850136 0x7140a880118022)) (q (w 0x5612584a70d92 0x16b200cc0d70a75 0x6e0bb8143063e 0x70c00a8019018e) (w 0x23c19c81e516f2 0x2c00680010042 0x1f3a00ac003000e 0x1c8401980390036))) (q (q (w 0xce40f282290386 0x540918059011e 0x2c00680010496 0x4200ac003000e) (w 0x2de40e2824b011a 0x4600183390042 0x1b2400880970031 0x5418b881f094e)) (q (w 0xc005800d0002 0x2022008c08f000e 0xc5c00880330632 0x2c0068001002a) (w 0x60778003000e 0x2cc09080c10271 0x1b4c0fe83c314fa 0x8840a381c308f6)))))) (q (q (q (q (q (w 0xc04780ef0672 0x2ec4349852e8017 0xcc00988390a2a 0x12dc17180eb0246) (w 0x24ec5cf82150186 0x21400581c105ce 0xce402c81290442 0x40778595011e)) (q (w 0x6e2000c003000e 0x90c6c183a70146 0xc040bf80870212 0x72c18980230336) (w 0x16431b8ab104e6 0x28bc047833902de 0x284183805d01de 0x2e0008003000e))) (q (q (w 0x2c17d815101d5 0x4003805d0622 0x19ac0268a2c8017 0xc0404381b3074e) (w 0x2c40483f701ca 0x9cc0b78ab10b06 0x3bc04783390396 0x1cc18989f30046)) (q (w 0x29402e8a2f04de 0xc0508007060e 0x922005c00110b6 0x8c08a88ed034e) (w 0x28bc137831313e6 0x294005812300ba 0x40508007060e 0x20243fe400d8006)))) (q (q (q (w 0x8c0058123001a 0x9bc039831313e6 0xc1c052805d145e 0xc00080a1000e) (w 0x2c0fe81c28017 0xc44183805d145e 0xc00380010142 0x1fe4045806e8003)) (q (w 0x352a001c2070002 0x1e42788571862 0x1fe2005c7f910b6 0x222c0054007800e) (w 0x26e43e2400b89ea 0xc6c3fc88390fba 0x3608280d50386 0xacc3fc894f109d))) (q (q (w 0x8a4336800d01d6 0xc02c84c50cd2 0x28dc63d40038002 0x460248170801b) (w 0x285404588150fd2 0x1a0c33685ab0106 0x441f140138002 0x205a00ac08b0023)) (q (w 0x205440e87e911aa 0x427a888b0026 0x10400180010106 0x1a009c0010006) (w 0x92c3fc800d011e 0x131444586690026 0x52003c00109ea 0x2054341866d0b56))))) (q (q (q (q (w 0x3600080030fd2 0x1ecc41684e50965 0x14c07280ed01fa 0x18cc2c3838d002e) (w 0x73c0068817021e 0x1c00188150fd2 0x19dc00084f51116 0x19b400a400d8002)) (q (w 0x442487f50d06 0x4e2d58003001a 0x25407c8355128d 0x278c11286a904ee) (w 0x16943b280170086 0x206400988511222 0x343fa8849146e 0x1f4a006c0030002))) (q (q (w 0x73c4de8b53034e 0x5f40c38c7b0002 0x1fe4125881f0316 0xc00684c50cd2) (w 0x6ac2fd4003800e 0x251c00286110d72 0x7441f7818e800f 0x236c12e87330d02)) (q (w 0x19b4008400d89ea 0xadc17840118452 0x198c57481ba8027 0x3e410682090aaa) (w 0xf8c0cb8011012a 0x4c3b384f51116 0x22c2628669039e 0x199467c40138002)))) (q (q (q (w 0x25407c81f3041a 0x1d9c1f185df032e 0x222c0e7856b098a 0x2154045801589ea) (w 0x42ea80130172 0x23c3fc8013909e 0x155400a40178006 0x188c2ea808b0022)) (q (w 0x23c42780010023 0x164a001c003002e 0x741d881f30cca 0x562d2823504b6) (w 0x762001c0030ff1 0x19a412587f901fa 0xc4278001098a 0x88c18b800a8007))) (q (q (w 0x2e0018001011e 0x220200bc98709e9 0x71c37b401981ea 0x96c1f18209041a) (w 0x22c27a88db002e 0x1eea00bc2db0002 0x6e1f180ed0632 0x6c12a801919cd)) (q (w 0x5c18b88151632 0x2c00182db0026 0x211c00084c50cd2 0x440094003811e) (w 0x4001808f0016 0x19a463d40038ff2 0x213c0e7824b098a 0xe00080030ff2))))))) (q (q (q (q (q (w 0xe72005c00106ca 0x104c25283ad04ca 0x46116883918f2 0x2bac381856500b2) (w 0xf8c07c80f50002 0x2c04582290cda 0x2e3fc808f0002 0x19dc4f9401393e6)) (q (w 0x5e42d80010016 0x3ac12d81231169 0x2cc137823b0116 0x70c36982fd05f2) (w 0xc4406881c5060e 0x2c047833916aa 0x60200cc001002e 0xacc38480f70f52))) (q (q (w 0xc0400286650626 0x57400a81c503a2 0x1ac43b380e5016a 0x13142f8815505be) (w 0x204c40a897f094e 0x188c011808b102e 0x341288014800b 0x1ac405a855502ba)) (q (w 0x9c442b8015894e 0x278c0aa85f10c46 0x23c2ea884f0116 0x1604785d5000a) (w 0x22bc259841901b9 0x1f5200dc15f09ba 0x3ec0d380ab0cf6 0x1c0c41387a3072a)))) (q (q (q (w 0x17c40aa80b50452 0x6c00a80010116 0x394138827d109e 0x8c2f8815513c6) (w 0x23c4f9808b0c46 0x6400280010baa 0x1600b800b0002 0x22c11685510021)) (q (w 0x19b42b280590023 0x55405a82290e06 0x23c24a80010be2 0x20b465f87148033) (w 0x27cc00c884510be 0x5c2b280050baa 0x6b408d40198016 0x15943d580890022))) (q (q (w 0x2d411487030cda 0x278c13e85f102aa 0x6404780590026 0x52008c0170002) (w 0x2154426864904e2 0x129c04581550be2 0x16941cc8006802b 0x9dc0ae800d04a2)) (q (w 0x215c324855504e2 0x55405a8015109e 0x1754176808b0be2 0x13143b384a70dc6) (w 0x5c005808f0002 0x1600980050022 0x12ec51a841d0fad 0xa9c04584830546))))) (q (q (q (q (w 0x216c42f844d061a 0x1c84389866d1072 0x92c3fc80fd0452 0x354c0a181c2800f) (w 0x35a439b400b82ee 0xc5c005831f0346 0x75c5ff400d82ee 0x2632008c2290cda)) (q (w 0xf0c2c684410056 0x44465831f034e 0x5dc40f831d001a 0x8a438987f901fa) (w 0x16400080050496 0x40028059000e 0x62c1b6800e801b 0x3402c8007000a))) (q (q (w 0x2a003c0050002 0xc24156831b1316 0x2fea005c1771aa6 0x2c0bc81a30a2a) (w 0x4340a2400b82ee 0x165c0b1400d82ee 0xca41748071162a 0x68c30d83850552)) (q (w 0x2c088800d01aa 0x440f810d007a 0x2e003800502ee 0x36000859502c5) (w 0x298415d83f109f9 0x2452007c397146a 0x12ec54d879f0c36 0x4d4241800d001e)))) (q (q (w 0xc3438187210262 0xdfc114868b089a 0x2c1b6808b00b2 0x1fe407e8001000e) (w 0x2003c0050496 0x1c0018123013a 0x1e4f98003800a 0x12005c0230075)) (q (w 0x32a43d540098012 0x240c3824b0236 0xc00080070016 0xef000a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h62 h79 h92 h95 h123 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4056,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1944 98),(R u125 Z2943 125)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1192,(R u98 Z2148 98),Z3445⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3684⟩,⟨(R u15 Z782 15),(R (R Z1656 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u39 Z2018 39),(R (R Z3017 u114 114) u126 126)⟩,⟨Z394,Z1222,(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨Z613,(R u92 Z1440 92),Z2357,Z3739⟩,⟨Z815,Z1781,Z2691,Z3912⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,(R u82 Z1113 82),(R Z2060 u103 103),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z443 65),Z1251,Z2230,Z3574⟩,⟨Z653,(R u125 Z1480 125),(R Z2460 u47 47),Z3789⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2756,Z3937⟩⟩,⟨⟨Z276,Z1158,Z2102,Z3324⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),Z2257,Z3618⟩,⟨Z722,Z1532,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨Z960,Z1887,Z2897,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z1955,(R u125 Z2957 125)⟩,⟨(R u39 Z319 39),Z1202,(R u98 Z2157 98),Z3463⟩,⟨Z558,(R u92 Z1425 92),(R Z2324 u111 111),Z3703⟩,⟨(R u15 Z786 15),(R u98 Z1739 98),Z2655,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1072 u81 81),Z2025,(R Z3092 u59 59)⟩,⟨Z403,Z1226,Z2211,Z3538⟩,⟨(R u15 Z621 15),(R u92 Z1444 92),Z2368,Z3749⟩,⟨Z819,(R (R Z1795 u97 97) u103 103),(R Z2699 u114 114),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2070,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z450 65),(R Z1260 u17 17),Z2235,Z3579⟩,⟨(R Z665 u79 79),Z1500,(R (R Z2482 u111 111) u128 128),Z3794⟩,⟨Z924,(R u98 Z1839 98),Z2782,Z3945⟩⟩,⟨⟨Z288,(R (R Z1179 u95 95) u119 119),(R Z2115 u97 97),Z3333⟩,⟨Z515,(R u92 (R u82 Z1328 82) 92),Z2262,Z3633⟩,⟨(R u15 Z729 15),(R Z1548 u126 126),(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨(R Z964 u81 81),Z1905,(R (R Z2907 u119 119) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4069,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1044 u17 17),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2969⟩,⟨(R (R Z348 u79 79) u103 103),Z1211,(R u98 Z2163 98),Z3488⟩,⟨Z569,(R u92 Z1429 92),Z2333,Z3721⟩,⟨Z791,(R u39 Z1752 39),(R Z2671 u50 50),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z2052,(R (R Z3096 u28 28) u59 59)⟩,⟨(R u1 Z411 1),Z1234,(R Z2220 u123 123),Z3543⟩,⟨(R u15 Z631 15),Z1452,(R Z2379 u126 126),Z3762⟩,⟨Z823,(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1130,Z2080,(R u63 Z3272 63)⟩,⟨Z471,Z1277,Z2242,Z3595⟩,⟨(R Z670 u79 79),Z1506,(R Z2487 u128 128),Z3806⟩,⟨Z936,Z1852,(R (R Z2804 u114 114) u126 126),Z3952⟩⟩,⟨⟨(R Z296 u66 66),Z1184,(R u34 Z2122 34),Z3341⟩,⟨Z520,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2268,Z3641⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1627 u28 28) u31 31),Z2623,Z3854⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),(R Z2911 u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,Z2011,Z2995⟩,⟨Z386,Z1215,Z2179,Z3496⟩,⟨(R u92 Z597 92),(R u92 Z1436 92),Z2344,Z3733⟩,⟨Z795,(R u39 Z1765 39),Z2680,Z3903⟩⟩,⟨⟨⟨Z172,(R (R Z4132 u62 62) u126 126),Z172,Z172⟩,(R u18 Z1089 18),Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1242,Z2224,Z3559⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),Z2453,Z3773⟩,⟨(R Z828 u79 79),(R u34 Z1815 34),(R u125 Z2735 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4163,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2089 u33 33),Z3318⟩,⟨Z491,(R Z1286 u81 81),Z2253,Z3613⟩,⟨Z718,(R Z1526 u62 62),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3816⟩,⟨Z948,(R u39 Z1867 39),Z2878,Z3958⟩⟩,⟨⟨(R u15 Z308 15),Z1188,(R u34 Z2134 34),Z3432⟩,⟨(R u15 Z529 15),(R u92 Z1369 92),Z2276,Z3670⟩,⟨(R u15 Z778 15),(R (R Z1631 u28 28) u31 31),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),(R (R Z4049 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4059,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z1948 98),Z2946⟩,⟨(R u39 Z316 39),Z1197,(R u98 Z2151 98),Z3458⟩,⟨Z547,(R u92 Z1421 92),(R (R Z2302 u47 47) u61 61),Z3686⟩,⟨(R u15 Z783 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R u39 Z2019 39),Z3071⟩,⟨Z400,Z1223,(R (R Z2196 u47 47) u59 59),Z3519⟩,⟨Z618,(R u92 Z1441 92),Z2359,Z3741⟩,⟨Z816,Z1792,Z2692,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),Z2064,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z446 65),Z1254,Z2231,Z3575⟩,⟨Z654,(R u125 Z1482 125),Z2472,Z3791⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),Z2757,Z3938⟩⟩,⟨⟨Z281,(R Z1176 u95 95),Z2103,Z3325⟩,⟨(R Z510 u66 66),(R u92 (R u82 Z1316 82) 92),Z2258,Z3619⟩,⟨Z723,Z1534,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨Z961,(R (R Z1900 u97 97) u103 103),Z2898,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,(R u39 Z1962 39),(R Z2962 u123 123)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1205,(R u98 Z2158 98),Z3464⟩,⟨(R Z559 u79 79),(R u92 Z1426 92),Z2329,Z3706⟩,⟨(R u15 Z787 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1074 u81 81),Z2028,(R (R Z3093 u28 28) u59 59)⟩,⟨Z404,Z1227,(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨(R u15 Z622 15),(R u92 Z1445 92),Z2370,Z3756⟩,⟨Z820,Z1799,Z2700,(R (R Z3917 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4155,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),Z2074,(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),Z1262,Z2236,Z3591⟩,⟨(R Z666 u79 79),Z1501,(R (R Z2484 u111 111) u128 128),Z3800⟩,⟨Z926,(R u98 Z1840 98),Z2783,Z3946⟩⟩,⟨⟨Z289,(R (R Z1180 u95 95) u119 119),(R Z2116 u97 97),Z3335⟩,⟨(R u15 Z517 15),(R u92 (R u82 Z1329 82) 92),Z2265,Z3635⟩,⟨(R u15 Z735 15),(R Z1551 u126 126),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),(R Z2908 u119 119),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1046 u17 17),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2990 u50 50) u62 62)⟩,⟨Z353,Z1212,Z2166,Z3489⟩,⟨Z572,(R u92 Z1430 92),Z2336,Z3722⟩,⟨Z792,Z1754,(R Z2673 u50 50),Z3900⟩⟩,⟨⟨⟨Z146,Z4128,Z146,Z146⟩,(R u18 Z1081 18),Z2053,(R u92 Z3112 92)⟩,⟨(R u1 Z414 1),Z1235,(R (R Z2221 u111 111) u123 123),Z3545⟩,⟨(R u15 Z632 15),Z1453,(R Z2380 u126 126),Z3763⟩,⟨(R Z824 u79 79),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4159,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,Z2083,(R u63 Z3273 63)⟩,⟨Z472,(R Z1282 u81 81),Z2247,Z3596⟩,⟨Z671,Z1508,Z2488,Z3809⟩,⟨Z937,(R u39 Z1854 39),(R (R Z2805 u114 114) u126 126),Z3955⟩⟩,⟨⟨Z300,Z1185,(R u34 Z2125 34),Z3412⟩,⟨Z522,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2269,Z3644⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1628 u28 28) u31 31),Z2624,Z3858⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z2912,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R u39 Z2013 39),Z3007⟩,⟨Z387,Z1216,Z2185,Z3498⟩,⟨(R u92 Z603 92),(R u92 Z1437 92),(R Z2354 u62 62),Z3735⟩,⟨Z796,Z1766,Z2681,Z3907⟩⟩,⟨⟨⟨Z176,Z4135,Z176,Z176⟩,(R u82 Z1103 82),Z2057,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u1 Z423 1),Z1245,Z2226,Z3560⟩,⟨Z650,(R (R Z1470 u31 31) u61 61),(R Z2456 u47 47),Z3774⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),(R u125 Z2744 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4164 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z2091,Z3319⟩,⟨Z497,Z1288,Z2254,Z3614⟩,⟨Z719,Z1527,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3817⟩,⟨Z949,(R u39 Z1868 39),(R Z2880 u55 55),Z3959⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1189,(R u34 Z2135 34),Z3434⟩,⟨(R u15 Z530 15),(R u92 Z1370 92),Z2294,Z3680⟩,⟨(R u15 Z779 15),(R u92 Z1643 92),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4060,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R u125 Z2955 125)⟩,⟨(R u15 Z317 15),Z1199,(R u98 Z2152 98),Z3460⟩,⟨Z548,(R u92 Z1423 92),(R u125 Z2308 125),Z3688⟩,⟨(R u15 Z784 15),(R u98 Z1735 98),Z2652,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u39 Z2020 39),Z3083⟩,⟨Z401,Z1224,Z2198,Z3524⟩,⟨(R u15 Z619 15),(R u92 Z1442 92),Z2362,Z3742⟩,⟨Z817,(R (R Z1793 u97 97) u103 103),(R Z2696 u114 114),Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4140 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2065,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z447 65),(R Z1256 u17 17),Z2232,Z3577⟩,⟨Z663,(R u125 Z1493 125),Z2476,Z3792⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2778 u50 50) u62 62),(R (R Z3939 u62 62) u126 126)⟩⟩,⟨⟨Z283,(R (R Z1177 u95 95) u119 119),Z2106,Z3327⟩,⟨Z512,(R u82 Z1319 82),Z2259,Z3620⟩,⟨(R u15 Z725 15),Z1538,Z2594,Z3835⟩,⟨Z962,(R (R Z1901 u97 97) u103 103),Z2904,(R (R Z4033 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4064 u62 62) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1039,(R u39 Z1965 39),Z2965⟩,⟨Z329,Z1208,(R u98 Z2160 98),Z3465⟩,⟨(R Z560 u79 79),(R u92 Z1427 92),Z2330,Z3718⟩,⟨Z788,Z1746,Z2665,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4123 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1075 u81 81),Z2031,(R (R Z3094 u28 28) u59 59)⟩,⟨Z405,Z1228,(R Z2218 u111 111),Z3540⟩,⟨Z628,(R u92 Z1446 92),(R Z2376 u126 126),Z3758⟩,⟨Z821,(R u34 Z1800 34),Z2710,Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,Z2076,(R u63 Z3270 63)⟩,⟨Z455,Z1267,Z2240,Z3593⟩,⟨(R Z667 u79 79),Z1502,(R (R Z2485 u111 111) u128 128),Z3803⟩,⟨Z934,(R u98 Z1841 98),Z2795,Z3950⟩⟩,⟨⟨Z293,(R (R Z1181 u95 95) u119 119),Z2117,Z3337⟩,⟨(R u15 Z518 15),Z1341,Z2266,Z3637⟩,⟨(R (R u15 Z746 15) u47 47),Z1606,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u17 17),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2991 u50 50) u62 62)⟩,⟨Z363,Z1213,Z2170,Z3493⟩,⟨(R Z588 u28 28),(R u92 Z1432 92),Z2338,Z3724⟩,⟨Z793,(R u39 Z1763 39),Z2678,Z3901⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,(R u18 Z1083 18),Z2054,(R u92 Z3113 92)⟩,⟨(R u1 Z417 1),Z1236,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨(R u15 Z633 15),Z1455,Z2435,Z3764⟩,⟨(R Z825 u79 79),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,(R Z2086 u33 33),(R u63 Z3274 63)⟩,⟨(R Z484 u2 2),(R Z1283 u81 81),Z2250,Z3602⟩,⟨Z694,Z1512,Z2499,Z3810⟩,⟨(R Z940 u17 17),(R u39 Z1855 39),Z2859,Z3956⟩⟩,⟨⟨(R u15 Z302 15),Z1186,(R u34 Z2128 34),Z3417⟩,⟨(R u15 Z524 15),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2273,Z3665⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1629 u28 28) u31 31),Z2630,Z3860⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2920,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R u39 Z2014 39),(R (R Z3013 u114 114) u126 126)⟩,⟨Z388,Z1217,(R (R Z2191 u47 47) u59 59),Z3500⟩,⟨(R u92 Z605 92),(R u92 Z1438 92),(R Z2355 u62 62),Z3737⟩,⟨Z797,(R Z1770 u33 33),Z2682,Z3908⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4136,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),(R Z2058 u103 103),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u1 Z424 1),Z1247,Z2228,Z3561⟩,⟨Z651,(R (R Z1471 u31 31) u61 61),(R Z2458 u47 47),Z3786⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R Z2749 u119 119),Z3935⟩⟩,⟨⟨⟨Z244,(R (R Z4166 u62 62) u126 126),Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),Z2093,Z3321⟩,⟨Z498,(R u18 Z1293 18),Z2255,Z3616⟩,⟨Z720,Z1528,Z2525,Z3823⟩,⟨Z950,Z1872,(R Z2883 u55 55),(R (R Z3960 u62 62) u126 126)⟩⟩,⟨⟨(R u39 Z310 39),Z1190,(R u34 Z2137 34),Z3437⟩,⟨(R u15 Z531 15),(R u92 Z1375 92),(R (R Z2297 u47 47) u61 61),Z3682⟩,⟨(R u15 Z780 15),(R u92 Z1644 92),(R Z2644 u123 123),Z3868⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u98 Z1950 98),(R u125 Z2956 125)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1200,(R u98 Z2154 98),Z3462⟩,⟨Z554,(R u92 Z1424 92),(R u125 Z2321 125),Z3697⟩,⟨(R u15 Z785 15),(R u98 Z1736 98),Z2654,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1071 u81 81),(R u39 Z2021 39),Z3085⟩,⟨Z402,Z1225,Z2205,Z3536⟩,⟨(R u15 Z620 15),(R u92 Z1443 92),Z2364,Z3745⟩,⟨Z818,(R (R Z1794 u97 97) u103 103),(R Z2697 u114 114),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4153,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),Z2067,(R (R u125 Z3175 125) u126 126)⟩,⟨(R u65 Z449 65),(R Z1259 u17 17),Z2233,Z3578⟩,⟨Z664,(R Z1494 u95 95),Z2479,Z3793⟩,⟨Z922,(R u98 Z1838 98),(R (R Z2779 u50 50) u62 62),Z3944⟩⟩,⟨⟨Z287,(R Z1178 u119 119),(R Z2112 u97 97),Z3328⟩,⟨(R u15 Z513 15),(R u92 (R u82 Z1325 82) 92),Z2261,Z3632⟩,⟨(R u15 Z726 15),Z1540,Z2604,Z3837⟩,⟨Z963,(R (R Z1904 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z1043,(R u39 Z1971 39),Z2968⟩,⟨Z332,Z1210,(R u98 Z2161 98),Z3467⟩,⟨Z565,(R u92 Z1428 92),Z2331,Z3719⟩,⟨Z789,(R u39 Z1751 39),(R Z2670 u50 50),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2051,(R (R Z3095 u28 28) u59 59)⟩,⟨Z406,Z1231,(R (R Z2219 u111 111) u123 123),Z3542⟩,⟨(R u15 Z630 15),Z1447,(R Z2378 u126 126),Z3760⟩,⟨Z822,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4157 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,Z2077,(R u63 Z3271 63)⟩,⟨Z460,Z1273,Z2241,Z3594⟩,⟨(R Z668 u79 79),Z1503,(R (R Z2486 u111 111) u128 128),Z3805⟩,⟨Z935,Z1850,(R (R Z2801 u114 114) u126 126),Z3951⟩⟩,⟨⟨(R Z295 u66 66),Z1182,(R u34 Z2119 34),Z3339⟩,⟨(R u15 Z519 15),Z1355,Z2267,Z3639⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1620,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2994⟩,⟨Z372,Z1214,Z2174,Z3495⟩,⟨(R Z590 u28 28),(R u92 Z1433 92),Z2342,Z3726⟩,⟨Z794,(R u39 Z1764 39),Z2679,Z3902⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,(R u18 Z1087 18),Z2055,(R u92 Z3117 92)⟩,⟨(R u1 Z420 1),Z1239,Z2223,Z3553⟩,⟨(R u15 Z634 15),Z1464,Z2446,Z3765⟩,⟨(R Z826 u79 79),(R u34 Z1812 34),(R u125 Z2731 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4161 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2088 u33 33),Z3317⟩,⟨Z486,(R Z1285 u81 81),Z2252,Z3603⟩,⟨Z715,(R Z1525 u62 62),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813⟩,⟨(R Z941 u17 17),(R u39 Z1866 39),Z2872,Z3957⟩⟩,⟨⟨(R u15 Z305 15),Z1187,(R u34 Z2131 34),Z3424⟩,⟨(R u15 Z525 15),(R (R Z1367 u31 31) u59 59),Z2275,Z3668⟩,⟨Z777,(R Z1630 u31 31),Z2636,Z3861⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1932 98),Z2922,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4078 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R u39 Z2016 39),(R (R Z3016 u114 114) u126 126)⟩,⟨Z393,Z1218,(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨(R u92 Z607 92),(R u92 Z1439 92),Z2356,Z3738⟩,⟨Z814,Z1780,Z2690,Z3909⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4137,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R Z2059 u103 103),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z440 65),Z1248,Z2229,Z3572⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),(R Z2459 u47 47),Z3787⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2753,Z3936⟩⟩,⟨⟨⟨Z275,(R (R Z4167 u62 62) u126 126),Z275,Z275⟩,Z1156,Z2094,Z3323⟩,⟨(R Z506 u66 66),(R u18 Z1297 18),Z2256,Z3617⟩,⟨Z721,Z1529,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨Z952,(R Z1877 u33 33),(R Z2884 u55 55),Z4019⟩⟩,⟨⟨(R u15 Z314 15),Z1191,(R u98 Z2145 98),Z3439⟩,⟨Z536,Z1381,(R (R Z2299 u47 47) u61 61),Z3683⟩,⟨(R u15 Z781 15),(R u92 Z1649 92),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
