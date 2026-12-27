import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577048 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 24025825318) (lf 141838208024582) (lf 141838208024582)) (node (lf 1482925) (lf 3293443) (lf 1482925) (lf 1482925)) (node (lf 3959840787) (lf 3424627) (lf 3959840787) (lf 3959840787)) (lf 1712209)) (node (node (lf 96217938927759) (lf 62129722712141) (lf 96217938927759) (lf 96217938927759)) (node (lf 58827026571307) (lf 3260709) (lf 58827026571307) (lf 58827026571307)) (node (lf 466997) (lf 3506559) (lf 466997) (lf 466997)) (lf 6241820755)) (node (node (lf 32437673615379) (lf 7852548147) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094009387) (lf 3178821) (lf 4094009387) (lf 4094009387)) (node (lf 8389107771) (lf 128653330300956) (lf 8389107771) (lf 8389107771)) (lf 1558295504352788506)) (node (node (lf 1288047087694594070) (lf 139104597410012) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 96768768688270) (lf 3375457) (lf 96768768688270) (lf 96768768688270)) (node (lf 7181279307) (lf 1785946) (lf 7181279307) (lf 7181279307)) (lf 139103053766813))) (node (node (node (lf 5033287691) (lf 7584161833) (lf 5033287691) (lf 5033287691)) (node (lf 3154436103) (lf 3514795) (lf 3154436103) (lf 3154436103)) (node (lf 4094107701) (lf 3252619) (lf 4094107701) (lf 4094107701)) (lf 7583965257)) (node (node (lf 5570256915) (lf 139104396091627) (lf 5570256915) (lf 5570256915)) (node (lf 58827026554891) (lf 3244331) (lf 58827026554891) (lf 58827026554891)) (node (lf 33539064487979) (lf 119856431841296) (lf 33539064487979) (lf 33539064487979)) (lf 5973368855)) (node (node (lf 85232590957988797898440714) (lf 203417436438578) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12684992683) (lf 3342661) (lf 12684992683) (lf 12684992683)) (node (lf 139100905906333) (lf 119857371365406) (lf 139100905906333) (lf 139100905906333)) (lf 14765744282)) (node (node (lf 10671571086) (lf 1139544861982818492) (lf 10671571086) (lf 10671571086)) (node (lf 3288719405) (lf 3457383) (lf 3288719405) (lf 3288719405)) (node (lf 5436448843) (lf 2064508) (lf 5436448843) (lf 5436448843)) (lf 12987084341976316444704))) (node (node (node (lf 95118293082253) (lf 1630362445917470762) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670247) (lf 3244315) (lf 3288670247) (lf 3288670247)) (node (lf 16443220149) (lf 3375485) (lf 16443220149) (lf 16443220149)) (lf 62128917192721)) (node (node (lf 2080563207) (lf 1974385) (lf 2080563207) (lf 2080563207)) (node (lf 10994736881380184383498) (lf 3211569) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1414162721943142426) (lf 138548129792016) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1777753)) (node (node (lf 120409073901723) (lf 1675407238955171892) (lf 120409073901723) (lf 120409073901723)) (node (lf 8707709976289488486540) (lf 3457359) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 3825606689) (lf 138549069316126) (lf 3825606689) (lf 3825606689)) (lf 53332555816989)) (node (node (lf 2214846489) (lf 1056893) (lf 2214846489) (lf 2214846489)) (node (lf 7583703081) (lf 3457387) (lf 7583703081) (lf 7583703081)) (node (lf 7315529805) (lf 138553095848026) (lf 7315529805) (lf 7315529805)) (lf 123709823844560))) (node (node (node (lf 3154255887) (lf 15839617194) (lf 3154255887) (lf 3154255887)) (node (lf 7046832169) (lf 3490079) (lf 7046832169) (lf 7046832169)) (node (lf 170428060811286) (lf 3383707) (lf 170428060811286) (lf 170428060811286)) (lf 745555)) (node (node (lf 1269787) (lf 13577380161132188794928) (lf 1269787) (lf 1269787)) (node (lf 128655344107691) (lf 3350935) (lf 128655344107691) (lf 128655344107691)) (node (lf 1548349) (lf 102265050841116) (lf 1548349) (lf 1548349)) (lf 1794139)) (node (node (lf 85837127663781805736280084) (lf 2072701) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1360113478899417102) (lf 3490135) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1441222253261226016) (lf 123157785346106) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 53332555702301)) (node (node (lf 6509830173) (lf 3162371) (lf 6509830173) (lf 6509830173)) (node (lf 132503030849705) (lf 3375473) (lf 132503030849705) (lf 132503030849705)) (node (lf 22415016010) (lf 131957099724906) (lf 22415016010) (lf 22415016010)) (lf 15101264080)))) (node (node (node (node (lf 1543626759) (lf 24025776166) (lf 1543626759) (lf 1543626759)) (node (lf 12081004712) (lf 3326211) (lf 12081004712) (lf 12081004712)) (node (lf 483379) (lf 3277173) (lf 483379) (lf 483379)) (lf 6510223437)) (node (node (lf 1543675923) (lf 62129722712109) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 3309861) (lf 58827831877675) (lf 58827831877675)) (node (lf 466985) (lf 3539327) (lf 466985) (lf 466985)) (lf 7852433491)) (node (node (lf 32437673615371) (lf 6644457523) (lf 32437673615371) (lf 32437673615371)) (node (lf 3288702989) (lf 3195205) (lf 3288702989) (lf 3288702989)) (node (lf 8389107765) (lf 138548935098396) (lf 8389107765) (lf 8389107765)) (lf 1802459)) (node (node (lf 1288047087694594062) (lf 139104597409980) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 96768768655502) (lf 3490145) (lf 96768768655502) (lf 96768768655502)) (node (lf 7181393995) (lf 1835104) (lf 7181393995) (lf 7181393995)) (lf 139103322218653))) (node (node (node (lf 2885902347) (lf 1621357445551554600) (lf 2885902347) (lf 2885902347)) (node (lf 385063) (lf 3547567) (lf 385063) (lf 385063)) (node (lf 3825639445) (lf 3449251) (lf 3825639445) (lf 3825639445)) (lf 7584096337)) (node (node (lf 1237015) (lf 139104396091565) (lf 1237015) (lf 1237015)) (node (lf 58827831861259) (lf 3309867) (lf 58827831861259) (lf 58827831861259)) (node (lf 1414163272303001642) (lf 123154966773776) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 22951952466)) (node (node (lf 102815008792731) (lf 203416228479026) (lf 102815008792731) (lf 102815008792731)) (node (lf 15906218155) (lf 3162443) (lf 15906218155) (lf 15906218155)) (node (lf 4094107697) (lf 123155906297886) (lf 4094107697) (lf 4094107697)) (lf 1794202)) (node (node (lf 10671538318) (lf 3129472) (lf 10671538318) (lf 10671538318)) (node (lf 3288719401) (lf 3506535) (lf 3288719401) (lf 3288719401)) (node (lf 6241755211) (lf 123159932829786) (lf 6241755211) (lf 6241755211)) (lf 12987084341976316379168))) (node (node (node (lf 1171471) (lf 1630362445917274154) (lf 1171471) (lf 1171471)) (node (lf 3825541159) (lf 3277083) (lf 3825541159) (lf 3825541159)) (node (lf 3825623079) (lf 3391869) (lf 3825623079) (lf 3825623079)) (lf 132506252353681)) (node (node (lf 2080563207) (lf 62129722499121) (lf 2080563207) (lf 2080563207)) (node (lf 102816082665643) (lf 3522871) (lf 102816082665643) (lf 102816082665643)) (node (lf 103366643761306) (lf 1245208) (lf 103366643761306) (lf 103366643761306)) (lf 6510288981)) (node (node (lf 102265185861787) (lf 2007273) (lf 102265185861787) (lf 102265185861787)) (node (lf 26941189349415) (lf 3490127) (lf 26941189349415) (lf 26941189349415)) (node (lf 1441222253529727024) (lf 1425454) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 68725987057749)) (node (node (lf 6509830175) (lf 8657969249) (lf 6509830175) (lf 6509830175)) (node (lf 7583703057) (lf 3506539) (lf 7583703057) (lf 7583703057)) (node (lf 5436448781) (lf 128657893703776) (lf 5436448781) (lf 5436448781)) (lf 123709823844560))) (node (node (node (lf 2080497675) (lf 1925290) (lf 2080497675) (lf 2080497675)) (node (lf 11879653543) (lf 3178789) (lf 11879653543) (lf 11879653543)) (node (lf 170428060712982) (lf 3408255) (lf 170428060712982) (lf 170428060712982)) (lf 6107586579)) (node (node (lf 17044376608779) (lf 132506990739664) (lf 17044376608779) (lf 17044376608779)) (node (lf 128655344124075) (lf 3375425) (lf 128655344124075) (lf 128655344124075)) (node (lf 4094124085) (lf 1277980) (lf 4094124085) (lf 4094124085)) (lf 50033349713947)) (node (node (lf 85837127663781805736280076) (lf 14020102025498824900668) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1360113478899384334) (lf 3391835) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 178126521466952) (lf 128655343566906) (lf 178126521466952) (lf 178126521466952)) (lf 68725987057693)) (node (node (lf 6509830161) (lf 3187075) (lf 6509830161) (lf 6509830161)) (node (lf 132503030849681) (lf 3457393) (lf 132503030849681) (lf 132503030849681)) (node (lf 183623811153934) (lf 138554169589866) (lf 183623811153934) (lf 183623811153934)) (lf 876643)))) (node (node (node (node (lf 2617368583) (lf 1908841) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 3350935) (lf 1368103) (lf 1368103)) (node (lf 417811) (lf 3309941) (lf 417811) (lf 417811)) (lf 7583965261)) (node (node (lf 3422740499) (lf 68726792478765) (lf 3422740499) (lf 3422740499)) (node (lf 32438747488267) (lf 3326245) (lf 32438747488267) (lf 32438747488267)) (node (lf 466969) (lf 85771570872336) (lf 466969) (lf 466969)) (lf 5973385237)) (node (node (lf 50031738740763) (lf 203417436569682) (lf 50031738740763) (lf 50031738740763)) (node (lf 7315267629) (lf 3227973) (lf 7315267629) (lf 7315267629)) (node (lf 8389107741) (lf 102265185058846) (lf 8389107741) (lf 8389107741)) (lf 14765744282)) (node (node (lf 1288047087694561294) (lf 139104597278908) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 96218677297294) (lf 3514795) (lf 96218677297294) (lf 96218677297294)) (node (lf 7181262859) (lf 1917034) (lf 7181262859) (lf 7181262859)) (lf 138553499295900))) (node (node (node (lf 5033385995) (lf 16175145129) (lf 5033385995) (lf 5033385995)) (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 7852204085) (lf 3187075) (lf 7852204085) (lf 7852204085)) (lf 6510223377)) (node (node (lf 2080563219) (lf 131957302050988) (lf 2080563219) (lf 2080563219)) (node (lf 10994520702001000833034) (lf 3457327) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1414163272303001626) (lf 128652524994576) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 22951952406)) (node (node (lf 120407194837147) (lf 2007157) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685025453) (lf 3408207) (lf 12685025453) (lf 12685025453)) (node (lf 4094107681) (lf 128653464518686) (lf 4094107681) (lf 4094107681)) (lf 1810525)) (node (node (lf 2214846493) (lf 8658067569) (lf 2214846493) (lf 2214846493)) (node (lf 7583703087) (lf 3211625) (lf 7583703087) (lf 7583703087)) (node (lf 7315497035) (lf 128657491050586) (lf 7315497035) (lf 7315497035)) (lf 12987084341976047943712))) (node (node (node (lf 1140973575) (lf 1630361895557480490) (lf 1140973575) (lf 1140973575)) (node (lf 7046766631) (lf 3293467) (lf 7046766631) (lf 7046766631)) (node (lf 3422871575) (lf 3416479) (lf 3422871575) (lf 3422871575)) (lf 6107603027)) (node (node (lf 253975) (lf 62129454063665) (lf 253975) (lf 253975)) (node (lf 129205167055019) (lf 3391803) (lf 129205167055019) (lf 129205167055019)) (node (lf 846779546229620890) (lf 119856968712216) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510288969)) (node (node (lf 119859250954395) (lf 16443580633) (lf 119859250954395) (lf 119859250954395)) (node (lf 25841409253391) (lf 3424599) (lf 25841409253391) (lf 25841409253391)) (node (lf 1441222253529727008) (lf 1523770) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 53332555767837)) (node (node (lf 2214830105) (lf 1056881) (lf 2214830105) (lf 2214830105)) (node (lf 91882494582086001678942224) (lf 3342701) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7315628109) (lf 131956428636256) (lf 7315628109) (lf 7315628109)) (lf 15101296856))) (node (node (node (lf 2080497671) (lf 1941613) (lf 2080497671) (lf 2080497671)) (node (lf 1400875) (lf 3195173) (lf 1400875) (lf 1400875)) (node (lf 170427658059798) (lf 3441023) (lf 170427658059798) (lf 170427658059798)) (lf 679955)) (node (node (lf 32437673631771) (lf 132506990739632) (lf 32437673631771) (lf 32437673631771)) (node (lf 1417261) (lf 3522881) (lf 1417261) (lf 1417261)) (node (lf 4094124077) (lf 119857237147676) (lf 4094124077) (lf 4094124077)) (lf 1558296054712647754)) (node (node (lf 1302559) (lf 14020102025498824769596) (lf 1302559) (lf 1302559)) (node (lf 1360112928808026126) (lf 3490139) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 5973352521) (lf 131953878499386) (lf 5973352521) (lf 5973352521)) (lf 139103322218715)) (node (node (lf 160532187676712) (lf 3227907) (lf 160532187676712) (lf 160532187676712)) (node (lf 132503030833297) (lf 3482023) (lf 132503030833297) (lf 132503030833297)) (node (lf 22415015950) (lf 138554572243056) (lf 22415015950) (lf 22415015950)) (lf 24025825378)))) (node (node (node (node (lf 2885804043) (lf 7584161865) (lf 2885804043) (lf 2885804043)) (node (lf 3154452519) (lf 3482023) (lf 3154452519) (lf 3154452519)) (node (lf 1474739) (lf 3342709) (lf 1474739) (lf 1474739)) (lf 6510223433)) (node (node (lf 5570224147) (lf 13429788193594314162220) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 3162411) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531963) (lf 1179664) (lf 1531963) (lf 1531963)) (lf 7852499029)) (node (node (lf 85232590831888008332066826) (lf 203417436569650) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11879686315) (lf 3293509) (lf 11879686315) (lf 11879686315)) (node (lf 139100906021037) (lf 1294366) (lf 139100906021037) (lf 139100906021037)) (lf 14765744282)) (node (node (lf 10671571094) (lf 139104060407996) (lf 10671571094) (lf 10671571094)) (node (lf 1450033) (lf 3424615) (lf 1450033) (lf 1450033)) (node (lf 12175328519691929477130) (lf 1966192) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 1843297))) (node (node (node (lf 5033517067) (lf 1630362445917470794) (lf 5033517067) (lf 5033517067)) (node (lf 1376423) (lf 3162395) (lf 1376423) (lf 1376423)) (node (lf 12685058227) (lf 3219847) (lf 12685058227) (lf 12685058227)) (lf 7583965201)) (node (node (lf 188435) (lf 138554371817644) (lf 188435) (lf 188435)) (node (lf 10994736874783114616842) (lf 3522863) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1414163272302936090) (lf 131951059927056) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 22951903254)) (node (node (lf 120409073885339) (lf 8389566517) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906349229) (lf 3440975) (lf 15906349229) (lf 15906349229)) (node (lf 4094042145) (lf 131951999451166) (lf 4094042145) (lf 4094042145)) (lf 68725987057755)) (node (node (lf 53328528793629) (lf 8658067553) (lf 53328528793629) (lf 53328528793629)) (node (lf 7583703085) (lf 3391851) (lf 7583703085) (lf 7583703085)) (node (lf 6241787981) (lf 131956025983066) (lf 6241787981) (lf 6241787981)) (lf 123709890961617))) (node (node (node (lf 2080514063) (lf 1933547) (lf 2080514063) (lf 2080514063)) (node (lf 3825606697) (lf 3490077) (lf 3825606697) (lf 3825606697)) (node (lf 170428060811302) (lf 3359103) (lf 170428060811302) (lf 170428060811302)) (lf 696403)) (node (node (lf 188423) (lf 13577380161132188991536) (lf 188423) (lf 188423)) (node (lf 102266259734699) (lf 3522875) (lf 102266259734699) (lf 102266259734699)) (node (lf 102816283967642) (lf 86871887822876) (lf 102816283967642) (lf 102816283967642)) (lf 15101272217)) (node (node (lf 1286173) (lf 134155989614776) (lf 1286173) (lf 1286173)) (node (lf 1360113478899417126) (lf 3473751) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1441222253529661472) (lf 119859250413626) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 68725987057741)) (node (node (lf 2214830097) (lf 1056865) (lf 2214830097) (lf 2214830097)) (node (lf 132503030849709) (lf 3285391) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436432399) (lf 138553498501216) (lf 5436432399) (lf 5436432399)) (lf 15101296848))) (node (node (node (lf 3154370575) (lf 68727060930667) (lf 3154370575) (lf 3154370575)) (node (lf 32438747504683) (lf 3227941) (lf 32438747504683) (lf 32438747504683)) (node (lf 1515577) (lf 3473791) (lf 1515577) (lf 1515577)) (lf 5973385299)) (node (node (lf 50031738724379) (lf 132506990543024) (lf 50031738724379) (lf 50031738724379)) (node (lf 3288703019) (lf 3547567) (lf 3288703019) (lf 3288703019)) (node (lf 4094124061) (lf 123155772080156) (lf 4094124061) (lf 4094124061)) (lf 1558296054712582170)) (node (node (lf 18144022454287) (lf 14020102025498287898684) (lf 18144022454287) (lf 18144022454287)) (node (lf 96768768688294) (lf 3318163) (lf 96768768688294) (lf 96768768688294)) (node (lf 7047094345) (lf 138550948364346) (lf 7047094345) (lf 7047094345)) (lf 123709890977949)) (node (node (lf 1417385) (lf 3260675) (lf 1417385) (lf 1417385)) (node (lf 434227) (lf 3391859) (lf 434227) (lf 434227)) (lf 22414966798) (lf 196819561496614)))))
set_option maxRecDepth 65536 in
private def p2577048 : Prog := (q (q (q (q (q (q (q (q (w 0xaea1bfc18b02f1 0xa2c15e43818632 0xe0e03981ec857b 0xa36146831704d5) (w 0x9ac1708319062d 0xba21c3c1ed070b 0xe2610182e9850e 0xc6618b831905f1)) (q (w 0x9aa1c5c08b01ad 0xa64144838d8642 0x9ac1458322871f 0xe4e0a081528723) (w 0xb8a1cac229042d 0xbf416842e385ca 0x95e0db825685a3 0xad2169c2e505a5))) (q (q (w 0x13c1b04397862a 0xa14164439986aa 0x9aa1cdc2a502b6 0xe44159431d863a) (w 0xb5618582d48723 0x9ac15682fd063d 0xaba1cec0db055b 0xb5416742af8516)) (q (w 0xe8618a8312873f 0x56a144c2890531 0xa1415242998582 0x42c164828580fa) (w 0xc5416d410b82b6 0x50409f8342854b 0x55c1c0831685b7 0x7ec1a6431784d6)))) (q (q (q (w 0xe060fd83728687 0x192190c2e50641 0xa1c17d438f871e 0xbee1858300850f) (w 0xa6c180c30d04f1 0x2a41d1c07d0002 0xc5417f40a18142 0x9ec13c80008153)) (q (w 0x38c06380b884f3 0xa2c15b40c781ca 0x9ee045820281c7 0x99210cc2290431) (w 0xbf4178428b8272 0x99c0888260856f 0x32406680e08223 0xbc6081812c819b))) (q (q (w 0x4aa177c31505dd 0xc3416542fd81c6 0xbfe10f825e8597 0xb9a1d2c21f0471) (w 0xc0416042e78616 0x1f2160c15b0002 0xe140f443018736 0xe6e10f820e8617)) (q (w 0x6560cd81950581 0x4620cdc18b03d5 0xc7c13543918722 0x9ac19082d8863f) (w 0xc6c13541ad835a 0xe9e0ed830a8643 0x9ac18983150635 0xb26164815a8627))))) (q (q (q (q (w 0xb6212dc31104b5 0x38c19142d985ca 0xaca098c26b0262 0xac03342b3857e) (w 0xc5618a8320857f 0x9aa18dc03500c1 0xb140ad43198632 0xad618a82b4858b)) (q (w 0xac035412f825e 0xb1e163815a862b 0x7f410180950415 0x82e17282dc812b) (w 0x4b216ec0350231 0xe140f542b5856a 0xe0e13b8382870b 0x2140c2810001))) (q (q (w 0x9f400042838506 0x613f800084fb 0x1f213fc29b00f9 0xa7c03e429b853a) (w 0xa7e150807c853b 0x56a03ec2a300f9 0xc8c135415b8586 0xa5e172829684d7)) (q (w 0xa9a147c30d051d 0xc3c14d42a1861a 0x56e187815a8537 0xa7213ec30904f9) (w 0xc24162429d8612 0x617b80008547 0xa5214fc2f7053d 0xb7c140429585be)))) (q (q (q (w 0xa9e16f82c68503 0xe4a141c2b90505 0x58c0bc42b984e2 0xb1615282cc8587) (w 0xaea163c13f02a9 0xc6411c42cd851a 0xb7e01c80688473 0x33e13280cf0459)) (q (w 0x194019802d0505 0x8b605183008067 0xb3a11cc21f0471 0x5f2132c24505f6) (w 0xb140de4015802a 0x6f410582ea858b 0x552167c16303fa 0x87410b42cd859a))) (q (q (w 0x83c15b82d685cb 0x6640b181fb0356 0x33e067826085d7 0x6aa17bc2050475) (w 0xb560cc831d05aa 0xc260b7816b02f1 0x5e400480030505 0x240b3430d82fa)) (q (w 0x83a004c17d02f2 0x7f20b3c17502d6 0xaec0ac417585ee 0xc3e0a0831685ef) (w 0x2be14e82a9015d 0x2600482cb0531 0xb60ce802d035d 0x55a14cc14102a9)))))) (q (q (q (q (q (w 0xa84056429d8282 0xbec12242cb84fe 0x6640d54245863a 0xc6611582628357) (w 0xac205bc0cb016d 0xca065c0f50536 0xa12019c0630076 0x19201dc0ef01e2)) (q (w 0x57c0fe40f5806a 0x58c16282c28537 0x9fc15080b08563 0x5cc0d2810a8543) (w 0x16c02c80970186 0x30e0b181be80b7 0x50c0aa810d04b9 0x3a4075827e8217))) (q (q (w 0x14602881ca81d3 0x3ae099810f026d 0x37a087c0fb01c1 0x58c10a40b98172) (w 0x5ce1748174826f 0xe8a0bac39b06ed 0x2dc10b41a58182 0x40c08b40b78436)) (q (w 0xb160fd836c84bb 0x372191c1fb048d 0x22c1ce42ad855a 0xe760c7832a8727) (w 0x50417ec2fd04d5 0xaae14082aa8753 0x4ca117c22f0479 0xc9a066c0b3019a)))) (q (q (q (w 0xbec12541338042 0xeb602781c68757 0xe260fd8389063d 0xa72106c20d045d) (w 0x9b41d2422f84e2 0xbfe13682fe853b 0x8320cdc2730335 0x9c4085420d80fe)) (q (w 0xc3e138830e8217 0x7fa1d2c2710751 0x8403541ff83f6 0xebe11582668753) (w 0x4621d8c0c10595 0x58c1b541198206 0x21404e80de8767 0xd8c0e88360876b))) (q (q (w 0x9b418f41d18676 0x35c00381a4876f 0x3b40ab41a581b6 0x406080811c8773) (w 0x24e049810d00f9 0x7ca1ddc021021d 0xb220f9c1cd0362 0x1a20e9c1d703a6)) (q (w 0xadc10843bd8042 0xe1e0c58386877f 0xad2128c1a304a1 0x29c17e43c18206) (w 0x91c128824a85fb 0xf0e04f80d684a3 0x8fa1e2c19303ed 0x29c09540fb81f6))))) (q (q (q (q (w 0xf1e0fd824a847f 0x66a0b6c16d044d 0xc1c1284227839a 0x9f414880488793) (w 0xcba024c01b003a 0xc5a0c6c18d0316 0x51c1d7427d81da 0xcc40e783288523)) (q (w 0x7640ea82c8865f 0x7660a483ae83ab 0xc9213ec27504f9 0x802192c07900f6) (w 0x66412542018116 0x7340e443af8206 0x65e0cb82c08797 0xde21e6c08b03fd))) (q (q (w 0xdc21e7c35d014e 0xa721b8c35f008a 0x9b411c41918322 0xa7601f83408473) (w 0x72a1e8c21f06e5 0x63c0be43d380a6 0x31e04280c687ab 0x5f21ebc1dd0385)) (q (w 0x1ec09943d98316 0x1e403983368267 0xf6e0398346866f 0xcea1e3c199078d) (w 0x7ec09b43dd80f2 0x65e0ce819687bf 0xdca1f0c14505fd 0x1cc1a443e380e6)))) (q (q (q (w 0xf8e1f1834c87cb 0xdaa156c08b0559 0xf441ba43e587ca 0xf9e00c832687a3) (w 0xd2a1f4c1630735 0xcde19b833f00da 0x54a1f5c0770651 0x27409a43ed81da)) (q (w 0xf461e88376826b 0xd4a09bc09d026d 0x9c41b440e181c2 0xfc60c581ec87df) (w 0xb060d080290581 0x1f4090813b02a5 0x22404f80a50502 0xabc06d80d9010e))) (q (q (w 0xc4c12f407d857a 0x5f41cf81aa810f 0x2960cc81c08113 0x3661b281fb059d) (w 0x37a13bc27706c5 0x40c1ae408f811e 0x396072835281bf 0xa72167c27506cd)) (q (w 0xb5a11fc36d047e 0xbac0d5821d02e6 0x954130417383f6 0x8f413b81ef07de) (w 0x3e408880828357 0x7bc1f781ab01ee 0xbac1b040f784ee 0x8740f781b10386))))))) (q (q (q (q (q (q (w 0x3dc1f7822906ca 0x70c1b040f784ee 0x6c419380190112 0x3dc1a981930302) (w 0xd8200cc27703de 0x640d8836502e6 0xe5413b83ef07ae 0x7d200cc2cf07de)) (q (w 0x7ec132408983c6 0xd8207bc1990586 0x9dc0cc83ef07ae 0x7c40c082c281f3) (w 0xb4c10581bd039a 0x58c0fd820f05e6 0x6407c8277043a 0xb3c114836506c2))) (q (q (w 0x9dc1f783d707de 0xd8407b83648223 0xd9207bc1c3042e 0x93407b4173842e) (w 0x3de0f8818104c2 0x6041b082b106c9 0x7340ee823b072a 0x3e400c83ef01ee)) (q (w 0x6608882cf04ee 0x7741b0839501b1 0x94c1028261039a 0x3e413b81110032) (w 0xbda00cc3ef059e 0x6640d740d9851a 0xd64163833e81ef 0xb640d740f98032)))) (q (q (q (w 0x6ae07680d88223 0xc7a0dec019062d 0x641c641ef85a2 0x186030828903e3) (w 0x18a10bc0190615 0xadc18f4229803e 0x9b4146825a8477 0x3b41c9423d843e)) (q (w 0x6414642538032 0x3ce079819084ab 0x6fa089c1130405 0x6413541918072) (w 0x6cc0da82c8837f 0x96e0f782c28407 0x9860c481850591 0x99613781db0709))) (q (q (w 0x7c2136c13f0379 0x6418e427785b2 0x6b600c81ac851b 0x362043c141010d) (w 0x64190429d81ce 0x8ee11d82148563 0x4c206cc01901b1 0x3b406b41318206)) (q (w 0xb0e0f181f681af 0xdb2164c2fb048d 0xc8c1a042cf8646 0x9240cc82ce85a3) (w 0x6341ce83748333 0x92607683ce831b 0xee214cc2710531 0x9cc1f8427584ea))))) (q (q (q (q (w 0x9be13783a6859f 0xe1a043c271010d 0xf541b7427184e6 0x7bc1ea42738652) (w 0x666054819885af 0x8a61c682890451 0xb6c19c814506bd 0xcfc03b832a85b7)) (q (w 0x62c1ae42eb864a 0x5e40b5800885e7 0x7b40c381d28013 0x31413f416b83d2) (w 0x55404b825f0216 0x2fc057410b82ae 0x2be096812b0016 0xcea02dc15d00b5))) (q (q (w 0x1b419d40bf83c6 0x496092833482ab 0x55e1b783c706f1 0x7ac1c181b503a9) (w 0xfc09f812e82f3 0x74e05a821a830f 0x48c07483c304fd 0xbc08040e98242)) (q (w 0x5a40b8820e8203 0x5c60fd835a82d3 0x7ba053c0a70715 0xe040ba41d58032) (w 0xc820bac37506e6 0xf1c19641998332 0xd241e3834c83d3 0xe14119808683db)))) (q (q (q (w 0x9041d241ef861e 0xedc15b821f0422 0x8b2120c141047a 0x48c0b7824102be) (w 0xa1c15c8239046e 0x69c13582bd076e 0x87c0438141047a 0x5be0f980c282bf)) (q (w 0x994166829700b5 0x16e0ed838d04de 0x4ba07dc21d01f5 0xfa20d3c0190282) (w 0xed409541db83f6 0x40c15980e304ba 0x974069812a83e7 0x59410a40d38206))) (q (q (w 0xa6c12d40ab8156 0x8ec05682a90546 0x6418e82e702c6 0x85600c8228815b) (w 0x2ba114c01907d9 0x25e04b81030242 0x56200fc01f068d 0x640a940af8032)) (q (w 0x56600c81ea82a7 0xe420f5c019071d 0x6418f422d8032 0x8e600c82d4846f) (w 0x91211ec0190711 0x641c242418032 0x97e00c82b4848b 0xe4a132c01905f9)))))) (q (q (q (q (q (w 0x64097426b8032 0x9be00c83c0825f 0x1f2143c0190559 0x64098407d8032) (w 0xa6e00c82c68263 0x96a11dc0190475 0x6416b425b8032 0x61e00c81868547)) (q (w 0x5aa154c0190599 0x640bc416b8032 0x42e00c810a82f3 0x6aa14ec0190539) (w 0x640f741ab8032 0x57e00c815e83df 0x16a0ccc0190331 0xecc0ba40198032))) (q (q (w 0x5d6081822c80b7 0xab611b81fb077d 0xf2215ac23d06b5 0xf341ad403b8076) (w 0xd741388358858f 0xb561818250859b 0x8da0a9c0e702a5 0xe40e542d785d2)) (q (w 0x51c1aa826f05ef 0x25217ec3190272 0x5a40cf815b05da 0x57417382b70482) (w 0xa3411b81fb042e 0xcec1b18079048a 0xbf4126823102e6 0x7840ee822b039a)))) (q (q (q (w 0x72401c826e812b 0x8ac133813906aa 0x56204ac0950522 0x77419d836300f2) (w 0x1dc193415b839a 0x64e0c9819f817e 0x1e619c807906b1 0x9bc1ca8265047d)) (q (w 0x6fc07180790206 0x25417583bb06a6 0x51c06481490272 0x7e40c981f480f3) (w 0x1d41994147836e 0xcda03ac1470676 0x1e60a4807500f2 0x3420a3c3dd06c5))) (q (q (w 0xadc07e8011026e 0x1ec0fd8237064e 0x8ac1b0817306c6 0x4604a8079028e) (w 0x78c0fa81b10471 0x254008836100ea 0xa3408182c88023 0x8ac0b9835503f6)) (q (w 0xe409a823a80eb 0x41c0b180c303f6 0x9341b0817300ea 0x20415882a504c6) (w 0x73404a81490456 0x44c128407583b2 0x484091829f0606 0x1fc059808e80f3))))) (q (q (q (q (w 0x1ec13d835280f7 0x1e414682e7053a 0x4405e825906aa 0x1ee14682fb05ce) (w 0xe5403d81fb06c9 0x864162807880f7 0xbc4095803f013a 0x2f412c813f0536)) (q (w 0x38c15e81030022 0xa3417d82e7037e 0xd0201fc09500f6 0xe54168407f83f6) (w 0x2061158263049a 0xaa410c807f00f1 0xfc04081390192 0x40c14682e705f6))) (q (q (w 0x4405e825900f6 0xf6c1b1401180ea 0xd8c037833a807f 0x2fc036834680df) (w 0x4cc1b14075866e 0x1fe10f82ac80f7 0x70a040c1df0759 0x14e029809583be)) (q (w 0x7c2059c1ab06b9 0x40c1d540bd8222 0xd941aa81fb051a 0xa6404b822e817f) (w 0x7540bf40978282 0x34606082a08193 0xcca07ec1e50385 0xa02038c34700e2)))) (q (q (q (w 0xb7408e8093011a 0xc241224107806a 0x6b414182030306 0x1840f58043003a) (w 0xdda088c1f105a6 0x7fa089c35100e6 0xe410a413385ae 0xc341848202826b)) (q (w 0xb40244137805e 0x4e40de404981ee 0x4ac005812c8273 0xba417d8078825b) (w 0xa3406c81fb027a 0xde418781bd046e 0x1ce0398344828f 0x2ea0a4c1a706d1))) (q (q (w 0xc5407b40b7816e 0x4c00f805106c2 0xd4c0f8828705b2 0x4d205bc0b7013a) (w 0x11409840bb82aa 0xf7c1b280b506aa 0x2dc04e8237056e 0xb7c098413586c2)) (q (w 0xf7c1b280b506aa 0x4d41a38237056e 0x2dc1b08013013a 0xfc1eb8148816b) (w 0x2040aa413586aa 0xd1c02f8135007e 0x1840118278807f 0xe40e680590216)))))))) (q (q (q (q (q (q (q (w 0x51414b82bb0622 0x7c412a81cb0386 0xf5c04083690676 0x51400c81bc8047) (w 0xd9c07d82128033 0x56c0cd818102ee 0x641b481c3039a 0x7c411b82e3056e)) (q (w 0xd8c1b2833b013a 0xc9c01f81d30046 0x6c04e80b7002e 0x6605a8347003a) (w 0x6e400c83990395 0x2d417b80b5024e 0xe40f081488033 0x2d40e581c307a6))) (q (q (w 0x6600c8355013a 0x4ba011c0530395 0xe4026833b027e 0x1441aa809d0396) (w 0x6605a8019007f 0x72c01c83db00c5 0xd1c00c81f10512 0x8e01f802306c6)) (q (w 0x79c0e5804f01f9 0x60c019820280a7 0xcec19b8159042e 0x14c0e181cd03c2) (w 0xfc1a3801903ce 0x8c0f882e30512 0xe40aa80628067 0xd8c04081cb00a7)))) (q (q (q (w 0x640f882890066 0x8e011803f068e 0x64019c1630191 0xd8405b81d306ca) (w 0xf641b3403f8046 0xb940434059872a 0xd9402c8369039e 0x8dc16982b707be)) (q (w 0x27401f835503e2 0x16601183610032 0xac06481bb0179 0xe4022834700ce) (w 0x5f202fc141025e 0xda4030c2c30302 0xb4c0c3833b00be 0xd8c01f835503e2))) (q (q (w 0x64011836100b2 0x1cc1ac4019813a 0xfe16d826e8047 0x5d202cc0190435) (w 0x47202fc26f029a 0x7ac1598013018e 0x1411e4073837e 0x2c006823a800b)) (q (w 0x3606683528017 0x22c13d82430239 0x2d60f0833e8103 0x55a05bc0350359) (w 0x2a615880a901be 0xe5c12a82bb012d 0x65c05e40978562 0x37412480da818f))))) (q (q (q (q (w 0x33601a805e8193 0x36e0c181d702b1 0x19206ec0a30255 0x89410840318062) (w 0x5b411d40658146 0xc1c12881290422 0x4ec09e828505ea 0x84206fc28d05f6)) (q (w 0x4ca062c0a3018a 0x36406f80990122 0x2d2048c1fb0552 0x3c4057409983ba) (w 0x7401840af8246 0x6240c281948063 0x2440628078816b 0x60c0bc40f183f6))) (q (q (w 0x6c0248283032e 0xc40da802d017a 0x2dc01a80f50636 0xb64144825505c2) (w 0x104088402d83e2 0x7c414480350636 0x25c1bd402d805a 0x10607881468063)) (q (w 0x126123824d019d 0x71a04bc1e100e9 0x2de12a82e1044e 0xd5a067c08b0569) (w 0x712078c27701ee 0xf41b0833b03be 0xc6a01ec039008a 0xd5401e81f10512)))) (q (q (q (w 0x62c004819a808b 0x65a004c1b50366 0x92c1ec81b5000a 0x66c1a180ab02ce) (w 0xd141a7810304e2 0xbec0f882e305a6 0x3d615882ef051a 0xc240b28005018d)) (q (w 0xf640cd81b5026e 0xd7416682f306fe 0x31e0f882e305a6 0xd4a07dc1030091) (w 0x43c1a940218042 0x42e1d4835281fb 0xd4a087c3bd06a5 0x74c1a9408f811e))) (q (q (w 0x49e0f983528223 0xd4a03dc07b06a5 0x1cc1a940b98172 0x22403a81f480e7) (w 0xd14016835880eb 0x40401b81a4805b 0x4a4044c08b023a 0xe2c00380d08253)) (q (w 0x40c04440d184d6 0x2bc0d5810901a2 0x95415d80ed04fa 0x2260df82b3055e) (w 0x30405880250555 0x45c08d80070006 0x22c135838b04ba 0x1c2012c0ed0452)))))) (q (q (q (q (q (w 0x9e2038c075036e 0x9ac080811d0006 0x4ac04f827f0116 0x5340918121025a) (w 0xe08180ed004a 0x961a883710199 0x504137803d068d 0xdc0968278807b)) (q (w 0x1d6074811d0202 0xe2c08481230251 0xacc15781bd01b2 0x4149409f837e) (w 0x4b40178037008e 0x6fc071822d04be 0x2c601c810e8003 0xcf202ac055021d))) (q (q (w 0x54c09340cd87d6 0x35403e40d1857a 0xe412f8131029e 0xac017825d00ce) (w 0x40c0df822d0566 0x38c06982b8805f 0x1f60a082bd0566 0x1ca011c0230059)) (q (w 0xd32016c059006a 0xb402c834b01ea 0x17a011c0230206 0xacc01a81070086) (w 0x2016c103037e 0xd3c0a0815f02a2 0xbbc032824f005a 0x67412383af0562)))) (q (q (q (w 0xa3417d81fb0496 0x25c02440438206 0xebc1f280430226 0xcdc0fd810300ae) (w 0xbec01183e306aa 0xd6a011c059051a 0x1261ac8059018e 0x1ce14682fb01f5)) (q (w 0xdcc1bc8009059d 0x7c4169825505c2 0x43408c40098372 0xa9c18282510352) (w 0x91410b816902ba 0x91c03981a3039a 0xbbc0df82b30496 0xa3417d81030562))) (q (q (w 0xea04bc1fb04b2 0x26407c826d0242 0xdd41c0807303c2 0x95415d8009012e) (w 0x16414682fb0206 0xe8a004c04904b2 0x23401380ef0276 0x97408c80d90552)) (q (w 0xaec05781bf0566 0xa9c182402784aa 0x9c0908251036a 0xb3c0cd80ab02ce) (w 0x7ec12582470346 0xac4177825505c2 0xd9414682fb0206 0xbbc17380408077))))) (q (q (q (q (w 0x10614682fb0562 0x10401d83c706d5 0xbec12c800906ca 0x1240818059051a) (w 0xe4026803e8013 0x5ac0ae80148077 0xa418080cb04f2 0x48c13f82850346)) (q (w 0x91c055826f0242 0xa6406280db0496 0xdf40a381fb0282 0x95417082bb016e) (w 0xac417781f105a6 0xec018828d05f6 0x16400481030046 0xf2c04340158092))) (q (q (w 0xec00a83d106ee 0x24024802300b2 0xcbc058826e802b 0xda4079814103de) (w 0xc4011825505f2 0x12402c8009002a 0x16c02c80150152 0x12400480150062)) (q (w 0x2602c82b105de 0x1a401c802b00bd 0x6340be401580d6 0xb4c00a80130042) (w 0x8c004835503e2 0xec2011c3d70013 0x3bc165403f8286 0xfc15481bd0242)))) (q (q (q (w 0xd7c03f839b001e 0xd6c1ae80af0046 0xbbc12a82bb02e2 0xd1a007c0590562) (w 0x72a01fc009008a 0x3c011803f0076 0x8cc09c8268801f 0x1c061817b039a)) (q (w 0x68c12680ad0016 0x82c169824b048e 0xf7c14682fb03e2 0x83c1108223043a) (w 0x8e15882ef02c6 0x7040bd81a104c1 0xa1400580070186 0x88c01180ff0596))) (q (q (w 0xb4c1ef8163041e 0xac417781f10416 0x3c1ab835b02e2 0x95415d835d015e) (w 0x76c1af400780b2 0xd6c1ae8357000e 0x3c02c82b105de 0x2e02c8364800f)) (q (w 0x47c092820504ad 0xf1c055802703fa 0x7ec1258247049a 0xbbc14682fb05ce) (w 0x1c00581030562 0x3c0548009001e 0x45415a400780b2 0xd6c1ab80f1078e))))))) (q (q (q (q (q (q (w 0x63c0f4400f80b2 0x4c010817d04e6 0x40c0388023802a 0xb4c1eb80a9001e) (w 0x16414682fb03e2 0xda2004c0070012 0xb02007c06d0086 0xbfc0b0808d040e)) (q (w 0xe6c11e81fd04de 0x3c1a880ab0282 0x95418881fb0496 0x40c15882ef05ce) (w 0xd941b3828d05f6 0x9e151832c801f 0x9c0af82a30661 0xd9c08c81510242))) (q (q (w 0x43c03380130056 0xacc007803b002a 0x1c0048355037e 0x1b4021400f80b2) (w 0x40c01281ed06ca 0xd5414682fb0012 0x8c02c8007001e 0xd54081800f0152)) (q (w 0xbec0f882d3000e 0xb52003c059051a 0x14050829f020a 0x48406480d70182) (w 0x2cc045820904ea 0x5c4163835b06ba 0x6fc15782550576 0x16414682fb05ce)))) (q (q (q (w 0x2241bc4005800e 0x972004c059000e 0x99404580a70296 0x14004800f8206) (w 0x1c0df82b3055e 0x164067400584b2 0xde2011c0070013 0xabc12a82bb0006)) (q (w 0x1640df80e30566 0x3c0028023000e 0x6fc15982af0046 0x5c413d4003800e) (w 0x5040458074800b 0x40c007837b00fa 0x1c0018023004b 0x6fc15782b301c6))) (q (q (w 0x1ec00a400380b2 0xd02011c355000f 0x2e2013c32d00ee 0x7da01dc08501ce) (w 0x9c12d8181033e 0xf5c02c8055019a 0x1640178004804f 0xa60148046800b)) (q (w 0x36201fc0dd00f1 0x4402c825d0076 0x4600181bf0566 0x38c0fd80df007d) (w 0xac417782e7037e 0x48c14682fb0206 0xc12c82310077 0x2e1aa800b0022))))) (q (q (q (q (w 0x6fc159808b04b9 0x4b2008c3550016 0x40404f82790296 0x22c08e80e9006e) (w 0x6fc07182b3055e 0xd5400880378206 0x14003400b8016 0x6fc15982dd068e)) (q (w 0x40c005828d05ce 0x8c41aa803b06aa 0x1641b282590006 0x3440f1828a800b) (w 0x9340df802f004e 0x1c41aa81030332 0x164005800507ae 0x9c0098060800f))) (q (q (w 0x2740f882d301ca 0x4ac15f811d010a 0x534137803901c6 0x1c41aa8103000e) (w 0x2c0df82b3000a 0x4406a826a8023 0x4ac01c82bf023a 0x1c0a8814d04de)) (q (w 0xacc07183550206 0x2c0028071037e 0x274106808e800b 0xec18783a501ce) (w 0xaec14c8090800f 0x1c15882ef04aa 0x8c41aa81030062 0xe02c80050006)))) (q (q (q (w 0x3c1bd803700f9 0xabc15980030012 0x1e02c8005037e 0x9bc0498295008d) (w 0x5040168001047a 0x91c125819d0156 0x7ec1e3805700ca 0xd940118113066e)) (q (w 0xbbc14682fb000e 0x40c02c80050562 0xacc1aa800f06aa 0x1641b281bf055e) (w 0x401e83688003 0xa2000c355000a 0xc9c05f80f700ee 0xd94051827f051e))) (q (q (w 0xe40908123057e 0xe94137812d01a2 0x5401083690282 0xd54081800100ba) (w 0xb640df80e30006 0x602c800503e2 0x38c00080250012 0x140df82af0566)) (q (w 0xe027800180b2 0x2002c04b0001 0x1440004007801a 0x2e07580008013) (w 0x20a000c1110001 0x1c07080e50136 0x2040d740078016 0x7c129400b8056)))))) (q (q (q (q (w 0x1bc122400d86ce 0x72c0e18003039a 0x96c1b0400f86c6 0xd9c1b1818b001e) (w 0x340008365068e 0xda40e683e0801f 0x2541eb81c30676 0x2f2008c00106ca)) (q (w 0x7401a825b016a 0x41b280330036 0xac41d0801106c2 0xd9c006800f068e) (w 0x5f411a826a801b 0x4c005806a801f 0x341b38201001e 0xacc0f882d905a6))) (q (q (w 0x2e14682e7037e 0xac01c816f0359 0xd8c193810b021e 0x82c1bf8181031e) (w 0x7c40b1825b05a6 0xd84005800106ca 0x61b3800d0012 0x852005c0fd064d)) (q (w 0x72c01c800300de 0x3e0198360801b 0x1641b2801f001a 0x5c005400d868e) (w 0x2e00c80010026 0xe4001806f00c5 0x7c4144800f0396 0x1641b2800d0016)))) (q (q (q (w 0x25405d4003868e 0x3c00183470396 0x3602c8365003e 0x3c0e5809500a5) (w 0x3400581f10512 0x1641b283470006 0xc004800e8007 0x30a005c05906ca)) (q (w 0x1a401c800503a2 0x241b0800b0026 0xd940f8820b0006 0x7340c8400580b2) (w 0x4c1f383c500d2 0x7c410580050016 0xc004836102c6 0x6000805906ca))) (w 0x4c00380390149 0x40f8820b0016 0xc004836102c6 0xc805906ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577048 : (runProg 5 (evenMask 217) (s2577048,get4 s2577048 0) p2577048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h97 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u124 := (R u97 (R Z4100 u60 60) 97)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u27 := (R u97 (R Z4037 u91 91) 97)
  have u43 := (R (R u97 Z4082 97) u107 107)
  have u51 := (R (R u97 Z4092 97) u115 115)
  have u57 := (R (R u97 Z4098 97) u121 121)
  have u35 := (R u51 (R u43 (R u39 Z1763 39) 43) 51)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2577048 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R u51 (R Z2619 u35 35) 51) u55 55) u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z910 82),Z3325,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u27 Z1247 27),Z3837,(R u27 Z1247 27),(R u27 Z1247 27)⟩,Z2011⟩,⟨⟨Z334,Z2756,Z334,Z334⟩,⟨Z1027,Z3493,Z1027,Z1027⟩,⟨(R u32 (R u27 Z1395 27) 32),Z3885,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,(R u34 Z2122 34)⟩,⟨⟨Z630,(R u57 Z2921 57),Z630,Z630⟩,⟨(R u18 Z1081 18),Z3632,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u32 Z1504 32),Z3956,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R (R Z3224 u125 125) u128 128),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3758,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u39 Z1855 39),(R u97 Z4084 97),(R u39 Z1855 39),(R u39 Z1855 39)⟩,Z2365⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u51 Z2654 51),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u27 Z934 27),Z3337,(R u27 Z934 27),(R u27 Z934 27)⟩,⟨(R u18 Z1299 18),Z3854,(R u18 Z1299 18),(R u18 Z1299 18)⟩,(R u39 Z2017 39)⟩,⟨⟨(R u1 Z424 1),Z2781,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1039,Z3521,Z1039,Z1039⟩,⟨Z1452,Z3908,Z1452,Z1452⟩,(R u43 Z2174 43)⟩,⟨⟨Z643,(R (R (R u57 Z2935 57) u59 59) u61 61),Z643,Z643⟩,⟨(R u82 Z1107 82),Z3641,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1546,Z3971,Z1546,Z1546⟩,(R (R (R Z2327 u101 101) u105 105) u125 125)⟩,⟨⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z3229 u128 128),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u32 Z1184 32),Z3789,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u34 Z1906 34),(R u97 Z4102 97),(R u34 Z1906 34),(R u34 Z1906 34)⟩,(R Z2458 u47 47)⟩⟩,⟨⟨⟨Z287,(R (R Z2722 u55 55) u61 61),Z287,Z287⟩,⟨(R u18 Z971 18),Z3445,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1332 82),Z3873,(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z2031⟩,⟨⟨(R u27 Z529 27),Z2859,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1048 u17 17),Z3546,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3917,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2223⟩,⟨⟨Z660,(R (R Z2991 u50 50) u60 60),Z660,Z660⟩,⟨Z1126,Z3684,Z1126,Z1126⟩,⟨(R u32 Z1623 32),Z3980,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2333⟩,⟨⟨(R u32 Z783 32),(R u63 (R u32 Z3268 32) 63),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u32 Z1200 32),Z3806,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u34 Z1917 34),Z4132,(R u34 Z1917 34),(R u34 Z1917 34)⟩,(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u18 Z983 18),Z3465,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z3881,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,(R u57 (R u43 Z2076 43) 57)⟩,⟨⟨Z618,(R Z2883 u55 55),Z618,Z618⟩,⟨(R (R Z1074 u69 69) u81 81),Z3613,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1500,Z3945,Z1500,Z1500⟩,Z2276⟩,⟨⟨Z694,Z3177,Z694,Z694⟩,⟨(R (R Z1153 u31 31) u55 55),Z3722,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z4056,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,Z2344⟩,⟨⟨(R u32 Z793 32),Z3317,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1215,Z3826,Z1215,Z1215⟩,⟨(R (R (R u39 (R Z1979 u35 35) 39) u47 47) u55 55),Z4158,(R (R (R u39 (R Z1979 u35 35) 39) u47 47) u55 55),(R (R (R u39 (R Z1979 u35 35) 39) u47 47) u55 55)⟩,(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R u51 (R Z2620 u35 35) 51) u55 55) u59 59),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3327,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3847,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R u39 Z2013 39)⟩,⟨⟨(R u1 Z408 1),Z2757,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1032,Z3495,Z1032,Z1032⟩,⟨(R u32 (R u27 Z1399 27) 32),Z3886,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,(R u34 Z2125 34)⟩,⟨⟨Z632,(R u57 Z2932 57),Z632,Z632⟩,⟨(R u18 Z1088 18),Z3633,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u32 Z1513 32),Z3960,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125)⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R (R Z3225 u125 125) u128 128),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3762,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u39 Z1866 39),(R u97 Z4086 97),(R u39 Z1866 39),(R u39 Z1866 39)⟩,Z2371⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z2673 u50 50) u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u51 (R u27 Z935 27) 51),Z3339,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨(R u18 Z1302 18),Z3861,(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u39 Z2019 39)⟩,⟨⟨Z512,Z2794,Z512,Z512⟩,⟨Z1043,Z3524,Z1043,Z1043⟩,⟨(R (R Z1469 u31 31) u61 61),Z3909,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R (R (R u43 (R Z2191 u35 35) 43) u47 47) u59 59)⟩,⟨⟨Z647,(R (R (R u57 Z2938 57) u59 59) u61 61),Z647,Z647⟩,⟨(R u82 Z1109 82),Z3661,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1617 32),Z3972,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125)⟩,⟨⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u32 Z1187 32),Z3791,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u34 Z1910 34),Z4124,(R u34 Z1910 34),(R u34 Z1910 34)⟩,(R Z2459 u47 47)⟩⟩,⟨⟨⟨Z300,(R (R Z2724 u55 55) u61 61),Z300,Z300⟩,⟨(R u18 Z972 18),Z3446,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u27 Z1343 27),Z3874,(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2057⟩,⟨⟨(R u43 Z530 43),Z2875,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1051,Z3579,Z1051,Z1051⟩,⟨(R (R Z1497 u95 95) u125 125),(R u97 Z3927 97),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u43 Z2224 43)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u124 (R u123 Z3099 123) 124),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1130,Z3686,Z1130,Z1130⟩,⟨(R u32 (R Z1628 u31 31) 32),(R u97 Z4021 97),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,Z2341⟩,⟨⟨(R u32 Z787 32),(R u63 Z3272 63),(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u32 Z1202 32),Z3808,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u34 Z1918 34),Z4136,(R u34 Z1918 34),(R u34 Z1918 34)⟩,(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u82 Z997 82),Z3488,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z3882,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,(R u43 Z2077 43)⟩,⟨⟨Z620,(R (R Z2906 u119 119) u128 128),Z620,Z620⟩,⟨(R (R Z1075 u69 69) u81 81),Z3614,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u32 Z1501 32),(R u97 Z3948 97),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2294⟩,⟨⟨Z695,(R Z3199 u61 61),Z695,Z695⟩,⟨(R (R Z1154 u31 31) u55 55),Z3735,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4060,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2345⟩,⟨⟨(R u32 Z797 32),Z3318,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1218,Z3829,Z1218,Z1218⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z4161,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,(R u57 (R u51 Z2499 51) 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2647,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z917,Z3328,Z917,Z917⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3848,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,(R u39 Z2014 39)⟩,⟨⟨(R u1 Z420 1),Z2762,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1037,Z3496,Z1037,Z1037⟩,⟨(R u32 (R u27 Z1400 27) 32),Z3896,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,(R u34 Z2132 34)⟩,⟨⟨Z634,(R (R (R u57 Z2933 57) u59 59) u61 61),Z634,Z634⟩,⟨(R u18 Z1089 18),Z3635,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u32 Z1516 32),Z3965,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R (R Z2324 u101 101) u105 105) u111 111)⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R (R Z3226 u125 125) u128 128),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3763,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u39 Z1868 39),(R u97 Z4094 97),(R u39 Z1868 39),(R u39 Z1868 39)⟩,(R (R Z2381 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u124 Z2691 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u51 (R u27 Z937 27) 51),Z3341,(R u51 (R u27 Z937 27) 51),(R u51 (R u27 Z937 27) 51)⟩,⟨(R u18 Z1303 18),Z3866,(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u39 Z2020 39)⟩,⟨⟨(R u43 Z525 43),(R (R Z2802 u102 102) u114 114),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1044 u17 17),Z3540,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3913,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R (R (R u43 (R Z2195 u35 35) 43) u47 47) u59 59)⟩,⟨⟨Z648,Z2965,Z648,Z648⟩,⟨(R u82 Z1113 82),Z3682,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1618 32),Z3976,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2329⟩,⟨⟨(R u32 Z780 32),(R u63 Z3266 63),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u32 Z1191 32),Z3794,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u34 Z1911 34),Z4128,(R u34 Z1911 34),(R u34 Z1911 34)⟩,(R Z2460 u47 47)⟩⟩,⟨⟨⟨(R u39 Z307 39),(R (R Z2726 u55 55) u61 61),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u18 Z974 18),Z3447,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u27 Z1355 27),Z3875,(R u27 Z1355 27),(R u27 Z1355 27)⟩,(R u43 Z2065 43)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z2878,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1064,Z3591,Z1064,Z1064⟩,⟨(R Z1498 u125 125),Z3930,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u43 Z2228 43)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u124 Z3111 124),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1141,Z3719,Z1141,Z1141⟩,⟨(R u32 (R Z1629 u31 31) 32),(R u97 Z4052 97),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,Z2342⟩,⟨⟨(R u32 Z789 32),(R u63 (R u32 Z3273 32) 63),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1205,Z3817,Z1205,Z1205⟩,⟨(R u34 Z1922 34),Z4137,(R u34 Z1922 34),(R u34 Z1922 34)⟩,(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u39 Z318 39),Z2753,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1023,Z3489,Z1023,Z1023⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3883,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨Z621,(R (R Z2907 u119 119) u128 128),Z621,Z621⟩,⟨Z1076,Z3619,Z1076,Z1076⟩,⟨(R u32 Z1502 32),Z3951,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z724,(R Z3200 u61 61),Z724,Z724⟩,⟨(R (R Z1155 u31 31) u55 55),Z3739,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u34 Z1810 34),Z4061,(R u34 Z1810 34),(R u34 Z1810 34)⟩,Z2358⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3321,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,Z3830,Z1224,Z1224⟩,⟨(R (R (R u39 (R Z1983 u35 35) 39) u47 47) u55 55),Z4164,(R (R (R u39 (R Z1983 u35 35) 39) u47 47) u55 55),(R (R (R u39 (R Z1983 u35 35) 39) u47 47) u55 55)⟩,(R (R (R u51 (R Z2615 u35 35) 51) u55 55) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R u51 Z2653 51),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z922 27),Z3335,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121),Z3849,(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u91 91) u121 121)⟩,(R u39 Z2016 39)⟩,⟨⟨(R u1 Z421 1),(R Z2779 u50 50),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1038,Z3517,Z1038,Z1038⟩,⟨Z1447,(R u97 Z3905 97),Z1447,Z1447⟩,(R u34 Z2134 34)⟩,⟨⟨Z640,(R (R (R u57 Z2934 57) u59 59) u61 61),Z640,Z640⟩,⟨(R u82 Z1103 82),Z3639,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1535,(R u97 Z3968 97),Z1535,Z1535⟩,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z3227 u125 125) u128 128),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1182,Z3787,Z1182,Z1182⟩,⟨(R Z1877 u33 33),(R u97 Z4096 97),(R Z1877 u33 33),(R Z1877 u33 33)⟩,Z2435⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2721 u55 55) u61 61),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115),Z3441,(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115),(R (R (R (R Z967 u67 67) u81 81) u91 91) u115 115)⟩,⟨(R u82 Z1319 82),Z3868,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u39 Z2021 39)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z2804 u102 102) u114 114),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1046 u17 17),Z3543,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3914,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R (R u43 (R Z2196 u35 35) 43) u47 47) u59 59)⟩,⟨⟨Z654,(R u57 Z2972 57),Z654,Z654⟩,⟨(R u82 Z1120 82),Z3683,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1620 32),Z3977,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2332⟩,⟨⟨Z781,(R u63 Z3267 63),Z781,Z781⟩,⟨(R u32 Z1197 32),Z3803,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u34 Z1916 34),Z4129,(R u34 Z1916 34),(R u34 Z1916 34)⟩,Z2472⟩⟩,⟨⟨⟨(R u39 Z309 39),(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u18 Z981 18),Z3456,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3880,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,(R u57 (R u43 Z2067 43) 57)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z2881 u55 55),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R Z1070 u69 69) u81 81),Z3596,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3940,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u124 Z2268 124)⟩,⟨⟨Z671,(R (R u124 Z3123 124) u128 128),Z671,Z671⟩,⟨(R (R Z1151 u31 31) u55 55),Z3721,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z4055,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,Z2343⟩,⟨⟨(R u32 Z791 32),(R u63 (R u32 Z3274 32) 63),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1212,Z3823,Z1212,Z1212⟩,⟨(R u39 Z1962 39),Z4140,(R u39 Z1962 39),(R u39 Z1962 39)⟩,(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u39 Z320 39),Z2755,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1025,Z3491,Z1025,Z1025⟩,⟨Z1394,Z3884,Z1394,Z1394⟩,(R u34 Z2119 34)⟩,⟨⟨Z628,(R (R Z2909 u119 119) u128 128),Z628,Z628⟩,⟨(R u18 Z1077 18),Z3620,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u32 Z1503 32),Z3952,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z726,(R Z3201 u61 61),Z726,Z726⟩,⟨(R (R Z1177 u95 95) u119 119),Z3756,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 Z1811 34),Z4064,(R u34 Z1811 34),(R u34 Z1811 34)⟩,Z2359⟩,⟨⟨(R u82 Z906 82),Z3323,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3835,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R (R (R u39 (R Z1984 u35 35) 39) u47 47) u55 55),(R (R (R u51 Z2616 51) u55 55) u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577048 ok2577048)
