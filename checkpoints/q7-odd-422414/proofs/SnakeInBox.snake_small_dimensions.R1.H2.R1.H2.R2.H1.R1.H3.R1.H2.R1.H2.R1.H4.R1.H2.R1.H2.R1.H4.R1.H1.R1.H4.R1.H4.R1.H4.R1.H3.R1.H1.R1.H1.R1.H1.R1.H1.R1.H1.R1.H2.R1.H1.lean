import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573160 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3244397) (lf 141838208024582) (lf 141838208024582)) (lf 25841409253391) (lf 129207314800843) (lf 15772246187)) (node (node (lf 96216999387275) (lf 131951596797976) (lf 96216999387275) (lf 96216999387275)) (lf 1089973376486105234) (lf 63228026200147) (lf 68727597867093)) (node (node (lf 7969822186296669536392) (lf 133053792796736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 8120901705) (lf 1056833)) (node (lf 1035927981531660455) (lf 12953526449) (lf 1585337443887579224) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 14832738507) (lf 139104396091565)) (node (node (lf 5570224147) (lf 138548935098396) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 1089990970954121427) (lf 1135043461982617780)) (node (node (lf 837755303000948874) (lf 136353804124246) (lf 837755303000948874) (lf 837755303000948874)) (lf 102816351084699) (lf 51133398212635) (lf 3277077)) (node (lf 15637815465) (lf 47834057990151) (lf 1612345848116297798) (lf 3342667))) (node (node (node (lf 900812294652559497) (lf 3383707) (lf 900812294652559497) (lf 900812294652559497)) (lf 132503030833297) (lf 12322848423038629232654) (lf 1974385)) (node (node (lf 46731190542357) (lf 113261375242286) (lf 46731190542357) (lf 46731190542357)) (lf 101167352037526) (lf 14295916693) (lf 136905573990584)) (node (node (lf 10537345169) (lf 138554169589866) (lf 10537345169) (lf 10537345169)) (lf 68723570860061) (lf 6241869901) (lf 3162411)) (node (lf 96218878664843) (lf 1035945575462789254) (lf 66527500755017) (lf 3211609))) (node (node (node (lf 7453250302387237781643) (lf 126453501706256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225610002451) (lf 101553901283135817486237712) (lf 1666395641519685682)) (node (node (lf 118209782145159) (lf 105565599039546) (lf 118209782145159) (lf 118209782145159)) (lf 66524279021593) (lf 119311441748119) (lf 139104597410012)) (node (lf 56628540153895) (lf 139100906021021) (lf 139103053652125) (lf 3473719)) (node (lf 7315365933) (lf 15638012041) (lf 1925227) (lf 3342691)))) (node (node (node (node (lf 9799024774) (lf 3408241) (lf 9799024774) (lf 9799024774)) (lf 1360112928808026126) (lf 1053955576194228362) (lf 62129722712141)) (node (node (lf 113811198713999) (lf 1277980) (lf 113811198713999) (lf 113811198713999)) (lf 7852171315) (lf 63227757748243) (lf 13724936103172250435636)) (node (node (lf 32437539397643) (lf 119860592590926) (lf 32437539397643) (lf 32437539397643)) (lf 9150418326558640242840) (lf 136903762043093) (lf 3285391)) (node (lf 3825541159) (lf 696397) (lf 1859683) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 15906513101) (lf 1135039063399170220)) (node (node (lf 82814444134824463330082835) (lf 1572928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146674501828646) (lf 1089990970954113170) (lf 66528305946681)) (node (node (lf 981886983751221386) (lf 131956025983066) (lf 981886983751221386) (lf 981886983751221386)) (lf 103366643761306) (lf 12765570287405265141786) (lf 3490077)) (node (lf 1400875) (lf 12027736546106405347334) (lf 15638257891) (lf 3457359))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (lf 132504104607889) (lf 14027448463) (lf 13577380161132188991568)) (node (node (lf 954862087519248530) (lf 131953073193006) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 16443482325) (lf 68727329366109)) (node (node (lf 10470228112) (lf 136355683172466) (lf 10470228112) (lf 10470228112)) (lf 68723839311917) (lf 8389369941) (lf 3408175)) (node (lf 129205167055019) (lf 7047028807) (lf 13282196226605859799080) (lf 3539291))) (node (node (node (lf 112709673787531) (lf 136349106503696) (lf 112709673787531) (lf 112709673787531)) (lf 11289920815357093109778) (lf 114912858284177) (lf 134706483585203)) (node (node (lf 963870386017198214) (lf 126456320278586) (lf 963870386017198214) (lf 963870386017198214)) (lf 101717107974297) (lf 118761685926038) (lf 1139544861982818492)) (node (lf 56628540137479) (lf 139101174472877) (lf 1135028616763637916) (lf 3277113)) (node (lf 15906218155) (lf 58829174317131) (lf 58830516477995) (lf 3457383)))) (node (node (node (node (lf 4764852231) (lf 3506545) (lf 4764852231) (lf 4764852231)) (lf 11745452199) (lf 6241755211) (lf 68727060930637)) (node (node (lf 927820697673220230) (lf 113260167282716) (lf 927820697673220230) (lf 927820697673220230)) (lf 7852236853) (lf 12470512453668838203410) (lf 139104664576213)) (node (node (lf 10404224881745549475850) (lf 133054732320846) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 33539064422427) (lf 136903762043033) (lf 3449251)) (node (lf 7046897705) (lf 1745101) (lf 194621209395299) (lf 3342661))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783085) (lf 8707854109071898132620) (lf 1974447)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 7852433491) (lf 13872528070710125068344)) (node (node (lf 10537361557) (lf 128658296356966) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 120410684874907) (lf 3227941)) (node (lf 32438747488267) (lf 127008023060679) (lf 15504007367) (lf 3162451))) (node (node (node (lf 11476770955) (lf 1179664) (lf 11476770955) (lf 11476770955)) (lf 8855301943827497287824) (lf 5436465229) (lf 16175177937)) (node (node (lf 47832446984211) (lf 113261912113206) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136297) (lf 48934106587207) (lf 14020102025498824900700)) (node (lf 160532187676712) (lf 106115557187765) (lf 8389369885) (lf 3522863)) (node (lf 1053944578930204810) (lf 14027399367) (lf 136905372803273) (lf 3408225))) (node (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (lf 102816485367955) (lf 1080978823360118984) (lf 134156727763122)) (node (node (lf 48932092846089) (lf 136351925076026) (lf 48932092846089) (lf 48932092846089)) (lf 136902151184567) (lf 1777753) (lf 8658067569)) (node (lf 100617059377319) (lf 9298010295745849426076) (lf 778319) (lf 3506491)) (node (lf 12684992653) (lf 58829979607051) (lf 1630361895557480490) (lf 3309929)))) (node (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (lf 35737416622125) (lf 7315529805) (lf 139104396091627)) (node (node (lf 7674638247921714299016) (lf 128653330300956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 133605361377491) (lf 139104664330421)) (node (node (lf 120407060603019) (lf 126458199326806) (lf 120407060603019) (lf 120407060603019)) (lf 1414162721943142426) (lf 977398781112287384) (lf 3383707)) (node (lf 11342766217) (lf 56630151028807) (lf 16242262243) (lf 3162443))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783057) (lf 43435743043599) (lf 1892559)) (node (node (lf 14161436819) (lf 2031736) (lf 14161436819) (lf 14161436819)) (lf 828762948696850582) (lf 7852499029) (lf 136905641107641)) (node (node (lf 121508719730843) (lf 138553901154406) (lf 121508719730843) (lf 121508719730843)) (lf 33539064504349) (lf 990912328639266970) (lf 3162407)) (node (lf 10994520702001000833034) (lf 127008023044231) (lf 1908841) (lf 3424599))) (node (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (lf 63225878454323) (lf 62127843434513) (lf 1990771)) (node (node (lf 100615582834823) (lf 128655075131446) (lf 100615582834823) (lf 100615582834823)) (lf 66524279119897) (lf 12617996333166656897046) (lf 139104664527069)) (node (lf 12081004712) (lf 103916399665309) (lf 139103053766861) (lf 3326259)) (node (lf 4094009387) (lf 14564335817) (lf 1117024664621465800) (lf 3514795))) (node (node (node (lf 43431850270727) (lf 117657945423896) (lf 43431850270727) (lf 43431850270727)) (lf 133602945163411) (lf 1728595) (lf 66528306159701)) (node (node (lf 14563877015) (lf 119859653066816) (lf 14563877015) (lf 14563877015)) (lf 106115288703129) (lf 5973401625) (lf 1056889)) (node (lf 100617059360903) (lf 11806492703664571351088) (lf 6376071249) (lf 3375425)) (node (lf 1433647) (lf 113813212455051) (lf 130307900334251) (lf 3441003))))) (node (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 120410416439435) (lf 1062978719843958954)) (node (node (lf 113809185431691) (lf 133051108442136) (lf 113809185431691) (lf 113809185431691)) (lf 1482805) (lf 63227623530515) (lf 68727597867061)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 5973286937) (lf 3162371)) (node (lf 1035923583082487942) (lf 106115490054320) (lf 1585337443887579216) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 15906480331) (lf 139104127393965)) (node (node (lf 3422773267) (lf 1425454) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 981902380739747986) (lf 2039929)) (node (node (lf 981870491076804746) (lf 138552827412566) (lf 981870491076804746) (lf 981870491076804746)) (lf 846779546229620890) (lf 12765570287955625001034) (lf 3522841)) (node (lf 12416524425) (lf 56630151012359) (lf 1612345848116297766) (lf 3359055))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (lf 106114751733905) (lf 114912858300615) (lf 62129722695729)) (node (node (lf 10182981059645284720658) (lf 117659421818926) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617260679318) (lf 14832836821) (lf 1121530463204868280)) (node (node (lf 12953297049) (lf 133057014022256) (lf 12953297049) (lf 12953297049)) (lf 35738221977629) (lf 8389369947) (lf 3244331)) (node (lf 102815948431499) (lf 1646665) (lf 66527500754985) (lf 3359067))) (node (node (node (lf 1155085) (lf 128652524994576) (lf 1155085) (lf 1155085)) (lf 63225878437907) (lf 132505178595533) (lf 1666395090623021106)) (node (node (lf 819738705199775878) (lf 113262180548666) (lf 819738705199775878) (lf 819738705199775878)) (lf 94298575369917379513745432) (lf 119311441649815) (lf 139104597409980)) (node (lf 30239724199943) (lf 106115557138589) (lf 1135028616763703500) (lf 3506487)) (node (lf 11879686315) (lf 8560262142083443769480) (lf 59930565173323) (lf 3359079)))) (node (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 1053962173263995018) (lf 62129722712109)) (node (node (lf 113811198697611) (lf 100066027552796) (lf 113811198697611) (lf 113811198697611)) (lf 4094107701) (lf 63228026183699) (lf 139104933028083)) (node (node (lf 50031738724379) (lf 126457662455886) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405299277976) (lf 119311441764505) (lf 3293443)) (node (lf 3825606697) (lf 178126521466952) (lf 63229100089443) (lf 3227973))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446953) (lf 14027432077) (lf 1974507)) (node (node (lf 10403094675) (lf 1687630) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828630) (lf 1744981) (lf 66527500640313)) (node (node (lf 1286173) (lf 133055537627226) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 121510733439179) (lf 3522845)) (node (lf 32438747504683) (lf 12027736550504451858438) (lf 128108608643271) (lf 3490127))) (node (node (node (lf 2885902347) (lf 3539327) (lf 2885902347) (lf 2885902347)) (lf 7084346957107568115856) (lf 13893198023) (lf 13577380161132188991536)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 14832803989) (lf 68727329366077)) (node (node (lf 12886179992) (lf 138554706460786) (lf 12886179992) (lf 12886179992)) (lf 68723839311901) (lf 6241820701) (lf 3440943)) (node (lf 129205167022219) (lf 5973352521) (lf 136905372803303) (lf 3244381))) (node (node (node (lf 95118293049483) (lf 138548129792016) (lf 95118293049483) (lf 95118293049483)) (lf 102816619602099) (lf 132505178595473) (lf 133605898215603)) (node (node (lf 963870385950048390) (lf 128655343566906) (lf 963870385950048390) (lf 963870385950048390)) (lf 136901614297269) (lf 972895731106496662) (lf 1056863)) (node (lf 10846928735012546469894) (lf 139101174472861) (lf 1135028616360984732) (lf 3359035)) (node (lf 12685025453) (lf 58829979639883) (lf 1630362445917470794) (lf 3506535)))) (node (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (lf 11745452175) (lf 7315497035) (lf 68727060930605)) (node (node (lf 10035389090457605750796) (lf 117658213859356) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12416622771) (lf 120410953392339) (lf 139104664576181)) (node (node (lf 102814874558611) (lf 136353267253326) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001642) (lf 136903762026649) (lf 3482023)) (node (lf 7046766601) (lf 14228750536) (lf 133606435250403) (lf 3162439))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (lf 97318524526737) (lf 1695823) (lf 1925351)) (node (node (lf 14161207443) (lf 1917034) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 6241853525) (lf 13872528070709319761976)) (node (node (lf 10537361549) (lf 131956831289446) (lf 10537361549) (lf 10537361549)) (lf 35738222026797) (lf 120960977617098) (lf 3260709)) (node (lf 58827831894059) (lf 118210990497927) (lf 15504007335) (lf 3293523))) (node (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 5436465225) (lf 16175177905)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136281) (lf 48934106488855) (lf 14020102025498824900668)) (node (lf 1417385) (lf 106115557187757) (lf 105181121517887267174711324) (lf 3309873)) (node (lf 1053944579064422538) (lf 14564270279) (lf 136905372803241) (lf 3440993))) (node (node (node (lf 918828892453707914) (lf 102264782405656) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213615283) (lf 1080978823360118928) (lf 133605831098546)) (node (node (lf 10330573028832560988180) (lf 138550948364346) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 101717107875993) (lf 5973401685) (lf 1056893)) (node (lf 96218610196615) (lf 9298023808193998979228) (lf 6376087639) (lf 3522875)) (node (lf 15906349229) (lf 12175256455500821782538) (lf 15906726115) (lf 3342697)))) (node (node (node (node (lf 11208302727) (lf 3473779) (lf 11208302727) (lf 11208302727)) (lf 62125695688749) (lf 5436448781) (lf 139104127639757)) (node (node (lf 1204243) (lf 131951865233436) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 120410953375891) (lf 1135043461982863540)) (node (node (lf 120409073885339) (lf 128657222615126) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 1117012018828214424) (lf 3490065)) (node (lf 15637749927) (lf 56630687899719) (lf 1892455) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 12322848423588720623686) (lf 1892527)) (node (node (lf 15944596496403) (lf 2064508) (lf 15944596496403) (lf 15944596496403)) (lf 101167352135846) (lf 14564368595) (lf 136904835801273)) (node (node (lf 14832345237) (lf 131957099724906) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 120410617757850) (lf 3211559)) (node (lf 10994736874783114616842) (lf 1035945575865450695) (lf 66528037642343) (lf 3473751))) (node (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (lf 63225475784723) (lf 7583965261) (lf 63228563054643)) (node (node (lf 118207768879239) (lf 131953610063926) (lf 118207768879239) (lf 118207768879239)) (lf 35737953443865) (lf 12617996333166656798742) (lf 139104664527037)) (node (lf 1368103) (lf 139100906021045) (lf 121510733389981) (lf 3359031)) (node (lf 4094042157) (lf 15638077641) (lf 1117024664621465768) (lf 3539297))) (node (node (node (lf 43433863553039) (lf 119856968712216) (lf 43433863553039) (lf 43433863553039)) (lf 133603213598867) (lf 50033618231379) (lf 66528306159669)) (node (node (lf 14563877013) (lf 126456722931776) (lf 14563877013) (lf 14563877013)) (lf 136902151184565) (lf 66526426882073) (lf 8658034753)) (node (lf 127005875364007) (lf 1441222253865304120) (lf 6241853521) (lf 3408193)) (node (lf 26941189349415) (lf 129207314784459) (lf 130307900137643) (lf 3457387))))) (node (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 129206509461643) (lf 1941613)) (node (node (lf 96216999387271) (lf 136349643374616) (lf 96216999387271) (lf 96216999387271)) (lf 3825639475) (lf 63228026216531) (lf 13724918087124272185396)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 8120901657) (lf 3187075)) (node (lf 1384489) (lf 630857) (lf 1585337443887546448) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 13758980237) (lf 1135039063399416012)) (node (node (lf 5570256915) (lf 1490998) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 1089988771796639890) (lf 66528306077785)) (node (node (lf 981886983818403986) (lf 126458467762266) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366643826858) (lf 12765570287955625000986) (lf 3244315)) (node (lf 15637881001) (lf 56630687883271) (lf 1612345848116068390) (lf 3408207))) (node (node (node (lf 1812062219) (lf 3441023) (lf 1812062219) (lf 1812062219)) (lf 132504104607913) (lf 14027448523) (lf 62129722499121)) (node (node (lf 954848893111279762) (lf 119858445107246) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515577) (lf 16443449557) (lf 136904768684216)) (node (node (lf 12953297041) (lf 136355548954736) (lf 12953297041) (lf 12953297041)) (lf 68723839311925) (lf 6241869853) (lf 3309867)) (node (lf 129205167038635) (lf 5436416071) (lf 66528037642281) (lf 3391835))) (node (node (node (lf 86321394720907) (lf 131951059927056) (lf 86321394720907) (lf 86321394720907)) (lf 11289668611578937106450) (lf 114912858316945) (lf 134706483716307)) (node (node (lf 963853893275631750) (lf 117660227125306) (lf 963853893275631750) (lf 963853893275631750)) (lf 94300641405253634983526424) (lf 118211661586583) (lf 139104597278908)) (node (lf 56628540203047) (lf 139101174472885) (lf 995415378645057692) (lf 3522871)) (node (lf 12684992683) (lf 1663051) (lf 59930565173291) (lf 3408231)))) (node (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 11879702699) (lf 1679437) (lf 68726792478797)) (node (node (lf 113811198697607) (lf 102265050841116) (lf 113811198697607) (lf 113811198697607)) (lf 3825639445) (lf 12470404365078758055954) (lf 136905641320661)) (node (node (lf 50031738707987) (lf 128656685744206) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 136903762043081) (lf 3326211)) (node (lf 7046832169) (lf 1679561) (lf 194620672491619) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 15906611405) (lf 1974503)) (node (node (lf 12013707411) (lf 1753174) (lf 12013707411) (lf 12013707411)) (lf 1396146674501730326) (lf 5973385299) (lf 13872528070710125199448)) (node (node (lf 10478164998020038606868) (lf 136354072559706) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 102816283967642) (lf 121510733439131) (lf 3178789)) (node (lf 58827026571307) (lf 118211393167559) (lf 15638257863) (lf 3539279))) (node (node (node (lf 5033385995) (lf 83572547584016) (lf 5033385995) (lf 5033385995)) (lf 8855234388183685070992) (lf 936862535504150670) (lf 13577380161132188794928)) (node (node (lf 30238247673875) (lf 102266795671606) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 16443416725) (lf 68727329235005)) (node (node (lf 12886179984) (lf 138555109113976) (lf 12886179984) (lf 12886179984)) (lf 68723570810909) (lf 8389369933) (lf 3457327)) (node (lf 1053944579064430763) (lf 7047094345) (lf 136904835915977) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 100617462112403) (lf 132505178579089) (lf 134156727894226)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 118761685827734) (lf 25636634718)) (node (lf 10847144907794660253702) (lf 139100905906333) (lf 778331) (lf 3391803)) (node (lf 11879686285) (lf 50033081278475) (lf 1630362445917470762) (lf 3539303)))) (node (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 5167996941) (lf 13429788191944845393964)) (node (node (lf 10035389090457605750792) (lf 119857237147676) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12685058227) (lf 133605092925651) (lf 139104933028053)) (node (node (lf 120407060603027) (lf 138552290541646) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001626) (lf 136903761928345) (lf 3514795)) (node (lf 11879653543) (lf 1630279) (lf 15705358563) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 44535523139655) (lf 1925327)) (node (node (lf 12013756563) (lf 1966192) (lf 12013756563) (lf 12013756563)) (lf 101717107859607) (lf 7852466261) (lf 136905641238745)) (node (node (lf 12684861595) (lf 133056342933606) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 120960977617050) (lf 3309861)) (node (lf 58827026554891) (lf 127008023109831) (lf 127008828350631) (lf 3342675))) (node (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (lf 32439284441139) (lf 7583965263) (lf 132507057856689)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 47834326425623) (lf 14020102025498824769596)) (node (lf 1482921) (lf 106115557187741) (lf 139103053766869) (lf 3162419)) (node (lf 1417261) (lf 15638012103) (lf 132506789159081) (lf 3473761))) (node (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 1080978823360086160) (lf 2007157)) (node (node (lf 10330573028832560988168) (lf 113262583201856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 136901614297257) (lf 5973401673) (lf 8658067521)) (node (lf 100616656707719) (lf 1581121) (lf 6376087631) (lf 3277117)) (node (lf 15906218125) (lf 12175328519691929477130) (lf 15906726091) (lf 3359083)))) (node (node (node (node (lf 10134610055) (lf 3506547) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 7315628109) (lf 139104127639725)) (node (node (lf 5570207763) (lf 133051376877596) (lf 5570207763) (lf 5570207763)) (lf 16443187381) (lf 133605092909203) (lf 1117027414004367540)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 1794139) (lf 3522833)) (node (lf 12416589993) (lf 56629748359175) (lf 57731273482311) (lf 3244363))) (node (node (node (lf 900812294115631238) (lf 3473789) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751766673) (lf 12322848423588720623630) (lf 1695919)) (node (node (lf 46731190509587) (lf 100067235512366) (lf 46731190509587) (lf 46731190509587)) (lf 101167352135830) (lf 14832804051) (lf 136905574121688)) (node (node (lf 14832607389) (lf 133056611369066) (lf 14832607389) (lf 14832607389)) (lf 33539064438813) (lf 1810525) (lf 3309863)) (node (lf 10994736881380184383498) (lf 963883583378350214) (lf 62129454243913) (lf 3490135))) (node (node (node (lf 13624369291) (lf 117657408552976) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 7583965257) (lf 1666395641519816786)) (node (node (lf 118209782161559) (lf 136351656640566) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023593) (lf 12617996332616565440534) (lf 139104664395965)) (node (lf 30239724216359) (lf 103916399599773) (lf 139103053766813) (lf 3408183)) (node (lf 3288702989) (lf 15638143177) (lf 1080992019110232232) (lf 3162467))) (node (node (node (lf 43433863536651) (lf 126454038577176) (lf 43433863536651) (lf 43433863536651)) (lf 837769598330101906) (lf 63227757764691) (lf 68727329415253)) (node (node (lf 14564139161) (lf 128655746220096) (lf 14564139161) (lf 14564139161)) (lf 136901614280857) (lf 8120901717) (lf 1056881)) (node (lf 127005875298439) (lf 1441222253865304112) (lf 12987084340327049003088) (lf 3440961)) (node (lf 26941189349391) (lf 120410282221707) (lf 15772442827) (lf 3506539))))) (node (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 129207314768011) (lf 68727060930667)) (node (node (lf 113809185431687) (lf 138548666662936) (lf 113809185431687) (lf 113809185431687)) (lf 4094074931) (lf 50033618214931) (lf 13724936101522781667380)) (node (node (lf 50029725442067) (lf 117661569302606) (lf 50029725442067) (lf 50029725442067)) (lf 7084382990303170461848) (lf 103972048106303450790821912) (lf 3227907)) (node (lf 3288670247) (lf 696393) (lf 1585337443753328720) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 14832771277) (lf 1080994218401956012)) (node (node (lf 5570453523) (lf 1523770) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 1089990970819895442) (lf 66528306077753)) (node (node (lf 981886983818403978) (lf 128657491050586) (lf 981886983818403978) (lf 981886983818403978)) (lf 103366643826842) (lf 12765570287955624935450) (lf 3391773)) (node (lf 15637749897) (lf 12027664488512367419398) (lf 1612345298024710182) (lf 3440975))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (lf 132503030800529) (lf 14027448519) (lf 62129454063665)) (node (node (lf 954862087250813074) (lf 126455514972206) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558581) (lf 14564368533) (lf 2072701)) (node (node (lf 12953264273) (lf 138554572243056) (lf 12953264273) (lf 12953264273)) (lf 35738221912093) (lf 68725718605853) (lf 3359023)) (node (lf 102816082649227) (lf 5973286983) (lf 13282196222757367775272) (lf 3490139))) (node (node (node (lf 95117487743115) (lf 133050571571216) (lf 95117487743115) (lf 95117487743115)) (lf 11289920813158069854226) (lf 132505178595529) (lf 134706483716275)) (node (node (lf 963870386017198226) (lf 119859250413626) (lf 963870386017198226) (lf 963870386017198226)) (lf 106115288719541) (lf 118761685926086) (lf 139104060407996)) (node (lf 56628003266567) (lf 106115557073053) (lf 1135028616763703452) (lf 3211577)) (node (lf 11611234445) (lf 50033081294923) (lf 59930564976683) (lf 3424615)))) (node (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 5436448843) (lf 68726792478765)) (node (node (lf 783705509597364358) (lf 105563585773596) (lf 783705509597364358) (lf 783705509597364358)) (lf 7852204085) (lf 12470512451469814947858) (lf 136905641320629)) (node (node (lf 50031738707979) (lf 131955220676686) (lf 50031738707979) (lf 50031738707979)) (lf 33539064487979) (lf 119311441666201) (lf 3350935)) (node (lf 3825541129) (lf 1745097) (lf 194621209362531) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (lf 91880723694654925561987088) (lf 14832738445) (lf 1974479)) (node (node (lf 10403111059) (lf 1785946) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 6241820755) (lf 13872528070710125199416)) (node (node (lf 10478164998020038606860) (lf 138553095848026) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1548349) (lf 121510733373595) (lf 3195173)) (node (lf 58827831877675) (lf 113812943986823) (lf 15638257831) (lf 3211601))) (node (node (node (lf 10403029131) (lf 85771570872336) (lf 10403029131) (lf 10403029131)) (lf 8855301943827497320592) (lf 1712209) (lf 13577380161131920359472)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 1761367) (lf 68726792364093)) (node (lf 12886147216) (lf 95509714816837451367415836) (lf 6241755165) (lf 3506479)) (node (lf 1053937981860438154) (lf 7047159881) (lf 136904835915945) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 1245208) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 132505178546321) (lf 134156727894194)) (node (node (lf 48932092846101) (lf 133053390143546) (lf 48932092846101) (lf 48932092846101)) (lf 106115288719513) (lf 118211594469526) (lf 8658067577)) (node (lf 10847144912192706764806) (lf 7084401006900703232156) (lf 778327) (lf 3473723)) (node (lf 15906250925) (lf 58829174300683) (lf 1630362445917274154) (lf 3211625)))) (node (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 6241787981) (lf 13429788193594314162220)) (node (node (lf 10035389090457605734408) (lf 126454307012636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12148170901) (lf 133605361361107) (lf 139104933028021)) (node (node (lf 102814874558603) (lf 119861129461846) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272302936090) (lf 1117012018962530504) (lf 3547567)) (node (lf 12416524455) (lf 47834058006599) (lf 16242229475) (lf 3342663))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 44535523106831) (lf 1925295)) (node (node (lf 14161240211) (lf 1982578) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 5973385237) (lf 136905641238713)) (node (node (lf 14832345243) (lf 136354877866086) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 120960977551514) (lf 3326245)) (node (lf 58827831861259) (lf 118211393151111) (lf 1044962122311188646) (lf 3359063))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 5436465169) (lf 1085497268139327664)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 12617996333166656897094) (lf 14020102025498287898684)) (node (lf 1482925) (lf 139101174472891) (lf 121510733455517) (lf 3277107)) (node (lf 3288703019) (lf 13490512009) (lf 136904835670185) (lf 3490145))) (node (node (node (lf 25839664226311) (lf 113259898847256) (lf 25839664226311) (lf 25839664226311)) (lf 133603213631667) (lf 1080978823225868432) (lf 68727597867123)) (node (node (lf 12416393367) (lf 117660629778496) (lf 12416393367) (lf 12416393367)) (lf 136901614297241) (lf 8120901719) (lf 8658034801)) (node (lf 127005875314855) (lf 35738222010417) (lf 6376054863) (lf 3350935)) (node (lf 8707709976289488486540) (lf 120410416455883) (lf 15906726059) (lf 3391851)))) (node (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 14027432139) (lf 139104396091597)) (node (node (lf 3422740499) (lf 136349911810076) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 133605361344659) (lf 1135041812513849524)) (node (node (lf 120409073868939) (lf 133055269191766) (lf 120409073868939) (lf 120409073868939)) (lf 103916399583387) (lf 51133398278219) (lf 3490067)) (node (lf 11879653513) (lf 56630687948871) (lf 57731273482279) (lf 3293515))) (node (node (node (lf 900812294652502150) (lf 3359103) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607917) (lf 12322848423588720590862) (lf 1080992568866095278)) (node (node (lf 29139004497941) (lf 105564793733166) (lf 29139004497941) (lf 29139004497941)) (lf 828762948696850582) (lf 16443416787) (lf 136905574121656)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860077) (lf 6241869909) (lf 3326247)) (node (lf 102816082665643) (lf 1035941177416278150) (lf 62129454243881) (lf 3539287))) (node (node (node (lf 13624500363) (lf 119856431841296) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 7583965201) (lf 1666395641519816754)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023577) (lf 119311441748167) (lf 139104127525053)) (node (lf 56628003282983) (lf 139100906021037) (lf 139103053717661) (lf 3424567)) (node (lf 7315267629) (lf 14564270217) (lf 1117020816129196200) (lf 3309923))) (node (node (node (lf 43433863536647) (lf 128653061865496) (lf 43433863536647) (lf 43433863536647)) (lf 1089971177462849682) (lf 47834460741651) (lf 68727329415221)) (node (node (lf 119309428007049) (lf 131954281152576) (lf 119309428007049) (lf 119309428007049)) (lf 106115288604825) (lf 5973385241) (lf 8657969217)) (node (lf 819750800968704134) (lf 1441222253865271344) (lf 1585318752055656528) (lf 3473729)) (node (lf 26941189316623) (lf 129206375243915) (lf 15772442795) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22fa4a7c49909cd 0x21624a8c225045a 0x214e4a888530446 0x11544a8c5710875) (w 0x25561ec839292a7 0x1f8a4abc3950b41 0x256e3bc89599082 0x16ec4aec50510f9)) (q (w 0x2586420877892bf 0x258e4a285051101 0xc9a4b2c057011d 0x1c5c3c14967815e) (w 0x25764ae893692d3 0x20aa4b5c103064d 0x25be3be896d905a 0x25c6415882d1015))) (q (q (w 0xe4a4b9c3d90a35 0x21043a349758a1e 0x20ac41687d292ef 0x1ac44bcc5851057) (w 0x25f62dd86ac92f7 0x1bb24bfc8490dd9 0x20a44c0c719107e 0x261642088289307)) (q (w 0x1bb43e78841107d 0x20a24c4c585130f 0x16ec4be85a112b2 0x1dae420876a9317) (w 0x2636499845f10c1 0x263e45a845f10a1 0x5443c787cd0e69 0x1ac24c9c38b1323)))) (q (q (q (w 0x1c4c3f449959306 0xaf24ccc5a7132f 0x260c4be499b832e 0x1d1e4b08746933b) (w 0x14ca4b0c9850eb5 0xb1415e49858802 0x268624c8532933f 0x201a4d1c41f12a9)) (q (w 0x193c41f89a59082 0x269e2dd883f8dda 0x26a623284690725 0x20024d5c7cf0b09) (w 0x185439889ad904e 0x26b43c549af82a2 0x1c6a4d6c38b0c2a 0x594101471b8fb2))) (q (q (w 0x26ce13b83249363 0x226a4dac22306fd 0x16124dbc9290a8a 0x36c27649b988be) (w 0x26f62b688ae9377 0x229c4dfc1b30409 0x1aac32749c19146 0x201c1bf85851387)) (q (w 0x224e2c7790f9e 0x20cc3aa49c784f6 0x544133872d0eab 0x272616782a884cf) (w 0x1a824e5c33706f1 0xcec36949cd853a 0x192a4e7c6ef0d06 0xfa4e8c21f0b8a))))) (q (q (q (q (w 0xf6427649d38036 0x26943f149d587a2 0xe4a4ebc6490fc7 0x27661e883bf08c6) (w 0x9f24b5c32f12d5 0x7a437149db8526 0x144436249dd83ca 0x2786345867093bf)) (q (w 0x1f4217cc2f902b1 0x22ea4f1c8391076 0x1f5a4f2c8a906d6 0x27a63c089e78fb2) (w 0x203c3d449eb8b06 0x27b638088a88f53 0x1d3c3d5c7d90f55 0x27c6388875e93df))) (q (q (w 0x27ce41c883b0ef5 0x27d608a81190011 0x1f3c3e1c8410f85 0x27e638a877093ef) (w 0x1f1a4fdc83b0ed9 0x27d447349f993f2 0x44c08b800893eb 0x1cca4fac9f513fb)) (q (w 0x30c0a88721100a 0xe2c38787908187 0x211437647218e6e 0xbe617f82f8908b) (w 0xbfe2ac83f70a6d 0xdf24bac50b12e9 0x1c4c3a649ff93d2 0x49c00381249403)))) (q (q (q (w 0x23d431e88be824b 0x22ac2bb88ac824f 0x280e420875a917f 0x1ac2502c9610559) (w 0x280c3bc4a0792de 0x282e12983149413 0x1ee238ac7150ec5 0x21043db47b9905a)) (q (w 0x193c38b88128f6f 0x26043bc47838f06 0x211a507c37d141b 0x1d36376874d101e) (w 0x1c5c3a84a11840e 0x1e9e3dc87a68ea3 0x2372509c5590725 0x1f3a50ac8d309ee))) (q (q (w 0x160c26d8a178f6e 0x286e41d88389433 0x56250ec5110d81 0x20d43974a1f8336) (w 0xaf23b3c1510ece 0x8c40ac4a2185ee 0x9a438487569447 0x1e1c1c542698e66)) (q (w 0x54438787368e13 0xe2c14689908e1f 0x1d5e34586c08e6f 0xc924c8c2351445) (w 0x288e1a9838303c6 0x1b04362868f143d 0x28961ab8326943f 0x289e193805b0649)))))) (q (q (q (q (q (w 0x22514c9870b05 0x126c2744a2b838e 0x28be11d8382945b 0x19ba4f1c9e30b0d) (w 0x94c1934a318d16 0x28d642087a29467 0x20ec3e24a378f9e 0x1bd437789028f8b)) (q (w 0x22a437d88b89473 0x28f634586bc9477 0x28fe37b86ff1205 0x182520c6f91171) (w 0x100c2994a43824a 0x24d42428924948b 0xcdc19a88a0948f 0x292e1a58a0e9493))) (q (q (w 0x29364748335112d 0x193a527c5bb0b49 0x1d9c1724a518fc6 0x1d9e2b788ac85cb) (w 0x22dc529c58b1165 0x295e14b80c894ab 0x2512424c7d91091 0xc9252cc6fd0df2)) (q (w 0xaf252dc35104d6 0x203252ec0d504ea 0xe4423b4a5f8e26 0x21043fa4477871e) (w 0x1aca530c8290feb 0xc5a4b8c64912e2 0xc22531c3410366 0xdfa532c15302ae)))) (q (q (q (w 0x20b440c4a678442 0x29ae08d814894d3 0x92a40ac8411029 0x65c0c0424b833a) (w 0x29b61db80289083 0x29be36a89f306f5 0x29c646a81651249 0x1d72539c815100d)) (q (w 0x25c23aec8171076 0x25c637586070b76 0x29d6149829b064d 0x73a53bc1e302b1) (w 0x29e6193832d03ca 0x1cb453dc8330e05 0x6d453ec1510002 0x19e43584a7f835a))) (q (q (w 0x2a0e28286b09503 0x205a542c6771171 0x6cc10448179076 0x24fc16788fc950f) (w 0x2a1654288ba9513 0x2a2e102874706f9 0x2546c2530571 0x2022381c7050e06)) (q (w 0x19dc33047059436 0xab44b086b2951f 0x2a4625e856a92c3 0x2a4e16682cf1109) (w 0x232e47881b31195 0xe4a54ac2d310dd 0x97c18c4a9788ce 0x1c5e38b87729533))))) (q (q (q (q (w 0x2a0a3b9c6770da9 0x5942d34a8385a6 0x2a763b588369537 0xdfa54fc5510da1) (w 0x8943274aa1859e 0x2a963758aa388be 0x1e8a553c5bb0d65 0x1c4c3bf47a3934a)) (q (w 0x26962b888aa8eff 0x1b82554c9bd0802 0x1dfc4064aab8cea 0x2ab619786e48eff) (w 0x18643704aaf8cea 0x2ace16788a89563 0x14cc509c5551425 0x2ade262869c956b))) (q (q (w 0x1b92504ca090555 0x18145554ab98532 0x14b41944abb8cba 0x14f433a86e4957b) (w 0x1fee40787fa957f 0xa7c34e476f8ede 0xc52560c6e70dc2 0x6cc2f74ac384be)) (q (w 0x2b1e30286e0958b 0x17b23fbc83b0fed 0x12923b7c3170ede 0x162c2f84ac9897e) (w 0x2b3630286e69597 0x17c440c882d0ff1 0x1c5c18948198cba 0x2b4652f8aa4959f)))) (q (q (q (w 0x1b9a569c1650551 0x20cc3d84ad58992 0x1e6256bc7870f63 0x19dc48a47999066) (w 0x2b6e1ab86e495b3 0x219256ec2170c99 0x88c56fc8c90442 0x214c56f4ae183f2)) (q (w 0x2a9e3758aa695bf 0x240a571c6070dad 0xeb42764ae585a6 0x2ba624c853a95cf) (w 0x1f9a575c6070c99 0x266c0c147e7905a 0x266e1a0888e905b 0x2bb6011802709dd))) (q (q (w 0x13a4577c4c30725 0x1132578c42713aa 0x13b2579c01f004e 0x1af44814af5804e) (w 0x13a257bc6750cee 0x108429a4af987a6 0x2bf61fb839295f7 0x80c2d185e50c95)) (q (w 0x13141ef839295ff 0x2c0e1db84ee9603 0xf4c1c984c30a69 0xb0a582c4ef09d2) (w 0x54c1854b0784a6 0x2c2e25e83929613 0x1af4362829d0d3d 0x9440a9824e961b))))))) (q (q (q (q (q (q (w 0x946129832c849f 0x2c3e47d858b11f9 0x1af255dcabb0bd5 0x1b12588c5b90cea) (w 0x2c561628b138b72 0x201c3a587e915fd 0x1d8438c87110e26 0x16ec156875b0ebe)) (q (w 0x1c460b286eb05a6 0x1772183c293060d 0x1c4e35e86c1034a 0x17ba388c2250e21) (w 0x280410247198ff6 0x1d6e0cb81828e97 0x139a3afc82d0585 0x29ec3c34447888e))) (q (q (w 0x16523b0c38b0002 0x29f23f4c63b0c6e 0x168a53dc25504ba 0x29462dd816514a2) (w 0x1b7457fc29f0d41 0x29463758a50962f 0x19ba58cc1b30edd 0x9dc1614b1b8b12)) (q (w 0x2c7e13b832c963b 0x195a590c3530651 0xcbc3734b23842e 0x2c9e26286e0964b) (w 0x18bc42d82211181 0x175c35e4b2995be 0xe601c83929657 0x2cb637987011209)))) (q (q (q (w 0x16021dec3d30779 0xe442b449ff93fe 0x1c044ff45678ace 0x20463ec88108ad3) (w 0x26ea4ffc49909d1 0x132433649bb92ea 0x2cc624b8535165f 0x2cce2eb850d0d79)) (q (w 0x2cd635e81a50d81 0x54257ccaf909dd 0x10bc04c426984d2 0x3840044b37884e) (w 0x2bec29d4b3981be 0x2d418e812095f7 0x2cf613b86729677 0x2652136c26d0579))) (q (q (w 0x261c2c04b3f8cee 0x2d0e3e288429683 0x150c5a2c6ed0a46 0x1d825a3c56d0de6) (w 0x10221f3c3e707da 0xfb629a853300ba 0x2d2637a834b06f5 0x2d2e14c86690d39)) (q (w 0x281e37d8a0706f5 0x16125a6c6070bd5 0x1d825a7c4db142e 0x1bb223dc48708f6) (w 0x211e4078487908e 0x2d4614c829f0649 0x16ec28289790d65 0x1f5e40887d692f3))))) (q (q (q (q (w 0x1922408c2770cdd 0x1c825a9c5bd08ba 0x1ef2390c151096a 0xca238ac2ab0e2a) (w 0xc040ac4b55865e 0x2d6622a864896af 0x2c7a5adc5451681 0x114c2c24b5d8396)) (q (w 0x2d86282858096bf 0x60a5b1c53d1681 0x210c3764b65832a 0x20e45b4c83b16cf) (w 0x1bb442487bc96d7 0x20ec3e885809093 0x15445a04b6d9072 0x2dc6057875e96df))) (q (q (w 0x2dce0ba82f30581 0x19225bac5431681 0x210a5bbc5810fae 0x1b4241cc8391076) (w 0x1e441c5484396d6 0x275e4eb85a08f23 0x1b5a3dec7d90f79 0x271a41cc6ed1072)) (q (w 0x1c5c4254b798396 0x1d925bdc6ed0632 0xaac42587658f0a 0x942744b7d8dda) (w 0x1e8c3244b7f89ce 0xe0a3d1c45512a6 0xefc2734b81848a 0x2e162788b8396fe)))) (q (q (q (w 0xb025c3c4550b05 0x16025c4c027004a 0x11543264b8b89e2 0x211e423880c971b) (w 0x8c0c14b8f8c92 0x16825c8c2bb057a 0x12fc3894b938fce 0x203c3ea8584972b)) (q (w 0x1a1a406c649101a 0x260c359480f851e 0x1f7441987869307 0x16ec2d047878716) (w 0x1f4c3dc84d8972f 0x2e6617682ba8fa7 0x19ba5cdc0b30579 0xe2a5cec68f04de))) (q (q (w 0x1c14368478b8f16 0x2da43b64b9f8c92 0xc9a5b4c3170edb 0xc6c13e4ba1853e) (w 0x2e962e586bc9747 0x1b825d3c9870af9 0x15b45ba4ba98d16 0x2eae35c82bc96eb)) (q (w 0x2d025d6c39509d5 0x66c2ee4baf89e2 0xe2a5d9c6c51763 0xfec299478f8f1e) (w 0x2ede2c4866c976b 0x19b433982990d41 0x26b60ef89ac9773 0x1b0256bcad70715)))))) (q (q (q (q (q (w 0x1f643e34bbb8a26 0x2ef608f853a8f8f 0x5623b6c76d0629 0x28a2123c2470482) (w 0x2d0c2924bbf8a7a 0xd541934b438dda 0x6960d283829783 0x225e1c39f12a5)) (q (w 0xed42734bc58162 0x2f260ad85a2978f 0xaea5e5c2cd06fd 0x1b025e6c2bd0046) (w 0x6644e94bcf85e2 0x2b60568a5693a7 0x2c5a52bc37515bd 0x1bdc4be4adf8992))) (q (q (w 0x2a0e37c8a8292fb 0x2dca58bc3751651 0x1bf44dc4b2981b2 0x274637b89d09373) (w 0x1e8a4c5c6f71315 0x15bc5a747a38dfa 0x28662b78a18969f 0x292a5b9c6fd16ed)) (q (w 0x1be44bc4a4b8dea 0x271637d89c492f3 0x2385c70b0001 0x1c1c000470d8e1a) (w 0x2a638f80a88003 0x542383c72d02a1 0x1cc40a8471f8e5e 0x1cbe39981508e5b)))) (q (q (q (w 0xe2a0a8c73502a1 0x1e341c547318f12 0x1bb642586ec8717 0x1ca2393c83b0e4d) (w 0x1f6405447298fb2 0x1c763c2871c8153 0x1caa391c7850e45 0x20cc3ee472b8f0a)) (q (w 0x1cd641987928e67 0x1d0239cc8330e71 0x20d43cd47419066 0x1c7e41a871e8f0b) (w 0x2398c8350e61 0x209c3964001904e 0x1e26413878a8e5b 0xe2a397c8050e5d))) (q (q (w 0x1f343cf438b900a 0x1e363e687b28f17 0x1e3a385c7cd0e15 0x1ddc39f478f8f9a) (w 0x1d663bb87588e7f 0x2d2a386c7770e19 0x1bd44e54777897e 0x1e6e3798b748f27)) (q (w 0x1aba3cfc2b313b5 0x20a432586d306ee 0x2d9c4c08a5f1436 0xcd41bd47b3890e) (w 0x1f661f58b448f9b 0x1f7625180b90cdd 0x264a402c3cb1325 0x73a413c5c10b86))))) (q (q (q (q (w 0x2cc3af483380b6 0x16c0914835800a 0x29e2425c3271077 0x14924e5c007016e) (w 0x20dc3e286d512d6 0x19324b5c98116ce 0x1dfc3264847908e 0x2d2e1fe8536968b)) (q (w 0x8fc5bac24502b1 0x2f463b282aa96ef 0x2cba3d3c7a70881 0x12fc3394b2f897a) (w 0x7cc3134bd38cde 0xd243874bd58dca 0x2ede23c8bb697af 0x128a5ecca0d06fd))) (q (q (w 0x16243394bdb8166 0x2f7e38687e097bb 0x1b4a5a2cb4506f9 0x25bc35947058e0a) (w 0x11e4338496f86fe 0x2f725f1c25317c3 0x2c6a5eec25308f2 0x181c41c4b1b84a6)) (q (w 0x2f9e1ab86e697cb 0x23a423c607108d 0x108c3734be980aa 0x2fb623c853497d7) (w 0x9dc53c4bef8206 0x2fce24e84ee97e3 0x10fa5fac3b909dd 0x1b525fbc0790746)))) (q (q (q (w 0xbec5ab4bf996d6 0x2ff6506837a97f7 0x148c32e85e30da1 0x181456e4bff9436) (w 0x300625f86e495bb 0x1972601c0cf09b1 0x1e3c3f84c058cea 0x17ac3fd87ba8fe3)) (q (w 0xfac1cf858b09ae 0x29845a64c07890a 0x298633b858b12fa 0x264a604c0af0011) (w 0x1922605c6130c22 0x2f543704c0d8c0e 0x1b82607c69517ab 0x11e42744c118d2a))) (q (q (w 0x305619b8a0e9827 0x20d23c1c78306fd 0xa7c37348358172 0x28ce0818a32982f) (w 0x13ba60cc39509dd 0x279c2c24c1b8042 0x123e56b848e983b 0x2e9a60fc0110755)) (q (w 0x15841c94ba788aa 0x25a43d64c218abe 0x1c3c40147ad86f6 0x2c9e2618b269847) (w 0x62c3574c259582 0x1b42613c5c50c9e 0x11e42734c298c0e 0x139c05984a69857)))))))) (q (q (q (q (q (q (q (w 0x10343c74c2d89da 0x30c622a8a28985f 0x307e21e8c1f0875 0xe8426d800d0881) (w 0x203e40786b28743 0x30ce34884950cd9 0x13b2407c80f0d59 0x1a4c3374c3581ba)) (q (w 0x105c208843a986f 0x30ee31583ec9873 0x10ec024800d0e19 0x2842484c3d887e) (w 0x1ed261fc4d709b6 0x136c0508491187a 0x108c20447b589ae 0x1e243e585529883))) (q (q (w 0x1f2e22a89888aa7 0x197c32e80a70919 0x10ec02483f4891b 0x11542c24c43887e) (w 0x311e24d8008988b 0x1924327841d1359 0xe542764c498b76 0x107420885ea9897)) (q (w 0x313e38787f2989b 0x139a628c1190ad5 0x2db436a4c538762 0x31564f4858096db) (w 0x30a262bcb2f1771 0x101c29b4c598cee 0x2b40804c5b823e 0xcb41af81ce98bb)))) (q (q (q (w 0x31861ab832898bf 0xc9a3e9c7d30b01 0x15442c04c638236 0xee61dc84ec98cb) (w 0xca4633c29504fd 0x94c1554c69865a 0x1a4c139866e98d7 0x31be3bc837e98db)) (q (w 0x72c638c1170651 0x36c06b800898e7 0x14dc05b84a498eb 0x19c40818a0a98ef) (w 0xb743c94a0b8a6a 0xe7c26b4c798456 0x31f623c84d698f7 0x272a63fc6a90da9))) (q (q (w 0x71419449cb8172 0x18443244c8186a6 0x320e23c86608c23 0x187c5604c8584a6) (w 0x32262048536990f 0xfb42528007016e 0x323613b82ba9917 0xdea647c35f02b1)) (q (w 0x160a557c995155e 0x155c1c94c918aa2 0x1d0c0dd45578ab6 0x1e6438441bb8e5a) (w 0xbc41c14c939886 0x325e30f86e0992b 0x14dc23c83e51575 0xa4c1404abb8a6a))))) (q (q (q (q (w 0x1b0264cc2c30582 0xb141bf4c9b89e2 0x327e2e88392993b 0x328628685090725) (w 0x328e2a484f30af9 0x329628a85130725 0x2556261842712a9 0x329e1c785d11619)) (q (w 0x14ca654c69f0d81 0xc140ac4c7798ee 0x32b618186c49957 0x14d2657c33706f5) (w 0xcdc1be4cb1822a 0x65c15a817e9967 0x5fe27685b70046 0x1b9a15ac2c51519))) (q (q (w 0x1afa546c60506d6 0x1b1265ac69705d6 0x1b9a0bfc3b102fe 0x1b9265bc61d06be) (w 0x9fa65cc69706b6 0x32ee1928329016a 0x2c322cbc6330b2d 0x1b5a65ec38f07b6)) (q (w 0x1c343d04cbf8c8a 0x2114534865c9983 0xb0a662c58b1987 0x2c443244cc784ea) (w 0x286c3ea8a5f0da2 0xa7c34f4b118fa2 0x332e17a81589993 0x173c666c2f50d89)))) (q (q (q (w 0x334634b8158999f 0x334e2ee81550d3d 0x31ea66ac5b91619 0x21264248c7b890a) (w 0xc925d5cbab0cdd 0x19ca66bc277038a 0x284c5d44cd9893e 0x3376120865699b7)) (q (w 0x14ca66fc1f30dc9 0x2ea2670c42d0846 0x1e1c2c74ce38ab2 0x12646708ca08f0f) (w 0x339e213839299cb 0x3032674c277064d 0x31f43364c0d88aa 0x1a3c139867098fb))) (q (q (w 0x32846728ce299d7 0x33961a2837a99c7 0xe2423f8cc107e9 0x1ed426b8049001a) (w 0x28d43db8953087e 0x11542be8a190f9e 0x1b8c1b085648713 0x1b8a23fc68b1752)) (q (w 0x1f7433647b58c42 0x254e1a983828fbb 0x38a50cc2771721 0x6842ee4cc18006) (w 0x33be25d898499db 0x264a678c3f718ed 0x1a543894cf3830e 0x12fc1c94cf5871e)))))) (q (q (q (q (q (w 0x33e62278a2899ef 0x33ee04380830011 0x261267ec61d0dc5 0x300a4c2c4c9097e) (w 0x303c1c94c0389f2 0x284c6088392981f 0x33fe3eb864c9823 0x197a680c5570a6d)) (q (w 0xea2681c67f04ae 0xea626c84d7002a 0x1ba2677c4c319dd 0x110c2994d058eee) (w 0x20ae41585809a0f 0xda4684c36502b1 0x34361c785649a17 0x343e113822b0e1d))) (q (q (w 0x5862e181610b45 0x99a2e1c3570649 0x85c3254d11850a 0x344e35f83830b72) (w 0x12d43c788230d09 0x47c5ae4d158522 0x127406f84e89a2f 0x346e346866c9a33)) (q (w 0x34543684d1d892a 0x118c54b4d158dae 0xe341c8851688c7 0x2a5e13d832c8a2f) (w 0x198a585c4211615 0x1e3c4114d1f84a6 0x348627b85849047 0x17c2691c3cd0b41)))) (q (q (q (w 0x127c65841b7836e 0x349625d84a69963 0x1b12643c391190d 0x2622693c5cf060a) (w 0xb5c3874d29889e 0x34b61c886269a57 0x1614359864706fd 0x26044f3896d0ef2)) (q (w 0x193a697c97f108a 0x117c4dc8d318fae 0x34d624284d89a67 0xc9a69bc48509ad) (w 0x27e418b4d39938e 0x34ee06782ac93f3 0x1e4269ec2530575 0xa243acc2650eb2))) (q (q (w 0x350636c86bc9a7f 0x1afa6a1c6970d81 0x255435e4d45898a 0x1a4c3724d478dc2) (w 0x352e3108bfa9a93 0x1b126a6c0b90949 0x32b40a44d4f8602 0x35460f786e2995b)) (q (w 0x1a7a6a9c2170705 0x355e35f8d55898a 0x33fe22f8cff1371 0x17b25b6c55116d9) (w 0x1a046054d598352 0x2c4c3274d5b8d06 0x357e08585249abb 0x6f26b0c3b709d9))))) (q (q (q (q (w 0xca26b1c7070e82 0x2740614d65838e 0x77407784b7051a 0x4bc09685250316) (w 0x1cac3e1837b06fa 0xcd43ed87cf12d2 0x106c25b8736813b 0x4bc096818b03ba)) (q (w 0x3be4c089c48187 0x15a20eec335141d 0x26e2146c34b0aa2 0x237225bc9810f9e) (w 0x16c004473785be 0x35a6282879a9acf 0x27ae2a189eb1965 0x23726b5c3410dad))) (q (q (w 0x1dfc5754d6d8a0a 0x35c62828b409adf 0x3392133c0a304cd 0x8743834ce585ae) (w 0xb541bd4d738432 0x8740a84d758662 0xa541964d778432 0x46c1944d798652)) (q (w 0x131425d866c9af7 0x35fe11089ea9afb 0x2f6a6c0c4bb0945 0x1e9c63d4bdb8976) (w 0x9cc19247a7873e 0x361651b843c9b07 0xc9a407c823101d 0x16ec4b7482384f6)))) (q (q (q (w 0x1a3c337496f8446 0x2edc5a64d8784e6 0x36261a88158976f 0x362e19480b50649) (w 0x228a6c6c10b14c5 0x18bc45a4d8f8c7a 0x22e445d8a611b23 0x25b45538d909b27)) (q (w 0x309430285eb0ff2 0x13c432c858b1b26 0x2aa4459852f07ca 0x21bc65088b905a6) (w 0x26f44d283f712ea 0x32c5e84c258ece 0x245418b031062 0x19b412980b50cea))) (q (q (w 0x165461288b70ce6 0x14c42018aa90b36 0x21bc65088b905a6 0x26f44d283f712ea) (w 0x18e445848318ece 0x20c64d2883117a3 0x2292612c6391349 0x2a6418c8d93960e)) (q (w 0x22cc31e88a30366 0x10254cc9a50c6a 0x522020c0ff0346 0x229452888b90a22) (w 0x229c08d80410582 0xedc2768a6d1532 0x126431a8a55116e 0x22c43b389bd1606))))))) (q (q (q (q (q (q (w 0x40c224844f0c72 0x18f44518851044a 0x1c5c4d2862f116a 0xd5c1be88a88083) (w 0x1afc192869f065e 0x29440aa88b904fe 0x1bac45288410302 0x18f4451862f116a)) (q (w 0x18e4458863514aa 0x297c57540ff934a 0x198c373881b1176 0x6063758253063a) (w 0xdf40ac83531151 0xc9415e832f0536 0x229c07f81750302 0x2ec410181a90366))) (q (q (w 0x25a43a8804102b6 0x124c23c80050dd6 0x18d452a88b3116e 0x22c44de8b030932) (w 0x13b44aa844f0c72 0x21441128767076e 0x18bc45a863d1146 0x2aac45d4041934a)) (q (w 0x204c40f8aeb0cba 0x2144112804101ff 0x255423284290a6e 0xedc27686eb089e) (w 0x18bc45a88b708f2 0x2954459863d1146 0x26f458184990c6a 0x269431c88b10ece)))) (q (q (q (w 0x1bac07f4041871a 0x3fc38e809281ff 0x18e22f843100c6 0x81c33181651b25) (w 0x204c4038751102a 0x181450980628127 0x24c575864d1176 0x21c428845f044a)) (q (w 0x1042268af300ea 0x11e41db86eb071a 0x228c31788b5116e 0x18d452a88b30c7a) (w 0x1d9c4de8b030932 0x1064d286391162 0x214411280931549 0x11345798075010e))) (q (q (w 0x25d445c89730b76 0x228c52a80411942 0x18f431a88b51162 0xedc276862f0c72) (w 0x126445b849308f2 0x1d9c4de89a51606 0x1c5c19783168083 0x341a031c0ff0dce)) (q (w 0x111a07fc4ef15e2 0xe4c24985330986 0x6063b389a5137a 0x20c400480e11149) (w 0x139c4aa8535015e 0x3fc0c084030886 0x1d9c1c98493134a 0x26942328469137a))))) (q (q (q (q (w 0x262c2bc89d681ff 0x16ec375858b150a 0x20c60441819172 0x18d445941a38a76) (w 0x112629989bc888f 0x11322bcc3411631 0x206e1db8b03003a 0x229c3398a550af1)) (q (w 0x40c4de811d016a 0x2a74571481f8bc2 0x47c453834114c6 0x181c2ca881f0012) (w 0x22c44de86eb0bc2 0x14ec223881f8206 0x112429e85571112 0x2ad445d863d1146))) (q (q (w 0x206c45a8639137a 0x11263b389a501fe 0xeb427781a30899 0x26943b3881b0892) (w 0x30120d1c0ff137a 0xcbc3fc86e514d2 0x15e43b785ed1176 0x229c44486050366)) (q (w 0x14b408f81190862 0x2e4a224c4790206 0x17b458687f90b72 0x6a445d86070302) (w 0x1a4224806105fe 0xe4c45188b314aa 0xeb426f863d0c6a 0x22c4041844d072a)))) (q (q (q (w 0x22d407f89a50c72 0x68c24c88b70926 0x1132034c767137a 0x68a0c0c3b7010e) (w 0x26944de849b0c5e 0x18bc03441a38ece 0x1d9c0c081a30012 0x2692034c0ff134a)) (q (w 0x284c29a41a38c5e 0x1dbe0ad82068af3 0x2a9a420c673116d 0x22c44518165140a) (w 0xb4c4d286390c7a 0x32c27881a3116a 0x139c65088b909de 0x269403483f70ece))) (q (q (w 0x2ce43b34973937a 0x262c4b988a49317 0x139c277850f10de 0xeb44de80690806) (w 0x2aea4b9c767134a 0x22e2502c7f7102e 0x16e42dd83e31942 0x298e4c588a494a3)) (q (w 0x168c0ad816514da 0x295450287e514a2 0x18e431e88b11146 0x2445b8087005e) (w 0x126c29884990a56 0x3fc3b383ad12e6 0x26944de840307ee 0x22d40348aa91166)))))) (q (q (q (q (q (w 0x20c453147e58346 0x100c3b384e709de 0x2a9a4b9c9a5137a 0x16844ac8829133e) (w 0x16546198a550b76 0x124c27484f10b36 0x22c2531c9bd0ece 0x22e44528a63076a)) (q (w 0x2d427485091062 0xe541db8009015e 0x284c249853512e6 0x2aa43b387e50726) (w 0x26f4034840307ee 0x1f960d188b5134a 0x29b6034844b1349 0x2c445c8a611081))) (q (q (w 0x139c27784f11942 0x2cc45dc4a998936 0x141453088b70932 0x168a530c8bb1172) (w 0x2d340b287f90fce 0x29541c988a514a2 0x253c249898b0032 0x298465084e709da)) (q (w 0x26ec437863d1146 0x166c2ca8a990012 0xfdc1f280ff0ece 0x22cc4d289bd0806) (w 0x68c45a80691552 0x3fe53687e51176 0x22c407f853112e5 0x26f40348a6d184a)))) (q (q (q (w 0x364422f897080d3 0x26944c588a505a6 0x22cc45d806910a2 0x328445c84ef09e2) (w 0x1d9c273897510de 0x14ec2618c5081ff 0x269407f84030a66 0x3fe3b384e7137a)) (q (w 0x2554226881b17d1 0x139c31e85330a76 0x26943b380ff07ee 0x2b8a07fc069137a) (w 0x22223f2c45f13c6 0x228c29e8557103e 0x18f4299853b116a 0x22ec2cd89bd0c5e))) (q (q (w 0x3fc1d683b71166 0x3fc2258767134a 0x334c38940ff934a 0x29cc32447f9961a) (w 0x22e454285bb0cba 0x19d4361481b8dd6 0xe4c6508cbc903f 0xd042a887e492e3)) (q (w 0x47c08c88a71112 0x13c427080410012 0xfdc21385370ff2 0x26943758971071a) (w 0x126c45d806910a2 0x1d9c4de84990926 0x1d443b747e5916a 0x89457588130126))))) (q (q (q (q (w 0x1d43fc88a309c2 0xe341fb844d0c7a 0x11e42cd89a50dd6 0x26f43b384930932) (w 0x57c0d6870e8127 0xe9c3cb863d1146 0x17b432e80170cfe 0x25643fa88150b46)) (q (w 0x1bac4eb8649100e 0x117c4d284330ade 0x3354303806910a2 0x24c1c98ca10786) (w 0x206c249859b0fca 0x181c034885108be 0x68c45a88b31176 0x26f424c88b714aa))) (q (q (w 0x24e07f84790ece 0x24c1d684df0ff1 0x22d422f86071036 0x124c45b8a550346) (w 0x22cc07f84790932 0x21444de89a50ece 0x18d445d859b00d2 0x18d44d24093934a)) (q (w 0x1dbe14c827e81ff 0x182c14481930e41 0x2542c38aa50c12 0x201c2f6865d0cc6) (w 0x1fdc40b871b13ce 0x27043a4874f12ee 0x6cc112845f0dd6 0x98c0544721914e)))) (q (q (q (w 0x43c480bd020a 0x206440e83f30f3a 0x22e46a386750cba 0x2a9432685bb0c12) (w 0x6cc112845f0dd6 0x2f6396879c8153 0x182430583f30512 0x17c432e866302be)) (q (w 0x1fd440a82030bda 0xa2640988070ea2 0xf6c05480cb13a9 0x1d403b844d0512) (w 0x10cc45381b30e42 0x9fa03bc3c3044a 0x1b7434b83270566 0x328435e86c509da))) (q (q (w 0x2a62dc85bb1172 0x20540d482510cc5 0x2a455288070512 0x1932054c225116e) (w 0x6cc128c6050512 0x222405488a700ee 0x14b450985590aba 0x147421986eb0a7a)) (q (w 0x126445b849b08f2 0x193203bc22508be 0x94403140a98c0a 0x40c08f88a70366) (w 0x1bac02180770a6e 0x22dc23c851d0866 0x1de112845f0932 0xb1432e875d0559))))))))) (q (q (q (q (q (q (q (q (w 0x94635e86c50cea 0x16e455287e30b45 0x59438888b904a2 0x32c270886f114a) (w 0x2402080db01c2 0x18f445a88a300ee 0x1a442889a50c5e 0x22dc24d84791166)) (q (w 0x1d9c4de849914aa 0x18a020c09301fe 0x276421488b5044a 0x40c23c8449089e) (w 0x47c45381b3009e 0x22cc03488510a6e 0x3fc24c8a55116e 0x126c1db80090b36))) (q (q (w 0xeb41c980931426 0x1d9c24989a50082 0x1064d28d8f137a 0x229a031c63d1349) (w 0xdf40d988a906ae 0x1b9c33a832f1032 0x89432686050dc2 0x20246c886eb08be)) (q (w 0x18c4518a050ef6 0x1041f285310a56 0x11e424c88b714aa 0x1a442889a50ece) (w 0x24c07f88b3137a 0xedc60484e88083 0x14cc29a89731062 0x26f44d28767148a)))) (q (q (q (w 0x2d453188b880c7 0x262c0048c0f0726 0x22941ca83b7075a 0x14d403183f712e6) (w 0x26943b38a450a66 0x10404980ff137a 0x2b443ea4063916a 0x25541ef858714a2)) (q (w 0x15641d684e709e2 0x117c031853d1426 0x1d9c37581a3116a 0x1a442889bd134a) (w 0x26946c780410126 0x812020c9a517a2 0xa541b940638ea2 0x1de15b832c80d3))) (q (q (w 0x14ec29b84bd19cd 0x19b414c827c8127 0x183c36940ff8ce6 0xa261e983be8347) (w 0x19ca224c4ef09d2 0xa6433946eb8932 0x29f2388c4990cda 0x9f4339472183b2)) (q (w 0x31a23aec4990e22 0x35bc6594767838e 0x12ec2764797845a 0x9fa3cec3b71606) (w 0x1f8e194832d06a2 0xaf23f2c5dd0d7d 0x60c0aa81970502 0x57c53e48099932))))) (q (q (q (q (w 0x1f5c2c3481582ce 0x10b42b2458795d6 0x197240cc6e50dc6 0x89442b481b8b16) (w 0x19d4382864a903b 0x1c1636286c10b72 0x1982418c7410e0d 0x1d441014971902e)) (q (w 0x262e12f82a892e7 0x80a4d2c2231795 0x8fc4a947478e8e 0xf741ea84ec937b) (w 0x275e36e8cc893ab 0x27660f481f500c1 0x13bc27480210511 0x14dc21686028043))) (q (q (w 0x13c4625428987f6 0x17dc3bb86e293c7 0x1aba502c329064e 0x94c5474a518cee) (w 0x17664ea85d894c3 0x19b2531c51b09d1 0x317c1934a6d8d16 0x129425e853694e7)) (q (w 0x2b342f74a8f977a 0xc4c0ad8d3c9533 0x2a763a887170406 0x15e2552c4bd0949) (w 0x15e2553c393092e 0x2aa61c785551802 0x95612a833b0625 0x249a555c15b160d)))) (q (q (q (w 0xf541e04ad18b16 0x2c1e30386d295e3 0x24aa586c3d30781 0x2ec0964b198b16) (w 0x162c32f40bb820e 0x2cc63458810820f 0x108414a8ba30c05 0x2e4e30d86e10dc6)) (q (w 0x1b8c295831b0c05 0x1b7c55e4ba38dc2 0x1b9418e8536957b 0x2e8c2fa85f7157a) (w 0xf743ee86bf13b6 0x2e45c983931942 0x35f4345866f0cda 0x18741af86e2957b))) (q (q (w 0x2cd44ed829302b2 0x19b405c8abd0d82 0x214255ec68b0cde 0x2e8e4558b9380f6) (w 0x1f745e5c5110295 0x2cdc04c853700de 0x2fa603a8ba31afa 0x30062788b2d0f95)) (q (w 0x24544488b2d16dd 0x2422600c4f11802 0x22a2612c9150f36 0x1f6c3a882050446) (w 0x10c429e8b2d0b02 0x1042788c0100de 0x312e1cf843e80df 0x69c0d08be900dd)))))) (q (q (q (q (q (w 0x35f41ee83930bba 0x117c22a885a80df 0x193a628cb2d0c9e 0x201c6284c5f88b2) (w 0x1bc429820512ee 0x6844518be90b72 0xf741c985dd034e 0x1d34104406f9afa)) (q (w 0x251c0b286f50e9b 0x1bc46d88ff1266 0xe4c4518be90082 0x17740d081a71afa) (w 0x180431a85f707ba 0x724190831b0706 0x68435d8abd0352 0xf742ee815504fa))) (q (q (w 0x1be337866d0172 0x203637e84551019 0x2fa64a3879b1251 0x2842628cc25101a) (w 0x18146284a1182ca 0x11546c28584997b 0x30945f48cc98dfa 0xffc004802900ea)) (q (w 0x10465e860307ca 0xa243ee84e109be 0x2ec42dc84f1157a 0x19bc05c85dd034e) (w 0x35f41ee83930c6a 0xf9466442898cda 0x2fa462886050c06 0x1042788075184a)))) (q (q (q (w 0x24639814a97d3 0x138426f8be90052 0x35f455e87dd0a22 0x2e40aa827d063a) (w 0x22aa5f4c66f0cda 0x226a612c8bf101a 0x3094628c94716de 0x2692612c8bf165a)) (q (w 0x18146124cbd8dfe 0xfec24c811b0c06 0x9f42788abd17d2 0x19bc33680b902aa) (w 0x69c5d885b90c6a 0x9f4144831d0706 0x68433780b902aa 0xe4c03786bb0bba))) (q (q (w 0x1be3368d7d07ba 0x1d8a144c0fd0a31 0x1bc422a82a9183a 0x230c491891d02ca) (w 0x1c5460146bb91a6 0x235c43e8715819e 0x1c5443b48c39232 0x1c5646889070c6a)) (q (w 0x324a469cad31145 0x11541c48ca30a9a 0x234c46d88df0dfa 0x1edc3b287a90f9e) (w 0xe7c26b87bf0f76 0x230c38a86bb09e2 0xf0c28a86370c6a 0x178428e84990512))))) (q (q (q (q (w 0x11e41298abd0cb2 0x1041628d7d09e2 0x19bc336806f0d7e 0x1aee37e8c448713) (w 0x1aec4a386f31089 0x243c37e88448f77 0x1d8c4f889e70f76 0x2d5a3b1c4f111a6)) (q (w 0x233a3ddc2931902 0x149408187bb136a 0x1f6c3e789690f86 0x237c2a186fd0d76) (w 0x234446a88db117a 0x23ea45ec9db058a 0x149408187bb134a 0x1f6c3e789690f86))) (q (q (w 0x21f42a186fd0d76 0x249446389331272 0x18dc45e87631216 0xe243ee85110c6a) (w 0x1afc16289db0082 0x11e41298abd00de 0x13c4337866d0172 0xc8413e406f9afa)) (q (w 0x1774049860302aa 0x11c435f83fb0852 0x12641ec80b90512 0x18d46be866f0cda) (w 0x22c2144c63300de 0x94c16288bd0ec6 0x1d8a1c4c04109e2 0x24cc44088ff059a)))) (q (q (q (w 0x6841c18c0111b6 0x31c09f83890d7e 0xc6c19081c502b2 0x11e41298abd1b0e) (w 0x144431b866f0172 0x10ac21380410cda 0x11c4214841f0c06 0x18d46be82890fba)) (q (w 0xa26319806f07b2 0x9f44ed81550fc9 0x18cc03783d90512 0x18ac337866d0172) (w 0x22ac1cf87a280df 0xa2645688b51162 0x19221c4c6ff128d 0x1bc45be44718de2))) (q (q (w 0x10445a88a51176 0x2af412980cb058a 0x18ac319871313aa 0x1bc35e866f0d82) (w 0x180c29883288ec7 0x1e8e0e281f503e2 0x22ac45487ad1785 0x1eb645688b51162)) (q (w 0x1eb23f2c4550879 0x1eec194832f165a 0x71416283e50a62 0x2e44ed829302b2) (w 0x115411188f48f5b 0x22223ddc6490c96 0x25a445d88a91692 0x2cb445a87bb1026))))))) (q (q (q (q (q (q (w 0x22f637e8b588f77 0x28d421f839f1159 0x22d422a88bd100e 0x1eec18188c30e2a) (w 0x1c5645188bf058a 0x1c5403a80991745 0x7bc194811b1146 0x1eb4301860503e6)) (q (w 0xf6c3b187dd0f46 0x18cc389838f07c2 0x71431586370c6a 0x276c14985b902b2) (w 0x1bc3608b350d7a 0x2e423c8253157a 0x1bb2037c66f0cda 0x1d8e19b8715959e))) (q (q (w 0x6e43a2c70b0e89 0x181429e8be68f47 0x7460f281d08f5b 0x1eee29684bd094d) (w 0x22fe37184c90d39 0x6fc0ac48c38dce 0x5e406c82c2918f 0x19bc5e989cc934b)) (q (w 0x20ae41586b096af 0x2d6647d839f11ed 0x32da5e1c29b0649 0x22fe1af861d117e) (w 0x128a5f4c35f1975 0x2b5434e4c01897a 0x10b4318862695ab 0x277437286e3039e)))) (q (q (q (w 0x309666f86e0983b 0x2f0a622c7770a5a 0x65c10a4bc38526 0x2b5434d4ca3833a) (w 0x115c22f890e8d37 0x150c2a288a095ab 0x334e3f4866e9993 0x335644f850510d9)) (q (w 0x337e496850510f5 0x10f2673c45f12f1 0x1f842c74d07946a 0xfac21d4d3d8e1e) (w 0x361624e84489adf 0x102629d8afb0811 0x298a6c8c1790585 0x298e1c68391094e))) (q (q (w 0x332444a8551125d 0x364e56c89109993 0x19dc33d88271271 0x365e33b893c9b2b) (w 0x3666435867710cd 0x366e315862d0b29 0x235a6cec68b0dc5 0x10b43134d9f8b16)) (q (w 0x1b9437181c91b43 0x36961ad83249b47 0x22ca5f0c67517c1 0x36843724da78c0e) (w 0x2dfc0714da18dc6 0x2040044da989d2 0x21410a4dab810a 0x5ce11b81731b5b))))) (q (q (q (q (w 0x159211bc1e902b1 0x132461084271426 0x2ec61ee8bb09b5f 0x2eca6d8c6bf0d82) (w 0x36c434f84c5071e 0xa2c20b88049767 0x1b4432481db0316 0x2016378864b0da6)) (q (w 0x36ce20381190a6d 0x11ce239838d08e9 0x1de423ac0411301 0x36de2dd864a9b6b) (w 0xd846bd4db98446 0x36f61ab83829b77 0x2ac26dfc7350e0d 0x1b9a60bc619182e))) (q (q (w 0x22b26d7c6e31b5e 0x367427388b7090a 0x121c2918a4108f2 0x10f43d287a90f8a) (w 0x228c4598ba307d6 0xf6422786310c56 0x22ac020846f07a2 0x1884373853d08ce)) (q (w 0x290465688a88f4b 0x15740208a290e02 0x1b9c29e87a5115e 0xf6c1ec844f0c42) (w 0x6cc54547a588de 0x228c4598ba30442 0x22a4318862b0e02 0xcbc1af8369114e)))) (q (q (q (w 0x11bc42884670f4a 0x6cc31588b288cf 0x229c19787011516 0x21441108ba306be) (w 0x119c6d783691152 0x18c445147a58c42 0x2d023d2c7a51517 0x15140858583013a)) (q (w 0x1e9631787a4813b 0x48204ec7010139 0x12fc61d4cad80ba 0x27445785550dc2) (w 0x11ac23680410726 0x229c44488a90f4a 0x36bc1af836d06d2 0x276310844f08ce))) (q (q (w 0x119e32b862d0bbd 0x1e9634b835b0dc5 0x17ac0ed840f19e5 0xdfc1bd85830b46) (w 0x25a43e789970ff6 0x1bb44c084870a06 0x22a443787011682 0x295416282fb05fa)) (q (w 0x1041418d870d82 0x165435e85b91166 0x12ac2618ba51162 0x30ee29e851d0aca) (w 0x1afc5e1883314e9 0x30ec4574cf38c62 0x33cc2e88a131842 0x181465c842d0d2e)))))) (q (q (q (q (q (w 0x2d0261dc7a50c32 0x37060208cf38e02 0x22a432b870119f1 0x1b1436c8301033a) (w 0x10429e85d3166a 0x5943b28d3a99f3 0x228c45887db115a 0x18c431685811942)) (q (w 0x229432b87010c3e 0xbd40ce88a910de 0x174c1628301060a 0x255427880410a7a) (w 0x115c38089889a77 0x91445588511152 0x1b6432b862f048e 0x13c44aa8d3b0d7e))) (q (q (w 0x33e602085d319f2 0x2ff269dc3011b79 0x18bc1f64dc38e02 0x11e42a288af1b8b) (w 0x1edc4f38c030b02 0x1c041bd87790f02 0x21bc4528889115a 0xcbc1b08ca11152)) (q (w 0xb14180830505ea 0x2ac435f86e50c3e 0x10427885d30dc2 0x300e11088508f6f) (w 0xdf410b8d290cad 0x1c0402086e7065e 0x322c60388ae9a53 0x18b431788b11156)))) (q (q (q (w 0x22b445988b709e2 0x1864603c61f1942 0x34a2645ccf90c0a 0x1042788c8b1b6a) (w 0x1edc34586950e02 0x36f2645c5d319f2 0x322c4548d29848a 0x1ede67c87b70d72)) (q (w 0xe7c23c84e71159 0x5942d3865d072a 0x22c44cb881714aa 0x121c5b388a31156) (w 0x22dc318862f0c5a 0x22a445280410e02 0x19d4345830105ea 0x322e3158b350d8a))) (q (q (w 0x30ec0ac85d30f6e 0x30ee2e98c8a8f6f 0x123a645c6970d79 0x106c06083cb09f2) (w 0x4b42c1858104be 0xc546af80bb025e 0x1dac3e1872713ce 0xdec3bc877b0f02)) (q (w 0x22bc44483350216 0x1b9429e8a131842 0x21bc45280410e02 0xbec17e82eb1152) (w 0x174434b82c50536 0x30630c86e28177 0x1a5c64580bb0d81 0x1edc4538c3b02b2))))) (q (q (q (q (w 0xb6c1cd89928177 0x17b41bd85a1035e 0x105c3fb8779132e 0x2d9c4c084871682) (w 0x295445487011312 0x1b946be832f06ca 0xe4c456886f0956 0x181430f8ca1194a)) (q (w 0xa0c2dc84f10dc2 0x22cc2ca85d10082 0x172c45886b51562 0xd9467988a8825f) (w 0x130c1c9861f0dc6 0x564020812f0a7a 0x229c2e985d10d6a 0x4be05d84f10f6e))) (q (q (w 0x37021cdc29b0d7d 0x106e454853d09e2 0x1c9e34b86bf05f6 0x2ec3938cf902b1) (w 0x370c4544727825e 0x10435f82c50602 0x301a558c6e5065e 0x10431586570c0a)) (q (w 0x97c15d88a4980f 0x1d244fd831304a6 0x1b9c5d1832f040a 0x85c3298247032a) (w 0x18bc45181b3180e 0x229c31588b30c62 0x1a2c45b86b90d2a 0xfac3d347499562)))) (q (q (q (w 0x22dc4568c77115e 0x1c044f281488f4f 0x2e8c3d385111312 0x2ea44d1839308da) (w 0x22ac02088b31162 0x19446d78b271146 0x18c4317862b0c5a 0x5643a4844f07b2)) (q (w 0x2ec27887b70d8e 0x1b9205dc727025e 0x1c9c05d86970736 0xfac45740bb825e) (w 0xe6e52a88b0825f 0xe4a393c3eb0a4d 0x46c29a474988de 0x30b400283be8f4f))) (q (q (w 0x181c5c747b7894e 0x32846c049e58de2 0x2c9e0d985ec9563 0x81a5c7c4070011) (w 0x1b1445c49ef93de 0x30ee27884f7180f 0x2532645c2f112a5 0x177267cc6f30df2)) (q (w 0x2f626dac62f0c72 0x121a6e1c701059a 0x168a4ccc58b1332 0xbc43624dc782d6) (w 0x13dc27c88849b93 0x373628288789b97 0xa026e7c50510dd 0x374614c86690172)))))))) (q (q (q (q (q (q (q (w 0x374e1ed86310bb9 0x37366e58dcd1241 0x19226eac2990575 0x83c1c14dd7900e) (w 0x139c1ea8b829bb3 0x8c41b483829bb7 0xaec05882809bbb 0x83c15d4ddf8582)) (q (w 0x222422f8c909bc3 0x32460a3814310a2 0x5626f1c0dd1159 0x35fa1b1c36706c6) (w 0xf5436243678de6 0x9c41934d7f89ce 0x13c43628dcc9bcb 0xca40e38bc49bcf))) (q (q (w 0x2b343264bc5864e 0x26045d388070a7a 0x14c0394acd88aa 0x37ae12181589bd3) (w 0x13845ed4ded847a 0x275e26489d697b7 0x32ca3ddc0b70f75 0x1bc45754cb38dea)) (q (w 0x1dce377877295d7 0x34d2571c6f115c5 0x3846c84d358ae6 0x31ee2ba8c7a9b23) (w 0x2032672c6ef19c9 0x1bf45c3480d8ae2 0x22fe0ab88be970f 0xdea6dcc6f71b71)))) (q (q (q (w 0x14346bf4def8e02 0x303637e8c0c9aff 0x1e5a424c5751091 0x15b41b347978dfe) (w 0x267637b899c86cf 0x2e7a59fc6ef167d 0x15dc1d04b9f8de2 0x2e9e37e8ba68743)) (q (w 0x29ba613c6f7184d 0x15b44f54a6f8dea 0x33fe37e8cfe93d7 0x161a5b6c6f316d9) (w 0x19e46ca45878de2 0x324637e8c909b2b 0x2c423d9c6ef0f65 0x15c435d4b118de2))) (q (q (w 0x1c1637887048d77 0x3a2566c5711599 0x2d4a073c0e7000a 0x15cc69b40e98dfa) (w 0x1f962b887e496a7 0x31625c3c571170d 0x1c3b34c598dee 0x2e9e2b88ba68ecf)) (q (w 0x27aa3ecc5750fb1 0x1bd460a49eb8e02 0x1d8e37a8762982b 0x31224b7c6ff12dd) (w 0x1bf45664c498dee 0x34de0a380e6959b 0xe7c22b807b087d 0x29944a94df18ade))))) (q (q (q (q (w 0x174297840a9be7 0x2f4c350866e9beb 0x306e00e8c1a9bef 0x4826fcc1791931) (w 0x8526fdc003000a 0x14f429a41d183a2 0x37fe0f089929bfb 0xe0a700c58b0b45)) (q (w 0xd941c14e0394ca 0x115c4354e0585ce 0x115c4484e07922a 0xb9c1c14e09909e) (w 0x38361cf85a49c17 0x383e14080050305 0x384648a839f1271 0xb02709c3bf09d9))) (q (q (w 0x286c5714e15803a 0x5ec6d84e178fa2 0x16ec4a6417b8582 0x284c5a54e199272) (w 0x1cec0b54aa7954e 0x1cee03c809482d7 0x19ba2e3cc4f0b8d 0x22c0044b4b8b66)) (q (w 0x1afc45c408d811a 0x378270dc5b90b76 0x16ec4a44de184de 0x16ec49f4e1d926a) (w 0xdbc3724e1f9262 0x247c33b89229c43 0x38961f585f09c47 0xfa713c0af01c5)))) (q (q (q (w 0x4dc0a443e187c2 0x38ae08983269c53 0xc92716c0550651 0x5c415c42b18562) (w 0x38c611f8c8a9c5f 0x296c419c833064d 0xaf2719c35102ae 0x378c4374e3581ba)) (q (w 0x2d5e13b8b569c6f 0x222271cc6210dcd 0x15444288e3b828a 0x1a6c3da4e3d88ae) (w 0x654646469b8c42 0xac410a4e3f9432 0x390613581588563 0x1a7a721c23112a5))) (q (q (w 0x19dc4a14e45897e 0x82c1c14e47928e 0x1dd2105c35114b6 0x8d41c147758e5e) (w 0x1740914e498602 0x1fe2725cd8b0652 0x16ec3574e4d8992 0x394605b86729c9f)) (q (w 0x2dfa729c4990cd9 0x385c5c34e558932 0x396608d85369caf 0xca272dc4071779) (w 0x39761968e4106ba 0x39022cbc5970c05 0xc8a72fc23d0486 0xcb2191c3550226)))))) (q (q (q (q (q (w 0x13c46e44e61815e 0x323401182bc9cc7 0x390415e4e6584ee 0x2baa733c02302ea) (w 0x343c3c84e698fae 0x39b614e866e9cd7 0x39be3bb87bb0dc9 0x13a427783d315dd)) (q (w 0x7144d988be95df 0x14b425148bf86a6 0x230c696869c9ce3 0x39ce14e8d2d9b42) (w 0x1b0273ac52f1c95 0x197a73bc6950986 0x7c70a439b8736 0xf6c1ec86c49c2b))) (q (q (w 0x39ee1d7844c9cf3 0x39f613b826b0d3d 0x230a73fc0dd10dd 0x2142740cd2d03de) (w 0x1c7c0b54e83844a 0x3a161f2853a82d7 0x37f2743c0df0579 0x5dc7204dfd88f2)) (q (w 0xe0a744c2bd0582 0x2dac3b94e8b8636 0x2f8436a4b6b8dde 0x16ec2d14be18a4a) (w 0x355c6e44e8d94aa 0x22aa747c5d31aaf 0x13dc5a04e91873e 0x22e434181509d27)))) (q (q (q (w 0x19d425a8b350f1e 0x13c436b86d50c1e 0x2d0441b83cb08a2 0x22ac45989811452) (w 0x614197862f0c56 0x1041a9835102b2 0xd5c45d85510de6 0x111a74ac3551112)) (q (w 0x115441b88ab15c6 0xcbc3798a291302 0xd5c45d85510082 0x3a5445a83551112) (w 0x3a5e3798b409d2b 0x22ca74cc7cf1921 0x35543624e9b8c66 0xc042e78e9d8d7e))) (q (q (w 0x13ec06789609d3f 0x97c155496185a6 0x332e1758cca9d43 0x2042751c35b064d) (w 0x1eac2204ba19742 0x17c5744ea592fe 0x6fc6c54ea780b6 0x242c0b288d09d53)) (q (w 0x1b8c32a86be9d57 0x8fc5c08cd10706 0xda405d46558706 0x1a2c35f46558caa) (w 0x1fc63f885c89703 0x1952668c58b1249 0x2fec32a4d4b9a96 0x3abe1ab86e29d5b))))) (q (q (q (q (w 0x195a758c6b70f69 0xda437186b7013a 0x352c756823f0caa 0x3ab637c8a289a97) (w 0x10444186f91ae1 0x3ace37c89889ae3 0x1bb275ac10b1111 0x59449b497392e6)) (q (w 0x2bec5824eb791ba 0xf744a74b058932 0xf644a743d587aa 0x1bc424343d187a2) (w 0x80c02387209d73 0x19d458d4721840e 0x1f9c35789c90b46 0x25ba58dc96d13e2))) (q (q (w 0x88c1be496f85be 0x3af673382c09d77 0xaea75fc25d055d 0x173c6a74ec185e2) (w 0x326e33a8c9a9a9f 0x10f41cf83eb1261 0x214c47f4ec3887e 0x1bec4a2485395c2)) (q (w 0x181c5934ec58dfe 0x2f661678bd89d8f 0x3b261a981c31365 0x19c2655c2fd1955) (w 0x2c42744ecb84ee 0x1fa42ff81ce9d9b 0x2c260ab8b089d9f 0x3b463788459108d)))) (q (q (q (w 0x25ca4fcc9f90a4d 0x15243c74ed38446 0x3b5e16f8dee9dab 0x18425ebc34517ad) (w 0x343c412461188b6 0x3b6e2a688269db3 0x28a276ec0470379 0x15243c84cbf997e)) (q (w 0x3b643424edf8a9a 0x3b741034ee1851e 0x14045af4edd8406 0x3b562a68ed496bf) (w 0x377a771c0d90581 0x1a0c69e4ee58cb2 0x3c0b74d3d8cee 0x37920b7c203040a))) (q (q (w 0x11743c34de58226 0x4e009816c8f0f 0x220b6c17102b1 0x2942474ee78226) (w 0x1c1c39c816e891f 0xd7c1ad815882df 0x3bae16e8c0a9dd3 0x2e6e13c8b9b0ce5)) (q (w 0x160a776c7fb0bd9 0x31fc5a04eef8a86 0x1c3c76f8981106e 0x1f3c672837b16be) (w 0x31fe4c087791302 0x3ae2778c5cb0d7d 0x168a779c6071dda 0x20943424ef5904e))))))) (q (q (q (q (q (q (w 0x19cc5e984a29def 0x3bee22b8a289df3 0x179e36b85e70a4d 0x2f8650d87c517c1) (w 0x1b0277eced502a1 0x3bba77fc68f05f6 0x28a2777c6f108be 0x1bc4020845f0aa2)) (q (w 0x3c0e22d8e6a9e03 0x357a782c4fd0f21 0x12c43444f078a8a 0x1ce639c87069e13) (w 0x320a55cc2951571 0x1a2c3724c838cea 0x3c3612f876c9e17 0x393a19ec33d0e0d))) (q (q (w 0x117c5144f0f8dee 0x3c4e2a28a289e23 0x172278ac2231829 0x3c5e2d185a70792) (w 0x168a78cc6070c95 0x14042be4f1b8b22 0x1c560d987148afb 0x3c2632f8f090cc5)) (q (w 0x1c3c39988250b1a 0x164c55e4f1d8e0e 0x6ae0d582028b27 0x1b9278fc0b904f9) (w 0x16642db4f218d22 0x3b546bb4f238c66 0x1cc43e085069e4b 0x1d2623687488a0f)))) (q (q (q (w 0x34423e0c1b30625 0x28e18b83130146 0xfd41cc84530875 0x3bca1fac7a10f22) (w 0xa645d9443b8b16 0x162c3314d119b62 0x3ca606a80089e4f 0x1d5c5c083dd19d9)) (q (w 0x3c2c1ee8c2099db 0x1b02795c7571702 0x32d434b85dd07ba 0x1a5c14a8da0996b) (w 0x28344da4f2d82ae 0x3cbe1378c36941b 0x1abc35984b50d0d 0x1a1e6118616896b))) (q (q (w 0x283a611c4130c2d 0x20947844f318446 0x98e40a870f04c6 0x17c240ac6971b41) (w 0x3cce2c58b670fee 0x3cd638787f31e2d 0x2b3440384f11ab9 0xaea566c4551302)) (q (w 0x33626aec2950536 0xfac5624cd984f2 0x3cde0b88dde958b 0x31da79cc6971bbd) (w 0x228263bc6950bea 0x22ea450c89d0cee 0x24b279dc8af0a86 0x26aa79ec94d0a86))))) (q (q (q (q (w 0x1e6c45d49ab88ae 0x2a827a0c8af1e7f 0x71c6384aa18442 0x3d0e08b8e5c98e3) (w 0x244a7a2c671116d 0x16042c184f708ae 0xcb40f283729e8f 0x1c2c6bb4f49864e)) (q (w 0xb2c114837e9e97 0xd3e3ba834e8453 0x4023bac39f1535 0x114c5a74f4d806a) (w 0x21a21cbc39709ea 0x3d1e7a3858109ee 0x382644f8e091a41 0x15444a68e071a41))) (q (q (w 0x2192690cf471c12 0x2b5656a885b08aa 0x38264a981e31641 0x2512788cf111169) (w 0x160c2c0845f09ee 0x3d3e09b83269e8f 0x132473e4f51827a 0x26043bc8a669ea7)) (q (w 0x150c22b89089eab 0x14627abc5810b0a 0x1b0435f84c307ba 0x2fe62a18bf89eb3) (w 0x1cde549873710e1 0x2b965498ae510e9 0x1b027adc0cf10dd 0x1b9a7aec69705fa)))) (q (q (q (w 0x2d6c4444f5f96c6 0x175c1c94f61915e 0x1a2c59a81589ec7 0x3d9e22f883e9ecb) (w 0x30841c9861f0dcd 0x219430c88629ed3 0x2d6e27b8b5a8c33 0x3dae17982e902b1)) (q (w 0x28a2419c8330649 0xd7c71c4f6d95aa 0x21a416788549edf 0x3dc61be837b0442) (w 0x31027b9c2cf17f9 0x2e322fdc05f0bf6 0x36475e4b8d8446 0x3af606c80089883))) (q (q (w 0x2e1a7bac1cb0011 0x3223ebcb8d0fae 0x2e1a7bbc0ab099a 0x217a698c4551a62) (w 0x2b27bcc86b0a86 0xd2c4a34f7b899a 0x1540914f7d9136 0x2e1c4f489b49eff)) (q (w 0x153c2a5879093d3 0x3e061a1870e8a97 0x3dce4528f731171 0x312a7c1c68b116d) (w 0x38e24f7c16513de 0x42c4484e3986da 0x5dc6ef4f859212 0x3e261e28c3e9f0f)))))) (q (q (q (q (q (w 0x24327c5c1b316d1 0x3e3e4878f8d8c56 0x34ae2a58d2b06f5 0xdfc0ad82c50581) (w 0x2b1430c4f91840e 0x172c36246198c0a 0x1f1420785269f27 0x149e2a08b671452)) (q (w 0x2e427cace650011 0x140914f979c82 0x26d47be41238006 0x39047514f7d86f6) (w 0x4740044f9982b2 0x2f5c76f4f9b823e 0xc00281289f3b 0x3e8619781f69f3f))) (q (q (w 0x24fa7d1c19b1bbd 0xa1c4e448cb9196 0x9bc71a4fa5869e 0x88c5ec4fa785d2) (w 0x1bfc7984fa98df6 0x3eae73e86c09e63 0x29400087250221 0x2960b288b08003)) (q (w 0x1b02088c4530af9 0x38322bec2fd0d1e 0x9cc193472582ca 0x2434303890e9c1b) (w 0x234416789129f5b 0x3ec65c389449f5f 0x26227d9c55d0dcd 0x7727dac4f508a6)))) (q (q (q (w 0x150c49341dd8e02 0x2e44ed4fb79282 0x1c2a7dcc66d0cde 0x11327ddc10d021e) (w 0x1a3c35f4fbd80ea 0x14e623c85388d1f 0x1afa23ec47d0ec1 0x15144474fbf8cce)) (q (w 0x22ac62588b09f83 0x3f160b28e009f87 0x3f1e1ab8b751a59 0x22ea7e4c3690d35) (w 0x3bec42f4fcb8de6 0x3f3627b89949df7 0x3f3e4748df110ad 0x24c449d8e4f127d))) (q (q (w 0x3f4e1b28da09fa3 0x2efc5f34fd582ae 0x3a0e74188b49faf 0x19ba7ecc751040e) (w 0x1bcc4a34fdb853e 0x6cc49d4fdd8dfa 0x317471a4fdf91da 0x6cc5674c5d81ba)) (q (w 0x55c1264acf8fb6 0x20744764fe182aa 0x243c112885a903b 0x22bc2a288889fc7) (w 0x3a541c14fe59452 0x3fa62a88b869fcf 0x224c4918f0110b9 0x2b547f2485d923a))))) (q (q (q (q (w 0x13dc6994fe594b2 0x22d442888ad1172 0x3e41604feb9d06 0x3fbe11f83829fdb) (w 0x5227f8c4b710a1 0x24ca7f9c3830492 0x14144894ff5873e 0x11547594ff790ee)) (q (w 0x23c27fcc8ab116a 0x14144264ffb8a0a 0x160c7fb845710d2 0xbac6a14ffd8b02) (w 0x221c282894c9fff 0x400e6648b40a003 0x21a27fdcffb10e5 0x154444f5005828a))) (q (q (w 0x22442a88914a00f 0x16042a18e06a013 0x154444d4e078b0a 0x102c73d500b928e) (w 0x3ff42a19000a01b 0x221c27c8922a01f 0x401e803894ca023 0x22e2703d00f1c0d)) (q (w 0x3fa44404d699ad2 0x11544b14fe990da 0x403e2c085831fee 0x35746ef5013930e) (w 0x243c673890aa02b 0x405e43b891310b6 0x406648a8fad0dad 0x248c4908e230da9)))) (q (q (q (w 0x3c2c6128d08a037 0xf746da4d098d16 0x35f42eb8518a03b 0x2fc280fcb810eae) (w 0x2bc54b8b3d0bfe 0x2a5e0728007106a 0x2fc63458f591a11 0x105c4b684b9101d)) (q (w 0x21142dd899d08ba 0x3f22810ceb31682 0x366c5ab4fc982ae 0x335a50cc62d1432) (w 0x7458e502386a6 0x409e72f8b90a04b 0x38cc60b81371fe5 0x3904193815905ce))) (q (q (w 0x305e1ab8d4b1f92 0x19cc0ba849f01c9 0x3fce1768b99057a 0x1e9c1938aa91a99) (w 0x1122554c11b0aba 0x353616084ef004e 0x40a676085b30ce5 0x253a7dfc5a91f7d)) (q (w 0x16da2d6cdc90b5a 0x16b435a82b709c6 0x12648148fbf1ca6 0x3efe6be8bb88b5b) (w 0x27341c884c907d9 0x40ae4c289cca053 0x15401f823d0131 0x37ec0a48955009e)))))))))) (q (q (q (q (q (q (w 0x2ba429981370242 0x36d46e48afd0932 0x56413c8d7f1a3a 0x48638884990dd6) (w 0x2cbc4a7844b0a65 0x482225c4991afa 0x16542258bb905e2 0x522090c4990c72)) (q (w 0xdc41c1844b8486 0x1a8257ec15302aa 0x337c7ab4985930a 0x3ff47038f79125e) (w 0x16d62da84ee9a3b 0x146a57ec14515f9 0x11548054e078722 0x244422b88669eaf))) (q (q (w 0x40b631784489ffb 0x40be4a38b3f1285 0x16042c284552011 0x22842a88e18a063) (w 0x21144b689950d66 0x22844be8896a067 0x23cc0d989409143 0x401c819902ea06b)) (q (w 0x10ec4a250338b02 0x252449b893f1196 0x9c404443b929a 0x3e1a81bc8351932) (w 0x38c47cb4f8782aa 0x4014803503985e2 0x38ce1358e32a00b 0x2512312ca630c49)))) (q (q (q (w 0xf746544a63a05e 0x9ac6ab85dd071e 0x25f2654c2f11722 0x21a44c688651b32) (w 0xbb40aa8e8e90cb 0x261e4c390309b33 0x22742a88e170b01 0x341a70bc94b127a)) (q (w 0x13b2683c7cf08ae 0xda47f743b5876a 0x4dc29681229d1f 0x305c1768d289fdf) (w 0x19b42d68bda982f 0x16bc2d48bf10582 0x1a2c5c087570b9e 0x16c4619851a8b5b))) (q (q (w 0x2fc627484ef07a6 0x19b2694cd511b41 0x3546345875717b6 0x146a67ec36919f9) (w 0xf4e27484ef07a6 0x260a818c68b1b61 0x16bc79c503b8b76 0x16be2788dc90d82)) (q (w 0x60c5c880050501 0x1b0434b8ddf0336 0xbb47ca419b9b92 0x3cbc59e8159106a) (w 0x16c31f90230bfe 0xd5c4d98277064e 0x2f9c7f780089e73 0x3fbe12190269f2b))))) (q (q (q (q (w 0x52465b81371901 0x6845c88e5f1c82 0xd5c1788c951b92 0xb040ca8e409903) (w 0x2d02811cdbd057a 0x22ac45d89891c7a 0x26043648dd69c7b 0x11542dd899d174e)) (q (w 0x2e446e88b829baf 0x409e2e985d10b96 0x1b048138c311169 0x141445c82f11b92) (w 0x38f427884f9115a 0x20fa81ec8ab03f2 0x154444481451d06 0x11542dc88bb207a))) (q (q (w 0x37243609027116a 0x22b428288b905e2 0x7e471e84f109f2 0x38f6317883f9156) (w 0x2142813c639107d 0x40f645a8e8319fe 0x15441a08acf0b01 0x5145c8888904a6)) (q (w 0x7e4303903d15fa 0xbc445388bb01da 0x111c8138e3d116a 0x3d9c4284447907e) (w 0x22d46e485b91d06 0x20fc22384f10c5e 0x17746e88d7e959f 0x18e45678afd1722)))) (q (q (q (w 0x372436088ad0c5e 0xbc422384f109f2 0x111e41f80ed03f2 0x2b8c368833f1a79) (w 0x297c50d8ec713a2 0x1f3c3ea87d10fea 0x3bca41fc6070b02 0x15342a48eb30f0e)) (q (w 0x18cc45981b3107e 0x22d445c88bb0cb2 0xcfc0a847878b36 0x20dc76a8c0b0da6) (w 0xb8416c845d0a92 0x2cfc7598b411302 0x22e428288bb150a 0x3b5410d815085b3))) (q (q (w 0x117440382e11b6e 0x26044c186830d92 0x16ec4ce8eb31682 0xb6445b87871162) (w 0x22d445c85051176 0x2e44137815885b3 0x111c71e82d88d93 0xbc42d642d9914e)) (q (w 0x3a0c5d189c0888f 0x1f2c45545ad83f2 0x195441fc8b50f0f 0x16bc31c82d905e2) (w 0xbc416c80ed088e 0x16be75a8314888f 0x1f6c66d8717115e 0x115440685850c0a)))))) (w 0xacf914e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062420740409147867142),(9,10847144907794660253719),(16,8486470663288824971407),(28,954875282531164297),(32,95),(49,1950085030084952078),(52,9298023808193931870364),(55,9187577560622870315190),(59,6899906535768877908119),(70,113811198722191),(73,986403230916870298),(78,139104395862189),(81,6368958884011645846577117779017768),(82,126447528566823),(84,13577871061738244931632),(86,116560246309013),(93,139104932995244),(94,181972664418344),(96,1139544862318485692),(97,47189460052425859839010432891090083866),(115,117659959230615),(116,1657386792527913033),(119,38690090848692411610701872),(127,8966135548799832473746),(131,13651113095330943262770),(136,106390195037557475152355401),(144,343045005903304067969819558824569830965400),(145,119857237680263),(146,119859250954395),(147,105558351282222),(151,119853948723275),(168,222104838832168),(176,13208413748962376736809),(181,16322417233370934451429382),(182,824257699600760999),(183,6125540256393235927987932551790632),(185,788223404620783751),(189,75264635363083714307678358),(191,616564265785070719723181252782),(192,7933036814230610911367),(205,42041886285921773965133092213197562030),(209,114852675792886373519163437),(210,1049444828667314345),(213,11142099159290017587238),(219,13355924648406880313355),(221,32038452888361113923944458),(232,579413066993516285054074077322),(238,423374103060545565),(261,58337570707452373950128295),(276,11806492703664235683857),(283,130304208887976),(291,132503232192657),(293,7084382987553988771984),(295,1080969475564880016),(296,5050894460773731803735194545209366),(298,11585118260682304167978),(305,33798608172834084745915700856586253414964740284426),(307,34456378341592113233592347),(308,34456525915544702910005266),(310,828762948898046099),(324,72544035643035234079670346),(326,4612109405175234822173),(344,465521978879489530049099808910),(346,824250001340702771),(364,623980117333641088933652979737),(370,36269877760486248263516184),(380,106115288629401),(383,1139531116141191322),(387,7084382990303103352984),(401,7121285483450149871763),(414,14314948153214964662301),(423,37478951172067865624117276),(433,106115557032093),(435,37782289530702285125312529),(452,1135039056150757441),(453,220457719136328),(459,576508586361430038),(461,111834567592453638510764082),(464,103375480398456633684475911),(468,6937391252185562137352696987500616),(474,1040450275608486038),(476,1040450275608019079),(478,977398780709625990),(488,1094495120404390089),(489,9150553451042148909206),(490,1094502817254269129),(496,1049431082355728518),(499,27506161805062804009533446),(502,8634067138824709456076),(506,67797402372312750812764709444739760138),(516,8634062630277010899082),(525,14832836800),(541,41875712504042078808148148795432960094),(547,5050891977944949590680253459980313),(548,8486470663288824971398),(549,869292046204240024),(561,132505379938511),(563,74962293209714411527602344),(568,13577366650333306880080),(569,131955422773392),(570,3383424),(571,131955691233424),(573,27506272503542194532073478),(574,284752506234715910802440798214),(575,626472924476854018960980017339),(579,28455207006),(582,916177787583101432530488442964),(583,34457559077345613054541851),(602,7627107077052457967525339045756980),(603,576522881019346961),(643,36271058496239748084465688),(651,136354006221005),(659,576512435457466394),(668,990912328102002771),(677,224306613780509),(681,37480131907821365445066780),(683,121510733349021),(691,138553297944732),(692,3468402265405987979312),(700,1139531116342476954),(702,1121529912375025817),(707,37783101309053563637989424),(713,9335174031210683621558),(715,1090000867967975594),(726,91282754745903670759350319),(727,11585257889863274291250),(730,8523418197380820164758),(737,1139516821147631786),(739,36271648864101102147436584),(748,9150666052579047956630),(755,517286689427102108695301729244003095109658),(765,130305953980587),(776,13577380167729594302541),(780,60152698845724271204771448596434640912),(786,343045836833112710503191717733478578700434),(810,1139547611097211064),(835,37480832969660159670714408),(839,1121529913448792245),(845,76473708765689468830515373),(861,193521630511183),(868,73450729872625577185607848),(885,1094498968963571890),(886,28992077918),(897,213856219643910),(898,616559428347343398083389521968),(899,213308745809960),(900,213310893555784),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,1094498968963571893),(905,9187577558973267247304),(906,38689574254271261716135983),(907,3547451),(908,1914089222441615402),(909,3514641),(910,3547409),(911,216057524879400),(912,6125438744705404038538038238920710),(913,3547417),(914,108202698242195238399959087),(915,104576031423286146071388186),(916,3514653),(917,3547421),(918,218256548134952),(919,220455571390504),(920,216059672625224),(921,3187043),(922,3187015),(923,1116992773347090489),(924,162181455118376),(925,82209907568657337390530567),(927,3350823),(928,3186987),(930,164378196393990),(931,1445681871819456550),(932,132505379938449),(933,1914056233065988110),(934,4722789847075960176654),(936,3547439),(938,3186995),(939,1139547611231617208),(940,207996898847108949220239237138),(941,1035929630799093894),(942,73450582456316567458594962),(943,8486326530506415587462),(944,3099395317538511470598),(945,4612109392530448465962),(946,3547447),(947,8929066404873044705419),(949,3383611),(950,4722789854223926706202),(951,1103514961828012178),(953,14020088512500852293692),(954,108202661326189092844003375),(955,136355885244595),(959,3023169),(961,38689795660247138023440432),(962,3219787),(963,927811899566571608),(964,218258695880776),(965,3318091),(966,3318099),(967,222656742391880),(968,224306009833544),(969,11806479192865622130736),(971,37783101309046965024546833),(972,3187019),(973,8389353560),(974,968391031765778567),(975,837771247530205330),(977,17531121683048928624328710),(978,1139547610761617589),(979,990912328639144093),(980,3481935),(981,3514703),(982,1139516821147066461),(984,3187027),(985,309521584107542002496432750657),(986,1139544862318100653),(987,4908912642396202648349303235002568),(988,3449175),(989,133055739748507),(990,3514711),(992,11585037196439035723823),(993,3383643),(994,3416411),(995,3514715),(997,576522881019347023),(998,11806492703664504242205),(1001,38689094629933541055152150),(1003,38689795678268134542286895),(1004,4722848418613416312911),(1006,9003105606939157643476),(1009,73147133372170714242826386),(1010,1504264403250921486),(1011,3449191),(1012,1859759),(1016,36271907132035531643879464),(1018,3383659),(1019,3416427),(1020,623997044361407791259610415304),(1021,3481963),(1026,63145794036037720617211347521329856569),(1028,599232499111764944048062873734),(1030,508966138500808783),(1031,62476312257366017395436919340032163912),(1032,1099011914909311159),(1034,76473745650166568704188588),(1035,3416435),(1036,9335151499467107565724),(1037,13651113095330943262802),(1038,8855274904080005603375),(1039,1121523865061097589),(1041,1094478076094660755),(1043,36573880323514957748928556),(1045,38690090862203211298308152),(1046,69519986937908557633470598),(1048,164380478373928),(1049,8633923006042299809964),(1050,1035943925054292115),(1052,4722929492203003412540),(1053,981878737481195666),(1055,1080977168857284696),(1056,124258908258418),(1057,4722929496601989464156),(1058,28186771550),(1059,38690238422652149052342320),(1060,38689869442725882091987023),(1061,65893393987040003142942866),(1065,8855301942176215605295),(1070,9298239994718397268054),(1074,62478827583202574600534130421159043088),(1104,7626810005901326202649757012918300),(1118,1657386792527921231),(1119,76473708734137883092770989),(1121,9335169527061367193780),(1123,842272098110234792),(1125,9150639005139001606187),(1129,11437765008663691845682),(1191,1094495120471548102),(1192,1504246261309063238),(1193,869297544769175725),(1194,14832836817),(1195,1612398074985767010),(1196,3383655),(1197,2941249),(1198,1117019161626460249),(1199,8486186887577791701081),(1200,38690090808156164995727385),(1201,1117024659184681049),(1202,783720353071489158),(1203,846779546229465235),(1204,3547457),(1205,3793251341227086400811801053454418),(1206,3449209),(1207,36574175471422335386771481),(1208,1878064824006098994),(1209,4722789847626051567654),(1210,119311441690777),(1211,3383599),(1212,36574175471425634928361497),(1213,38690090862203211029807160),(1214,13872496542763753201752),(1215,28723642462),(1216,27717009502),(1217,4722911475605470642232),(1218,76171477324293313964662964),(1219,76169927396911924539801688),(1220,70375053131856),(1221,11437499272096421175334),(1222,1080990364070625361),(1223,16107307089),(1224,106114953126063),(1225,3099395317540793450536),(1226,4722911482202540408888),(1227,3481959),(1228,38689869460746878073749542),(1229,7084252354570109820987),(1230,4464634545523806421080),(1231,100617260548153),(1232,1094495670428688586),(1233,119311240405195),(1234,824256600088977543),(1235,38690090848697360352673840),(1236,116562259992721),(1237,15200693629171926687761),(1238,37480722275689318188646449),(1239,37480722275684918531293224),(1240,11142297321521979711530),(1241,1094478076094898346),(1242,11806492730053185962031),(1243,1080983767806247005),(1244,1585329197550338065),(1245,968386083359498375),(1246,1085473625619234989),(1247,11142315338119512449038),(1248,11142671185715952746510),(1249,911162559004888571988586995760),(1250,124523824041331083014840368),(1251,1094477525801844870),(1252,11437526296992653131814),(1253,1053958323832209555),(1254,1135043461982617785),(1255,14020088512500382261301),(1256,13577348635934796931113),(1257,109962371203209),(1258,128107534688406),(1259,134706416558269),(1260,8744666513181148037259),(1261,837771247731761298),(1262,139104596893867),(1263,1121523864993988761),(1264,1139547611231568050),(1265,118207567044679),(1266,4612194984016132948048),(1267,3514721),(1268,38689795606203392739180591),(1269,4612095889978306289712),(1270,1572993),(1271,2089320948200596116642836349575182),(1272,3449143),(1273,3121473),(1274,707150362641645626),(1275,2892123),(1276,232760536037143348928926007322),(1277,3416379),(1278,102814874558598),(1279,1094495120471548054),(1280,3481903),(1281,3383607),(1282,76473708734147778764562586),(1283,4464634531777360658488),(1284,1445686270402904086),(1285,777500098112323837167787278395),(1286,4722875441308947120175),(1287,576512433712496688),(1288,38689426680315922522431502),(1289,139103053766856),(1290,1117010367546597430),(1291,2892119),(1292,623996742166850855707648311464),(1293,3416445),(1294,1121530462063755417),(1295,9187573042176412975271),(1296,1121496924475826326),(1297,869297544769192109),(1298,1139516821147631770),(1299,103366643826827),(1300,70375053164624),(1301,842269349062525062),(1302,986407080079573139),(1303,1085473625686343855),(1304,1139547611231699122),(1305,103366642786331),(1306,3383631),(1307,2892111),(1308,136352327803005),(1309,16644571265),(1310,1139547611231748312),(1311,136352327802993),(1312,2031745),(1313,539802914745270831757384581259),(1314,990912328639307915),(1315,8929260079443331440723),(1316,1134992872366907451),(1317,563001634830286877),(1318,8486340029205837258813),(1319,13208413754460270542886),(1320,113643749973274493660758072),(1321,128650578813027),(1322,133056611278947),(1323,1080959577744744497),(1324,16644964481),(1325,869297544702107818),(1326,842274297670213779),(1327,3481969),(1328,13651396827605965365330),(1329,623996742129952822722942402616),(1330,1116994424628682904),(1331,11806492703664302841873),(1332,3449203),(1333,986391133134454928),(1334,1139547611231699154),(1335,4612208486566060326968),(1336,8486484158686758821927),(1337,76473192009122789901680778),(1338,102816753819802),(1339,98967926169768),(1340,8633918497494601515146),(1341,17833685210871661313736710),(1342,1918659564040838266886),(1343,32340684347767820887670790),(1344,113643749955256794804297784),(1345,1693419988129865753),(1346,138555109056627),(1347,11142315338119445266446),(1348,9150639008432972570679),(1349,1974318),(1350,1139531664957087853),(1351,599229175598864247485581377675),(1352,1135028616293875868),(1353,1116976274834137143),(1354,83571004350519),(1355,4929195050789858443866263400931462),(1356,109417121718520516639801386),(1357,13208332681418425950255),(1358,1072111691360620170398830813226),(1359,14020102025498824900637),(1360,96718788480624496352813073),(1361,13577380161131920089105),(1362,1089992620221554834),(1363,9335146996416430424203),(1364,76473487301162949479456925),(1365,100615380688935),(1366,139104597278781),(1367,6490997537324055928356931486883896),(1368,9187460452737296728210),(1369,105561236906039),(1370,1139531116342493384),(1371,1117027414004408500),(1372,139102986346675),(1373,7505387898412236316570225952514146),(1374,9335174031210683580598),(1375,139100838338653),(1376,9335169527061367455956),(1377,11585073225236054728730),(1378,109411771653779054783848495),(1379,139104597278829),(1380,1103514963975757970),(1381,13355960682153647882282),(1382,5132066180689739236865131684683824),(1383,189339823422339601011819800647575808608633262336081970),(1384,8634058074443668545626),(1385,11437445227251558137903),(1386,131955220938833),(1387,186372858675272),(1388,9298086821201158496334),(1389,1139544860908855483),(1390,13577871088677286715472),(1391,136355885326525),(1392,1080943079768596527),(1393,14020088508102268911676),(1394,1116998270905163831),(1395,972895730905194646),(1396,1094495120404332698),(1397,13577366650333239574576),(1398,118211594215559),(1399,995413729243398294),(1400,1049465171377447046),(1401,936862535503896711),(1402,972895728220422279),(1403,70125667395848190443806784),(1404,118211594494102),(1405,120410617782426),(1407,1135043461982617789),(1408,134704738697353),(1409,968389382498336903),(1410,1094495120403939478),(1411,114852675792886373922201660),(1412,1116998273120706712),(1413,121510196502728),(1414,1035947225669755014),(1415,8634112159971199967296),(1416,874060931337305936670510252112),(1417,136903694680169),(1418,136903694032953),(1419,783705505234690097),(1420,8929205975224974860378),(1421,69955552220664109067963232467118645286),(1422,1094477526070509718),(1423,1094477526070542490),(1424,869297544030929050),(1425,1085497268139327537),(1426,139104060407869),(1427,13355929156955920621615),(1428,100616656593031),(1429,1121530462131003561),(1430,16913006721),(1431,133605831188693),(1432,9335174031210079281335),(1433,1121530462063894697),(1434,136905573990569),(1435,8154384215269987958920),(1436,118209782145162),(1437,851278746333962378),(1438,1094498968359362743),(1439,4612231017210527285304),(1440,70375053164632),(1441,4722789871818260496410),(1442,38689795678261536532955184),(1443,68725584314442),(1444,1441220604597829661),(1445,1099011915244781735),(1446,13356005721448725102666),(1447,4722762847470978908182),(1448,134702725243050),(1449,12618090910408166268998),(1450,102815746965565),(1451,76171477315281164759933111),(1452,8486466149785069477952),(1453,4722911470107711168541),(1454,8966176068551893532811),(1455,12987084355170590122057),(1456,12987084355170590228505),(1457,121504625573976),(1458,1035925232752582790),(1459,27918336094),(1460,4722789854223926640666),(1461,4612231017210527318076),(1462,4612208487667115458589),(1463,576529478089113629),(1464,69519986937908556828139654),(1465,34156139369259239916372048),(1466,1085473625149415596),(1467,132504104632497),(1468,8966176068551625236614),(1469,4722789853673566847002),(1470,4722789852024635015190),(1471,118761685926023),(1472,1139547611231748280),(1473,8486475169637500305608),(1474,8486470663288825380953),(1475,193521630543951),(1476,109413756493959),(1477,1585386374436733020),(1478,111225898279994890541080623),(1479,1058466322579603590),(1480,8486331036855090659496),(1481,79170139185167),(1482,75264487744112722557165768),(1483,13208413754460270772294),(1484,869295345343209638),(1485,1094498966614499475),(1486,1121529913046130869),(1487,37783212016548400826384464),(1488,73450582312183786861117594),(1489,113259361722383),(1490,1121530463808970968),(1491,62128581705807),(1492,1139547611231781084),(1493,75264598406563314047271062),(1494,972895731106103367),(1495,119305602318428),(1496,1080992019110371495),(1497,623997044361407791257462669479),(1498,1058466873409683661),(1499,896342341883292443312474710090),(1500,9298276039463033012434),(1501,1121530461929537689),(1502,986403780672577675),(1503,121504625573968),(1504,869297544366366874),(1505,102816753819818),(1506,6936818041062713122950),(1507,1040450275608510671),(1508,1612380482799722594),(1509,1121515618656845980),(1510,101167352135815),(1511,1121530462130938039),(1512,1695846),(1513,133605831123122),(1514,9335151511563212128460),(1515,1842040971433844776),(1516,4722911470105966075952),(1517,119861331779735),(1518,133597307232307),(1519,195164521971718),(1520,69290938346567771454956415572857290778),(1521,134156726722611),(1522,38690238422652149052440636),(1523,1139540462862344379),(1524,76473487157030168680571050),(1525,1139531665762771132),(1526,120960977158227),(1527,120960976576539),(1528,626472622245376595656147402902),(1529,1094492920239800467),(1530,1040449725516660871),(1531,100949106390483070995275783),(1532,4722929496601049915452),(1533,136902151184556),(1534,576512433712496696),(1535,4650209049288385189583074884517069763633700946),(1536,995415378779332754),(1537,79169199677487),(1538,1666466560019808338),(1539,127557845844088),(1540,85222285721734),(1541,37783101318056363772248104),(1542,13577366650333239771215),(1543,76473745650166570851860680),(1544,9335174027361318961352),(1545,118761685434451),(1546,563001634830377008),(1547,626470808782689045236732510360),(1548,118211594076231),(1549,118211594018951),(1550,9335151508261589835914),(1551,6775131975356348764950071230414920),(1552,139103053611165),(1553,13429788193594314154028),(1554,139104597278893),(1555,113652604392412726822567977),(1556,114852675792886373922201692),(1557,118761685827667),(1558,8929206035155875692742),(1559,222664862629960),(1560,576522881019379791),(1561,1139544311555875029),(1562,972895730301067417),(1563,1139544311555596466),(1564,12322848430735546228806),(1565,127555697582167),(1566,1012735900909727103666564030482),(1567,6937420966373282454330931436748870),(1568,6899911046515666395271),(1569,6775141880085588885621298107613254),(1570,76473708662090184122540187),(1571,986406530055225478),(1572,61147003124512628533347499552801423432),(1573,100949106390486919353589774),(1574,1630361895557636173),(1575,198465338834984),(1576,76171181775508936722202712),(1577,1040450275608510665),(1578,1445725855439093848),(1579,9298276039463033086162),(1580,114852565094406983399596124),(1581,1058466873409495179),(1582,534855084556336815274632355976),(1583,111225898279992691517685777),(1584,1139516821147566234),(1585,986391685037965469),(1586,12987084357369613451293),(1587,1089975025887764626),(1588,8929066404872709161106),(1589,1396214294534086678),(1590,1139544311555645621),(1591,1855553419583356976),(1592,846779546028187787),(1593,1058449279075721355),(1594,118207768879242),(1595,5132066197919072479645585781776598),(1596,96718677800186443045756969),(1597,103367400792108542938767439),(1598,846824740312332085432238661702),(1599,2596457950850709546382471593295912),(1600,42041886268590613415137768914298454168),(1601,1666466566462398514),(1602,1666447872617250931),(1603,9335169527061703000269),(1604,70730278001249820706291850),(1605,9187347846252058771629),(1606,1094477526137757862),(1607,1139514622124392616),(1608,12987377106740635902046),(1609,55497418992198156086805039802011418694),(1610,1121502422705299632),(1611,1139544862318362829),(1612,8929061901822569136274),(1613,136901546647641),(1614,1441253594174595120),(1615,1121528814004502732),(1616,136903762043084),(1617,833262149740863630),(1618,136903761952921),(1619,9298280542513911234761),(1620,41875732786451682312077987517155360936),(1621,136901614207129),(1622,914332989407846546),(1623,11806492736650255753272),(1624,1094495670428213395),(1625,1441220604597854256),(1626,626472924366146514227314466984),(1627,1139539913106481325),(1628,1139547609687875765),(1629,8929070911221921120426),(1630,11806425149669825175577),(1631,940873120095311653925426790449),(1632,819738705199775883),(1633,4722888963654916227154),(1634,38689906390266022139248722),(1635,842273746773524627),(1636,138553096110173),(1637,136901614297260),(1638,1121523865061089449),(1639,1121523315305275561),(1640,8486484121854260568154),(1641,134156727500975),(1642,1116978479696125980),(1643,8966176069101918019757),(1644,1094498968963309715),(1645,9335174031210750632136),(1646,8892393620597372199057),(1647,1117012564556595289),(1648,130306826453197),(1649,9335174031209609765079),(1650,1441220608355999797),(1651,36574175471425633317494801),(1652,1094478076094898330),(1653,1121529911972421813),(1654,76473745663680668939780273),(1655,1058466323519676623),(1656,73148129640483477639520461),(1657,51683221241921),(1658,9335174029561080512725),(1659,134704336044232),(1660,16913465473),(1661,113809252556943),(1662,1139544861915488429),(1663,4169450601101067157521),(1664,986399382491603098),(1665,13651153627726985224245),(1666,76473708738656327737770163),(1667,13023824697839591759886),(1668,9335174031209676677288),(1669,139101174472872),(1670,995415378108162204),(1671,1842034374364004401),(1672,623997044361407791257462661287),(1673,7464543302034975121872213387386988),(1674,63140926257734053179022696360545189960),(1675,8966176086144348250251),(1676,1094493471136735379),(1677,1121529913046376658),(1678,7140032177226632345236223594332254),(1679,1666430276136091730),(1680,7140032177226189398194074076037207),(1681,13208332681419164295238),(1682,1089990971155439762),(1683,1121523315305160857),(1684,9335151511563211866289),(1685,53171716279435502018958527891534839837),(1686,626472622208523650349258932396),(1687,38690090848692412147572792),(1688,4722875446808317386800),(1689,38689795660254836148273169),(1690,12618090910408166268950),(1691,963876435344416913),(1692,8965964399367460831366),(1693,9335174003719671251113),(1695,289703359439220281805547921426),(1696,9335174027911947329752),(1697,1139547609419415733),(1698,1121523865128444088),(1699,9335174031760506552529),(1700,1139544311153000629),(1701,139104932995265),(1702,69521167673662056447795350),(1703,1121523315305357481),(1704,76473745663672971553079447),(1705,106115490054193),(1706,1135041812513890484),(1707,623997044361371742119478616244),(1708,1630397080600928354),(1709,37783396502006285545832488),(1710,103916131229862),(1711,104575551798932480008347677),(1712,972895730904776839),(1713,32038674276311596202786826),(1714,846779546028163211),(1715,94018647244934),(1716,136347831197721),(1717,114852675792881974466011165),(1718,1116992769119141913),(1719,100949253964441708053258310),(1720,1089954680828477532),(1721,1747432393037717551),(1722,11806492703664504217625),(1723,1819489987075645487),(1724,102816485294234),(1725,986391685037899933),(1726,133605831155925),(1727,1121514518809747640),(1728,981904030141407378),(1729,1094478076094881962),(1730,73450730012249808406995078),(1731,1121529913046163637),(1732,869298644482097320),(1733,103366643761299),(1734,94905289007702009469853725),(1735,1695790),(1736,968374537145409671),(1737,9298248997517256466510),(1738,623991297499098549949783703596),(1739,8929278042715825545322),(1740,76171514204273959291510953),(1741,1974499),(1742,1139547611231781052),(1743,8486321992267675230262),(1744,9335151511563211866284),(1745,626471413208682846405227020459),(1746,1139513522210095274),(1747,128651249983597),(1748,7969961829223346929810),(1749,96217066512527),(1750,6494042137350181625991),(1751,1139540462124204220),(1752,9187577558973266985127),(1753,1058466873409249419),(1754,128106997809320),(1755,111225898316026438285582384),(1756,111225640025577860217970735),(1757,1139531114798727325),(1758,1139516821147680944),(1759,179773641162792),(1760,6174736449),(1761,423374102792110105),(1762,8892384606801786192076),(1763,7261830578286269596016752739024902),(1764,1121523865061171383),(1765,136349643120727),(1766,136353804386393),(1767,10201538649),(1768,134704335896755),(1769,1049465171041706152),(1770,1103483076057931942),(1771,316950433453541336762647511119),(1772,869298094524981415),(1773,8597218685024632193230),(1774,1139516820946280621),(1775,8929061902373466046630),(1776,8965946382771740352687),(1777,100615582834774),(1778,846779546430840979),(1779,1044952773643403353),(1780,918845935957803149),(1781,869293696008683665),(1782,106114953126033),(1783,175926223011896),(1784,12322888959833657434129),(1785,74960522101592658407694488),(1786,1053963822531436699),(1787,9298276039463032750258),(1788,73146875099735434166681735),(1789,102265051635847),(1790,120406858768467),(1791,32946327979816186408239144),(1792,13208386729564038815782),(1793,74960522106096258035064984),(1794,1139516820879220912),(1795,1117012018358452376),(1796,869297544769151130),(1797,869298094457921712),(1798,1094478076094881946),(1799,599232499111751435999570624679),(1800,9298194954321929101383),(1801,69521204589668203077222534),(1802,101167351849095),(1803,41875590789752024916115412180127121468),(1804,9298276032309361516649),(1805,1098979471732318311),(1806,9150675058121249792105),(1807,9150639029324163661929),(1808,626471412470831097305934168220),(1809,9298249001915302977622),(1810,13355924648408021327914),(1811,819740354534367366),(1812,121506437988496),(1813,846779546229514387),(1814,846779545692528779),(1815,6789226075725204103318),(1816,9187564022332975931565),(1817,8633945524040772264110),(1818,968375087236792473),(1819,100615448084504),(1820,1139543211641249949),(1821,12953198620),(1823,73450729886136926427553966),(1824,842273747646120104),(1825,869297544769167533),(1826,1135041812513841332),(1827,9298249016208954138736),(1828,1121502422705234089),(1829,8043694750228364476572),(1830,5111783788315420822729688700616904),(1831,113643749955257346237980728),(1832,1094498966211616915),(1833,1099011914909573335),(1834,1094495120471548039),(1835,4612194984015327518780),(1836,990912328102273181),(1837,1058466323049701515),(1838,6899906535768945041562),(1839,7121285486199533084817),(1840,842270998262898835),(1841,1121523863517585497),(1842,1094477526137757831),(1843,6899911046515666509959),(1844,13023964328121953026096),(1845,34155253799430815851380785),(1846,1094498966681591986),(1847,76473708765672976156090523),(1848,8154424767462272884882),(1849,5132063722038993922395282962063532),(1850,66800641758581733673107611),(1851,1139547609755197624),(1852,136903225057464),(1853,7674777890850203615367),(1854,9298262511619103187123),(1855,118209782145048),(1856,626472622208523650349258932401),(1857,131951059410991),(1858,120410617364555),(1859,968375087236792467),(1860,8523238036351483216022),(1861,7121285486749288890539),(1862,108207790133549827401506854),(1863,1139543209829400749),(1864,113256610586695),(1865,576527279065890903),(1866,12953559227),(1867,68725785722968),(1868,15200986395585782095966),(1869,1892458),(1870,9298280542513306992820),(1871,76171514204268461733347497),(1872,11437499272096421175318),(1873,1139513522210095258),(1874,4722789864670293966862),(1875,1094495120404078731),(1876,846779546028318867),(1877,8486430115490425069607),(1878,66526762467408),(1879,1139544861982597307),(1880,76473745654669618575777965),(1881,66526762434640),(1882,85768014356507),(1883,9150620988537844391975),(1884,233104854622302),(1885,11806492730053185994799),(1886,824242854582960266),(1887,11437247068317056942099),(1888,1121502422369714342),(1889,6774904233074746505169469876854798),(1890,136355549028417),(1891,109412398870107956040917039),(1892,8965986917367544127627),(1893,1099011913835569335),(1894,972895731106341011),(1895,124806113878154),(1896,37783101309054662545375249),(1897,38689795615202894204452902),(1898,222659493994568),(1899,1441218405574606873),(1900,1679904787778666545),(1901,309521583701668588630869180460),(1902,747805852612901954708832616486),(1903,224308761436232),(1904,297140974715081595626671513649),(1905,828762947891437703),(1906,6863017558368784269427),(1907,842259452384067718),(1908,139100906021032),(1909,2535600816102142037683230346780724),(1910,1914089222441812010),(1911,12987070839973661597713),(1912,1121530463808970936),(1914,7261402250730260869058943500255270),(1915,15053083660431359901748),(1916,8966135553199758000274),(1917,65891770407802953897033807),(1918,4612104892778641981480),(1919,1121529912375124149),(1920,68727060275217),(1921,34155253821948813988233265),(1922,1837535174393954376),(1923,12765570287405265018909),(1924,921139219441970303187357696050),(1925,1139547611231649980),(1926,38689869402176441069002778),(1927,13872496542763753201720),(1928,1080934285622083601),(1929,576512435457490973),(1930,4612194976866689835055),(1931,891425031574052344718489354278),(1932,111225898334040836727963696),(1933,108211921663782136115421222),(1934,61479310120983581885907971940762877992),(1935,950361788171845811),(1936,1139544311153205436),(1937,1089998668676251814),(1938,37782363281649782474809391),(1939,13651108587333000773682),(1940,824242854582894726),(1941,9335174031207529119901),(1942,9335174029561348661427),(1943,1139544311555612853),(1944,508958439301939247),(1945,38689869460746878073782314),(1946,7261399777570449922909246547361830),(1947,73146875104243433854066857),(1948,5132051341127000919071551087108270),(1949,16913219677),(1950,1135043460169924701),(1951,16912179288),(1952,16913219672),(1953,6899906535768945041547),(1954,134154512908402),(1955,871584749912737488353924669457),(1956,76169411027718040785748122),(1957,19646963250823611354791942),(1958,65288783422201560281809041),(1959,995398884292706461),(1960,121508585685149),(1961,9298262516566905512115),(1962,4722789856972504424465),(1963,9298239962828331688015),(1964,9187577548526832779416),(1965,83568722632727),(1966,1139547609419391129),(1967,9335115454171776270424),(1968,981870489264439384),(1969,1121524414548639913),(1970,9335174031209408135340),(1972,9335137985368885264541),(1973,101717107900569),(1974,8855364976077251002460),(1975,1139543211641364653),(1976,792356585258722914493996171311),(1977,9150404786067171975228),(1978,1058448728246075526),(1979,1103480875222524053),(1980,1135026962529230864),(1981,134702188167317),(1982,792357796324418884869007278127),(1983,981870491076804751),(1984,15089729419808250069021),(1985,139104933027954),(1986,8043708243427744768027),(1987,8929264565456276480169),(1988,56831352556529929865878990329846833225),(1989,38689574254271261716111386),(1990,132504976441422),(1991,113257214722126),(1992,6491118844266153752437046743785486),(1993,1121528813870317752),(1994,626468994287154978868518076554),(1995,69520134538887693346373800),(1996,9334894775044209442970),(1997,120409073868934),(1998,4612104892779514535976),(1999,119859250946183),(2000,8707655931444491026493),(2001,73148609107194111763841193),(2002,421970740470230873575832562115997887414300),(2003,1094492919233421465),(2004,4464621024277013389359),(2005,623997043402050974995499638963),(2006,8855491110951476633678),(2007,9150512902143969075257),(2008,12987624852548561371215),(2009,1139540462795194525),(2010,576512435189047369),(2011,1135035763588415581),(2012,9003105606937009922230),(2013,1824007880823758854),(2014,936862535504150543),(2015,9298276039463033053394),(2016,864776896603971648),(2017,100953792367888648605663246),(2018,108203104088588605979025455),(2019,5132063721132004198084110181605548),(2020,9335169527061702779053),(2021,2064513),(2022,4722911482202540400696),(2023,827013466340099226410513023023),(2024,7626800101776696917023053826572344),(2025,76473561182725831944216748),(2026,9335151511563211907253),(2027,76473265823125627218935888),(2028,15975961310911032246286),(2029,1094498966950027442),(2030,16913399937),(2031,8855491099955487432747),(2032,1080963428250927248),(2033,8855364976073895190575),(2034,74962256235160368351150174),(2035,106115422945456),(2036,106394327265887861101682712),(2037,614090802930580546370201698351),(2038,977382286491435161),(2039,569510755641982378827278827665),(2040,648588722669600856),(2041,4929185148781697604563276813115544),(2042,8855473044873370263623),(2043,1117005967486820430),(2044,1080977168387522648),(2045,1116994972370542650),(2046,1089984369185931345),(2047,1139547609419407541),(2048,1135043455740772441),(2049,9298140883638878453848),(2050,9298276011968127803408),(2051,1135043456009175133),(2052,1135020366264770638),(2053,1135039057962598493),(2054,4746623651983399795855580090941575),(2055,871584749913088801013112750172),(2056,1135024764043100249),(2057,74962256181087484129296476),(2058,8929075414271926919334),(2059,5030631862445306618696730285817912),(2060,7707939643711617773674649356976188),(2061,7707939646129764596837884078243900),(2062,128107668955304),(2063,626472924476808980763803721880),(2064,316950131222090942203143372888),(2065,76471679376112044857458838),(2066,8965959893569615552647),(2068,623996742240606324399093170361),(2069,76171477324293313964662969),(2070,8892366589653893169286),(2071,623994928666900496128685047864),(2072,76473745663680668939780263),(2073,479159448337185398635091688161871766683704),(2074,9298212957725321977899),(2075,599232500034174211926862971030),(2076,616566985831122729758635704488),(2077,38690090848697360352739384),(2078,8855085733106862981167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573160,get4 s2573160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16546a88ce3203d 0x94c56788ab0c6a 0x3b042ee832f06d6 0x13c41ee8c950582) (w 0x1d5c67690311c36 0x195445a868b1702 0x2a72567c8b105e2 0x2c9c3028645164a)) (q (w 0x18d44598a550366 0x115429e87f71156 0x26245a086ed16ce 0x22c4567819b09e2) (w 0xbc432a88b5088e 0xb6445380ed03f2 0x2a7631c88aa888f 0x18b445a8acf88aa))) (q (q (w 0x25fc4f385050b0a 0x3fca57ec4471172 0x3ad412988af0dd6 0xcbc1b58b690e2a) (w 0x22cc12281b30706 0x3a3c3158d9b0d92 0x4082592c8a703f2 0x22d432c85050d8e)) (q (w 0x22c407682d9164a 0x2c9622388b915fa 0x34f61b486211ebd 0x1b1c69e90211169) (w 0xbb40ac86590a0a 0x22e416c8b2505ce 0x2c9657e88b1088e 0x3a3c0ac83650dcd)))) (q (q (q (w 0x9147d186569a7b 0x2c9c3028d3d02aa 0x229c31588b314aa 0x2b1c6db4d3d9162) (w 0xb843c781510436 0x260c33a86790cf6 0x22d42dd899d08ba 0x113c29e84171a7a)) (q (w 0x141416c8eb31682 0x2d9c3fb8981100e 0x2bf44588b25116e 0x22d2170c4471172) (w 0x16ec33a83690f6a 0xbb44c1899502b2 0x22c417082c505ce 0x111c45c850515fa))) (q (q (w 0x2bc6b342d985b2 0x3a541938325057a 0x344a170c2771cca 0x1b445718675065e) (w 0x1f543e88a5f1436 0x51444485510b02 0x2b3c75944478c0e 0x181c81e84471172)) (q (w 0x22cc45d862d116a 0x124c34f44478c66 0x3cec44487a71c66 0x22ec3688a9f0a7a) (w 0x303454e469f8cea 0x181c34f883d14be 0x1b042dc85cb116a 0x141445688b91b92))))) (q (q (q (q (w 0x22cc22384f109f2 0xb8445d81f90c66 0x117c45a444785b2 0x514135885116ee) (w 0x3a5408d8383064e 0x161445785511112 0x25fc4f3879b1682 0x1a7e6cc90388b97)) (q (w 0x32a40d08e951929 0x141445c8dc90d3e 0xb8422385cb09e2 0x111e45d82d903f2) (w 0x22dc50c86391ff1 0xbb416281f9167e 0xb6445d82f11172 0x111c17888b90a0a))) (q (q (w 0x335c2ca8b568b97 0x14142e58b3f116e 0xbb40ac88b906a6 0x111c16282e705e2) (w 0x3a02223c2d91176 0x38cc2e5c8ab159a 0x36f410b86330c72 0xb8460b88b506ae)) (q (w 0x7e407682d9088e 0x21440f78dea8d3f 0x14f422f8be71972 0x22d46de8b411312) (w 0x2142368c2e1182e 0x22e42dd8d331fde 0x22d46de82170da2 0xb6422382e1182e)))) (q (q (q (w 0x1a7c45881f901da 0x36d423c8d7e8da3 0x18fc0d086751986 0x32046e486c114aa) (w 0x13e428288ad1172 0x1a7c45886d109e2 0x36f417088b7182e 0x111c16c80ed03f2)) (q (w 0x18e4316883e8d3f 0x7a405b8f948da3 0x3b244d98b3d064e 0x22d241ec35704ee) (w 0x165441e8c172076 0x141445f86d11162 0xbc417688b902b2 0x111c34f82c505ce))) (q (q (w 0xb660fc80ed05b2 0xef601284e30779 0x9b2223c1ef0499 0x2ecc6ef426d81aa) (w 0x1b462dd8aa28d3f 0xb0401380b91011 0x37471a84ed09d2 0x20fe1db8182907b)) (q (w 0x3746a684ef0582 0x28660138182917f 0xb0424a819918b9 0x3a2551c0dd09d2) (w 0x1da4397838b0c26 0x260c340868305c6 0x16ec308882912fa 0x377a171c981100e)))))) (q (q (q (q (q (w 0x218a309cb911c1e 0x1b023b4c8570e2a 0x2e4428888bf1ba2 0x24ec7238106917f) (w 0x181c6cb4ac79286 0x24c433b8b06959b 0x2b3e4998939126a 0x2bf616c814310dd)) (q (w 0xd043168be51169 0x22cc57e88890aa2 0x2c1e45388bb0c66 0x22fe2888aa3117d) (w 0x30ec12985d31721 0x22fc4568b410e2a 0x18ac45988a703f2 0x22b245fc2d910de))) (q (q (w 0x1c5427b82531c6a 0x22cc45f88b91682 0x229c16c886f0c56 0x2c964c08e98917f) (w 0x15441a088bf116a 0xb644378afd1112 0x22fe58388a71176 0x22e433a8b8b179d)) (q (w 0x15441a08b6b0daa 0x1f3c41b8afd1112 0x22ec45f88b71302 0xd047c548bf914e) (w 0x22fc177886e960f 0xb6443748bf85b2 0x1d5c8188fec9717 0x284c6844be585de)))) (q (q (q (w 0x16a428985110fba 0x1a2c5f285cf0b9a 0x1f761778b810eae 0x353424c81471fc9) (w 0x13b25f2c2ef01ba 0x3741608aa3107e 0x2aee2c58aba907f 0x1f7617786550fb9)) (q (w 0x18b431c81470b59 0x18cc45986ed0ea2 0x2a8c45645ad9716 0x115c75984f109ee) (w 0x18bc42886c91156 0x22e417781471d1e 0x20fc5f246c98fba 0x7e427884f7115a))) (q (q (w 0x22d481088b905de 0x19643ee88b90d92 0x2bf445f86c703f2 0x1b262d688b11716) (w 0x11544578cf11155 0x2d044c4853d0a8a 0x13c42898511194a 0xbbc32a819b116a)) (q (w 0x22b4278883c8337 0x7e422b8df11d66 0x18bc45545139162 0x51c42885130cab) (w 0x22e44bf87ab05de 0x22242d686c90336 0x7e445f8b8b15fa 0x201c36888b88a27))))) (q (q (q (q (w 0x22c445a89810336 0x21442d686c90a26 0x2bf45c58889028e 0x210a0cdc1f9117e) (w 0x154462c45138c0e 0x219422f900a8b5b 0x26044148b411312 0x1b2427b885c8d93)) (q (w 0x13dc5b646c98d46 0x24d444b89190cee 0x4dc63047dd9272 0x20fe4de8f96907b) (w 0x18b41c182451f2d 0xbbc4de81f91d2a 0x3c440cd82d910de 0x22ec0a188890aa2))) (q (q (w 0x217642882d910de 0x36f43168245107d 0x18cc31c85ca907f 0x36f47f0821706ae) (w 0x51c42e883f116a 0xb6443782ef05c2 0x3f5a170c1f90336 0x214445a845f088e)) (q (w 0x372407c90228b97 0x37481148bf85de 0x22fc45c85bb1fd6 0x22c42e581530342) (w 0x36f441f88b505c2 0x21bc177814710ba 0x66e0fc82d90336 0x247216cc4030011)))) (q (q (q (w 0x226a170c88109f2 0x24a22e5c84f08be 0x3f3c471483f95c6 0x13e4472485d91ca) (w 0x2dbc2e54afd90e6 0x12dc4a345cb9312 0x224a25bc5cb10d6 0x26722e5c86d09f2)) (q (w 0x10846fa486b8cee 0xf860d383e090db 0x214a150c2a11eed 0xd646f2485383f2) (w 0x15de2bb8c4a96db 0x3c1a5c5c5751add 0x352c7e44be58ada 0x259e0588966982f))) (q (q (w 0x2e82625c1551d3d 0x1bfc4da4ba184d6 0x18463788610936b 0x2a7a5afc57116bd) (w 0x1bdc6db4a9f8de6 0x32a62b68eee9903 0x3662088c6f90221 0x1bdc3684cf19a96)) (q (w 0x1a6e0ab869a8da3 0x34ca4bdc6f912f5 0x15cc7614d098dfa 0x2fe63798bf88ae7) (w 0x3d1a4f4c70113d1 0xbc46ab4d138ade 0x2aa61b08aa89a67 0x3a9269ece750651))))))) (q (q (q (q (q (q (w 0x15bc6904d4d8aea 0x2d7e37c8b5e8adf 0x1c9a088c5710221 0x1bf469845758aea) (w 0x2e3637f8b8c8e4f 0x82a550c6fb1541 0x1bec5ec420b85ce 0x211e378884697b3)) (q (w 0x1f5a2b6c56d17f1 0x15c41fa47d78dfe 0x15c622b843c87eb 0x195a5fcc059151d) (w 0x25f2690c42d084e 0x34c6487890b1b26 0x2b1e4a28ac71265 0x3222432c45f10c9))) (q (q (w 0x102425284bd0722 0x117c30388629913 0x213a6abc64f0c96 0x3422427c85f0a8a) (w 0x19e44c9485f8b76 0x238c51a89aa9a13 0x73a42ec85710ba 0x205c5ff49ab83c6)) (q (w 0xbb46de4bff8f8a 0x35be2dc86569acf 0x21ba6bfc6331161 0x22c26cbc8ad09f6) (w 0x18d44554d999d22 0x7a47e38d669b6f 0xd5c4618c61046e 0x14cc13c8cac9acf)))) (q (q (q (w 0x218a6f2c6730a6a 0x37ae0d98fdf044a 0xc8a6faca5f1901 0x2cfc70c432384ea) (w 0x11e43d34e0f9306 0x35ee1aa8d7a9c37 0x34ce0aa81a11a65 0x38ce44b810b1249)) (q (w 0x24da71ec2351145 0x406480d85770fba 0x1f3c3e88a351436 0x2fe46648ad50b06) (w 0x385407281470122 0xc7431e821500ea 0xb0413a83550636 0x228c0b88ddf0576))) (q (q (w 0x38f41c1832f02aa 0x228a048c2ed0336 0x66c04887dd8c76 0x2fe631b88a28123) (w 0x2460488e3d8336 0x39a273ac2750011 0x24fc4348d1308be 0x344e490894d128a)) (q (w 0x262441488651169 0x39a611c8dcd1302 0x8e473481430d91 0x39a60cd88a30706) (w 0x401c67f81431b95 0x24fc4348d130c0e 0x39a4490894d128a 0x228c1c182170472))))) (q (q (q (q (w 0x20a44324d138336 0xb144c08989205e 0x1f3c8194e699b9a 0xb1473481451302) (w 0x522734c2ef1b9a 0x47c08d8009010a 0x6fc75482b10652 0x401c0a288649d23)) (q (w 0x26045a089891052 0xbbc6e68e69128a 0x66c451863b1a26 0x239627b88e49a27) (w 0x66c45186371a25 0x260c7078e1c9a27 0x26745428e169c1f 0x20dc5678dcd18a2))) (q (q (w 0x20143574c519302 0x31440a386c89c2f 0x20e2364c32f06c6 0x181c1b1894d200e) (w 0x1b244a68945127e 0x228c31d8637065e 0x24668980910336 0x2441b1c19b1515)) (q (w 0x1b267078a628123 0x20e66fb820b1919 0x2642628c9911145 0x24445183811bc2) (w 0x51444b4d138336 0x37864c48b6f131a 0x37344c185bb1c32 0x75476d8b409c1f)))) (q (q (q (w 0x24cc0ac86830d02 0x260c4ca8e0f128e 0x26e480246819b9a 0x1a044a28e0f9682) (w 0xbb46e689810f9e 0xe0c70582c505de 0x18f447146819a26 0x23cc5b7888c9a27)) (q (w 0x3a665b788889cd3 0x408474c81451fe1 0x378449c4e999b9a 0x378474c8e0e9bc3) (w 0x1f3c32c8dcd116a 0x248a048c0911302 0x12dc5928e0f89ee 0x12da592c143028e))) (q (q (w 0x51c592891d09ee 0x401c57144b78286 0x12dc4a68945127e 0x2440a18981106e) (w 0x228c31b8681065e 0x66c451863b0336 0x12de81089388123 0xaea048c3630121)) (q (w 0x3c435646819792 0x1c744b680950d5e 0x116462f88131016 0x3c60cd88a2812b) (w 0xaf4160826b02d9 0x16ec04a471d9c86 0xacc31281f6812b 0x2c8419281330236)))))) (q (q (q (q (q (w 0x4ce0df81490646 0x56c45a8e8d1161 0x264413583238576 0x852312c8450fce) (w 0x5c400481c70102 0x1c740ac80e101be 0xd541a88e430292 0x24445c86250706)) (q (w 0x3fa443b462581e2 0x4cc28281450112 0xac436487cf0122 0xbb40ac8353037e) (w 0x18941738991058a 0x22e445d80f11302 0x2d5c13b88388113 0x3c431b85950112))) (q (q (w 0x3c4721816c8113 0x38d406e82c104d6 0x226048808905de 0x355a099c95d1bc1) (w 0x260440381330b76 0x2d9c40b8ac71176 0xc8c11c821704a6 0x189642287e701e2)) (q (w 0x3b4438ec63d1225 0x25344a2893f10d2 0x3c410b82390c4a 0x2e460c85a48c4b) (w 0x377c140815b056e 0x16ec1918281852a 0x3bd214ac8450fce 0x330c15d84af02b6)))) (q (q (q (w 0x183c2c5825304b2 0x23b45b586d30c1a 0x250c723893b158e 0x205c3f38acf052a) (w 0x26045b38845106e 0xa043404295865e 0x38642c588450fce 0x252c4a389411272)) (q (w 0x16fc2de89928503 0x6bc80a815b0b46 0x17b433f867d189a 0x265c3fd86d30dae) (w 0x3ae4303858b106e 0x24dc478893f1302 0xa0414a8949128a 0x2440448383065e))) (q (q (w 0x37410782c0835f 0x2440d780f10c4a 0xa060af8992835f 0x1b2433b85051105) (w 0xa564c088290d5e 0x1abc14a8a851295 0x260441482ef0b76 0x25744b181af058a)) (q (w 0x6bc17782c50d92 0x12e433f8992852b 0xd046b586d3189a 0x1ec433f848c8647) (w 0x313476a870902a2 0x32a422f84ff1452 0x227c0a288691372 0x181c2df85bd0646))))) (q (q (q (q (w 0x20dc3e781d50b16 0x205c75c87fb1302 0x10d438e432396ce 0x17ac19189e50b42) (w 0x181c2c589970ff6 0x24fc21d81591d72 0x251449b888511e2 0xbb414a8949129a)) (q (w 0x133c0d782e705de 0x2b8a0d7c0890122 0x3de214ac32f1992 0x279414a814508be) (w 0x394c1978ae30b76 0xe0c19786d30cea 0x2443038c81042e 0x201c41b88bb1166))) (q (q (w 0x22c40d785951302 0xc8e31e8ad4852b 0x229a14ac2951169 0x117c426443b8112) (w 0x3352257c1450a0a 0x181c2578cc91ad6 0x1abc33a8e5313ca 0x260481d8829106e)) (q (w 0x6bc2ca80910876 0x16ec14a82ef058a 0xbbc09988bb1166 0x18f48144133852a) (w 0x24a221dce530932 0x1c546c682530dd6 0x179c5b444af8682 0x10ec49485470216)))) (q (q (q (w 0x251c1a084af1192 0x20dc37687171276 0x10ee5b387c51302 0x2b543cd81211251) (w 0x251c04889631312 0x23b421d889b028a 0xa5417782ed0266 0x6bc04485950122)) (q (w 0x2462cf89728113 0x22671e80891171 0x1f0c18a8be31abd 0x55479b41218ed6) (w 0x6be60588048267 0x22414ac63b01e1 0x10ee1768f868113 0x304a257cc530725))) (q (q (w 0x315c6f2459f89e2 0xd8c04445e78932 0x183617681328113 0xd5c740820d14b5) (w 0x22e44ce88b08c4b 0x34a433a8dcd116a 0x296c0e38ebd06ae 0xe0410582b9015e)) (q (w 0x8c47208e811d46 0x2241ab80f1046a 0x24842b9892c8417 0x19d43e7897b146a) (w 0x405c56a86e50b0a 0x2147488149026e 0x3aa41628dcd0012 0xac431e805500ea)))))))) (q (q (q (q (q (q (q (w 0x230c0ac8d67046e 0x36f470582ef05da 0x3c404483570416 0xacc73780208417) (w 0x359c11b85c30562 0x36f470582ed1186 0x18dc1ab863d0c4a 0x22407886370416)) (q (w 0x6fc5cc81588043 0x26cc2ca8c370422 0x18c4010863704ee 0x86044835701e2) (w 0x22aa105c9c11165 0x22c44378851012a 0x2e8c74188b51172 0xc8c4c440958cea))) (q (q (w 0x83c6ea8da08563 0x564176c3650706 0x3c40448ddd0266 0x40ec45841338042) (w 0x22e46cb88b51172 0x18dc09982c505de 0x217c428413381e2 0x13dc48e43239172)) (q (w 0x19d463e4573928a 0x22c4455899d073e 0x25fc3de85951172 0x248481089188c4b) (w 0x22d432c86c70c4a 0x19f647288f08c4b 0x1d445684551f85 0x1c5c18981a9042a)))) (q (q (q (w 0x25fc37688ab0f56 0xe0c129832f0cfa 0x56411a81711732 0x37342b982ef1bba) (w 0x18f42ca8f2f0c4a 0x8404481330c6e 0x19ec684413381e2 0x260c4ca85c51c3a)) (q (w 0x5640ea8ddd058a 0x2d044c4841708ba 0x262422a871c8c4b 0xb9c0ab82ec8d03) (w 0x8430686810c4a 0x209a173c08901e2 0x265454082ed8cf6 0x7546ee82c51306))) (q (q (w 0x381411c82b08c4b 0x20a420b862502b2 0x250c4c08b411312 0x183417389451266) (w 0x22407886370042 0x3c431e87868563 0x26dc24c8de485cf 0x262429e8ad5028a)) (q (w 0xac431e82e71682 0x4cc31b85950042 0x56c52742b181e2 0x13b416082e7872a) (w 0x21bc312c0dd05de 0x21143f3850509e2 0x1ddc7e981588d03 0xbbc71a84e91bba))))) (q (q (q (q (w 0x13c4340895d01ba 0x4cc31b860d0562 0x1a06010808901e2 0xe543318aab0b4d) (w 0x1c7627484ed08f2 0x562340c6811171 0xbbc0a18aa31bba 0x371a405c8730f0f)) (q (w 0x28c11785e517ee 0x1cf43a986af184e 0x1b9c3c78675065e 0x1814304860b0dc2) (w 0x115445e853d0c9e 0x189443f8ff7201e 0x1c5c4b687e714be 0x211424387ab13ce))) (q (q (w 0x1404405897f0dda 0xdd4152850509fa 0x1964278863703f2 0x8be2dd80890c7a) (w 0x1796278878712b9 0x15d2117c22f1171 0x42c2a28b8713ee 0x3cbc11785e48c4b)) (q (w 0x18dc2ca80210d02 0xac404480f10266 0x56479789428043 0xe540ad81711332) (w 0xbbc2768ddd0582 0x24cc49d896301ba 0xac401084f10b2a 0x22407881330c6e)))) (q (q (q (w 0x3a1a010c29506c6 0x21944c4408984ea 0x1c72078c84512da 0x21ac47741338b16) (w 0x8be47988ed11d2 0x20a444185bb14a1 0x14144ae900112c6 0xf4a14ac6c91302)) (q (w 0x9e406f8671098a 0x28b2158c49d1a32 0x11542bb42ef81be 0x264032814a86c7) (w 0x6660cc81828aef 0x1796482886b1201 0x22044438f1510e9 0x23ec2f288fe8d03))) (q (q (w 0x21f443588828bcb 0x179416f8881110e 0x19dc4be473d8d92 0x2204443887d1106) (w 0xa544c082df1052 0x846e685e51b9a 0x32341088b508ea7 0x1fa46698b571bee)) (q (w 0x2e846fb478784ee 0x202e13b8b5d0b2a 0x20b613b882d1639 0x20e63a98787152e) (w 0x1e6c4738f1511f1 0x100c31f484d896e 0x2d8c29b485f880e 0x8432c884d10be)))))) (q (q (q (q (q (w 0x20e445a88a31b9a 0x4640a548658ea6 0x228c32c8dcd109a 0x1524341882690d7) (w 0x260c10c8eb3082e 0xb7c60a8cf3132a 0x251c49988ed1102 0x2192464c8a311fe)) (q (w 0x1d4c41c88c910d6 0x14d2432c0211b9a 0x60a435c49f16c6 0x40ac4c282bf02aa) (w 0x21ac0578115130e 0x127c33886730b2a 0x2134432800904f2 0x8432c88a31192))) (q (q (w 0xafe6e687531072 0x21dc3a9c3371dad 0x18f409388e3122a 0x1de4432c7cb03f2) (w 0x8415f88391302 0x1d4c44042bf9b9a 0x1d4e47f894711da 0x20e44c08779057e)) (q (w 0x37c3af42bf8042 0xa2c775483984ea 0x19dc79882950f66 0x258c4af888310ea) (w 0x141427e85012002 0x21ae01088a30e7a 0x258c43f86071009 0x1aa428284fd2002)))) (q (q (q (w 0x1cf440388370d56 0x21aa14ac981052a 0x201601082950c6e 0x24405811f1e81) (w 0xafc40282b11b9e 0x14143408ffa900b 0xa5431b873d1146 0x17400442958042)) (q (w 0x126415885350a66 0x23245a0884d0a7a 0xafc14a86590042 0x1d4a14ac8051146) (w 0xa544c0877910ca 0x343a14ac8050042 0x18443c88c1519ca 0x3ae44c08a5f0ef2))) (q (q (w 0x40044b1895f10ea 0x141427e85011ff6 0xa560108805052a 0xafe52e875b198d) (w 0x20a45b781411141 0x182c4c946819302 0x25044ce8c810cf2 0x18d434089391296)) (q (w 0xb5c22d845d1a62 0x1f2c403882905ba 0x26043648eb301e2 0xafa078c8a30446) (w 0x3c42f242bf81aa 0x14da078c2950042 0x24a429e811710be 0x2dbc3cd8b411136))))) (q (q (q (q (w 0xafc0788009128e 0x35dc50740f1852a 0x2d0476f8ed517ae 0x1ab42e0c5c10d03) (w 0x20a431e8d308e7b 0x1d4e07889810f96 0x226c4948e1b1985 0x2dbc3cd858b0a7a)) (q (w 0x18dc499893b1682 0x1d4c4a38e471286 0x32143af40f181e2 0x19dc3a9c0dd09d2) (w 0x1d6e482890111ee 0x1aac16e8dff0c95 0x27144da828b08b6 0x1d6c11188059e62))) (q (q (w 0x140427e84f709e2 0x260440387791146 0x1d6a426cb67102e 0x21323adc4f709e2) (w 0x1d4c2b9484d8042 0x205c4268e471286 0x3c4278829516ce 0x19dc3038e168ea7)) (q (w 0x241448088fd0b76 0x39ac640484d91f6 0x19dc5668611126a 0x217e28084fd0d4a) (w 0x16ec3d9c6070f65 0x24f2432c9191236 0x31623d9ce1d0f66 0xdfc7e88d0f1dbe)))) (q (q (q (w 0x19841298e35058a 0x37427484790f66 0x13c4672885f10ca 0x201c3bc850109ee) (w 0x205c4c088371052 0x37409947b396ce 0x252c70789410267 0x18dc42687b31272)) (q (w 0x201c27e84f10042 0x205c4c088371052 0x213642287e716ce 0x13a449d84791989) (w 0x250c2b9863701ba 0x1d4c42689331c8e 0x3c614a80f109e2 0x202c08b811f2005))) (q (q (w 0xafc6f184f70012 0xa540788787105a 0x267433c878e81e3 0x116c22e833302a2) (w 0x3acc79889391296 0x391c39e42bf9e2a 0xb5c15f89471266 0x8bc2f286c905ba)) (q (w 0x844c088291146 0x56c15a42bf81e2 0x293c33b86610d5e 0x23ec48289010b76) (w 0x201c3bc8804856b 0x88c28084fd1302 0x260441482b50e7b 0x21143f38b67102e))))))) (q (q (q (q (q (q (w 0x1dcc12c8f248ea7 0x250c19b866106fa 0x23fc4a388ed1c8e 0x13a41ca84790ea6) (w 0x140445680dd09da 0x205c15f84f109ee 0x26045b38779106e 0x3c414a80211146)) (q (w 0x19dc32286d2857f 0x24e449a8337182a 0x343c1998a0e8ea7 0x12e43c7879102a2) (w 0x116c22e8753133a 0x2d0441b82dd05ae 0x8bc4c086c91d66 0x1d4e01080f10bca))) (q (q (w 0x1b4c41381df141d 0xb5c2a685490d5a 0x1b245b58829106e 0x250c72389331302) (w 0x842f28947066e 0x8be078822f0ea6 0x19dc1bd833711dd 0x18dc3d945e58d52)) (q (w 0xb0c05c8c988d93 0x293c36489388ea7 0x20a440b87e7056a 0x11e44c08b67108a) (w 0x1d4c0ad84ed072a 0x22b406e84f109d2 0x8bc14a802109ee 0x24ea15ac2bf01e2)))) (q (q (q (w 0x24cc4a189990c6e 0xe543a9815b056a 0x22b406e84e909da 0xafc11784f109ee) (w 0x23f2117c0f1052a 0x297c4e886070c6a 0x375c75c82e311ea 0x23a215ac8fb120a)) (q (w 0x12dc78a86cf1b72 0x26047988b41100e 0x8407682b50cb2 0xa5411788a3054a) (w 0x62c6fa42b581e2 0xb8c81d8eb90c0e 0xafe47d890511fa 0xb8e4748dd71a25))) (q (q (w 0x8ac1138ce51df9 0x3acc60a877908ba 0x12dc17189811682 0xa9415a8637057e) (w 0x3c4117865901da 0x340215ac021052a 0x3f7c20382bf8232 0x1a0405180090786)) (q (w 0x24a410e82191962 0x33941bd853d1136 0x2d045b7879b182a 0x26043bc83370cb2) (w 0x228c47686ed0e2e 0x50456a42e3854a 0x3acc5b7889b0c7a 0xad447f894705c6))))) (q (q (q (q (w 0x8bc07882950042 0x59c0868702856b 0x184452785250e12 0x25fc52f89970f8e) (w 0x16ec75c80430a86 0x2414470800911f2 0x13f4451873d11f6 0xe5423c8d190a02)) (q (w 0x374274849909da 0xad427884f7115a 0x8414a80f1045e 0x150c3ec812682cf) (w 0x7e448288f911fa 0xb046878c9c85c7 0x293c308815b0f22 0x2b8a25bcce50b76))) (q (q (w 0x249449883370a86 0x20dc3f384b711d2 0x26044228779100e 0x13b41ca850109fa) (w 0x13dc45680dd09e2 0x245422a8b8a896f 0x24bc4bf87ab0c7a 0x18dc17184b71282)) (q (w 0x13b41ca847902ce 0x22b406e84e90932 0x8bc15a84f109ee 0x59e010829501e2) (w 0x1e4c0ef84130501 0x1aa434186d70b4a 0x1de441b87e70d4a 0x2d1c4c088450ada)))) (q (q (q (w 0x24cc28084fd1146 0xa062a188ed066e 0x1a9436b85e30b41 0x21142b688370fce) (w 0x18dc49d8b471302 0x24a419b85430502 0x23fc4a3893311da 0x11e424c839502ce)) (q (w 0x22b406e84e909da 0x8bc15a84f109ee 0x3c6010829501e2 0x204477c86dd0a6d) (w 0xc9c196859500be 0xd7c7cc416796ba 0x3a8c463422f8652 0x328c6464281865a))) (q (q (w 0xd7c02a815902e2 0x71c4d9832d06b6 0x9dc0b3429584ee 0xad61798f4c82cf) (w 0x8be11781c31f31 0x1ba20b3c00702cd 0x14f41978db90c0a 0x2d0450788070cea)) (q (w 0xb8e1118981133a 0x12de1d682ff0725 0x31722b6ce75064d 0x8bc50982f30076) (w 0xad615a814c8077 0xdf2308c1171111 0x14f43e946838e8e 0x1b2629d853708f2)))))) (q (q (q (q (q (w 0x1b3e16e82d71bfd 0x27144da8db908b6 0x26047988779100e 0xb8c27e85010446) (w 0x3be11180ee85c7 0x8445482e31161 0x3ba171c0f11146 0x178c62440ef88aa)) (q (w 0x14a4292857b0c92 0x1cf628084fd0b76 0x13dc3a3c4e91159 0x66404c477389e2) (w 0x1364456419996ca 0xb8e17188b48f0f 0x205c47c8bed0cc5 0x3ab45b3853d0a8a))) (q (q (w 0x23d447e84550b16 0x223c480863d0c6e 0xcb413b825311f6 0x2044284793838e) (w 0x2e1a3d9c2b7042a 0x241c48b88930a8a 0xb140b682c08fa7 0x8b43bc87b306f6)) (q (w 0x71c5078981042e 0xd841ad835f0f26 0x71c194832d065e 0x784640416d8042) (w 0x1e44687870f141e 0x267416e82d70972 0x1e4e4c088072076 0x2d0422d845d1162)))) (q (q (q (w 0x3b6425a47b39d66 0x1abc1bd837f0522 0x32641608659058a 0x20162dd8a4f02b6) (w 0x39fc27683951162 0x13c427b8505115a 0x20a43bc80070f66 0x1b1c42287e71302)) (q (w 0x3c40b680211152 0x1f9c402416d85c6 0x260442287791052 0x3ab422a81268f67) (w 0x45c44788f90a8a 0x11743c94805823e 0x1e4e7598b4108b6 0x249a3e9c63d0fa5))) (q (q (w 0x1cf431b8b1d1632 0xe545278b9702b6 0x1f4c27484ed08f2 0x13c427b85051c6e) (w 0x201c3e387e70f26 0x26044bf88450f9e 0x1f4e31e890a8e7b 0x24942a28ead08aa)) (q (w 0x47c402873d112e 0x7e43638021022e 0xe543d9473d8206 0x14144568e3709da) (w 0x22c43c984f109ee 0x1cf401080071152 0x5b417180f10d8e 0x23dc06f8cc682db))))) (q (q (q (q (w 0x1f2c093473d89ee 0xa040b8873d0f67 0xa060fc800904ea 0xdec0ac82c51c5d) (w 0x3ca4751832f06be 0x2443c82750ada 0xb1404480088e7b 0x1cf42b6832f06f6)) (q (w 0xa043c984f70a0a 0x22601089810ef2 0x1de4113845d1a55 0x26045078eb31682) (w 0x24641798e348503 0x61414084f712ba 0xd841af8159112e 0x9d42b68ea3065e))) (q (q (w 0x8404488fb0012 0xa060fc87b28113 0x1dcc27682e70ea5 0x22b4173c0df1a32) (w 0x2414084f109ee 0x22140c8450fce 0x13c427b88ad05ce 0x21143f382810f26)) (q (w 0x8404488b10503 0x2260b682e301e2 0x2d04078cfc111f1 0x1cf63b9879305cf) (w 0x13a23a9ce931231 0x225c2a28753175e 0x474089873d124a 0x5b400480b7015e)))) (q (q (q (w 0x1f4a39ec0890042 0x2dc05787730f96 0x1cf414080890012 0x22601082e302da) (w 0x15b20b6c55d0a69 0xccc413428186c2 0xb7c76b8d751306 0x22d2171c9810ef2)) (q (w 0x39aa044c8b90112 0x1db422e84ad050a 0x2f941bd8b410a4e 0x15140ee810b1e26) (w 0x1f1c4c08779066a 0x150c65f473d92fe 0x260441b8c15066e 0x1e4e2df82e48ea7))) (q (q (w 0x1f1c5a0859f0a49 0x59c405459f92fe 0x1f4e266813e8f67 0x2442402c69d00a2) (w 0x212432a484d873e 0x22bc45688b709ee 0x1ece04487b31162 0x129c1c784bb1c25)) (q (w 0x1c743158a549093 0x13c4282886f01ba 0x21145a087e714d2 0x217e45b88b10112) (w 0xca437281551009 0x3cec4448361045e 0x22bc42f853d0a8a 0x3b5c43748058f66))))))))) (q (q (q (q (q (q (q (q (w 0x2604416877901ba 0xcb419381c7065e 0x1ecc454880504ee 0x2d6c44747b38042) (w 0x10643ac480591ee 0x2ffc421865f0916 0x406c7078e23068a 0x20dc4228a6916ce)) (q (w 0x21d2432c91f1302 0x2623adc5050eb6 0x162c4324035806a 0x13f428089191236) (w 0x33245a08a2909ee 0x2d0427b891e90d7 0x9d45398cc910d6 0xc3415288050012))) (q (q (w 0x21e641c8008900b 0x2286482875b0f35 0x198c1e2867b0eb1 0x121426b809b1986) (w 0x252c49c80090b16 0x14fc2a08fb71246 0x1ef45a08eb30f36 0x1d664228a6912fe)) (q (w 0x150c2c588651451 0x383c48c891f1236 0x1d6427b84fd0a02 0x29a401082a51142) (w 0x12147934759908a 0x2014140875890cb 0x1ecc0108879061a 0x22431880890c56)))) (q (q (q (w 0x240459f89048503 0xdfc0ed837a8eb3 0x1de42a0894b1b2a 0x2d043cd8983132a) (w 0x73a3acc7591302 0xcb40f286310c56 0x2241408277064e 0xb742e042818f66)) (q (w 0x19dc59f8ce50d5a 0x26043bc884512da 0xa0614088ae8b83 0x34d426d884d1269) (w 0x1ece31788090196 0x1eca402cc7b1155 0x13dc4bf87bd000e 0x21360448281115a))) (q (q (w 0x1a1c0f0852116d1 0xb742c58b270be2 0x3edc482893905ae 0x23cc81a894b0eb2) (w 0x15043cd8b670fee 0xb8c45347599682 0x14fc06e88a910de 0x2024171cb410a82)) (q (w 0x228600380211162 0x1414464ce7f1011 0xa04003884d1142 0x21264248448909b) (w 0x222472c62b0111 0x213642689498c62 0x23a44988221137d 0xe94008846111f6))))) (q (q (q (q (w 0x1cc43d7847b0742 0x136c26c83c50a3e 0x18643734461915a 0x26fc1978221162e) (w 0x209c407447b8e2a 0x22ac19983311f6a 0x1e6c422896d0e2a 0x13dc5a085410a7e)) (q (w 0x94c45388a91166 0x19640038ef90c5e 0x147e45188ad0b2a 0xfac1d0810d0ec1) (w 0x94c4858b7b1f6a 0x24c40d98ef90c5e 0x10c003851f11d2 0x25fc3de87ab0b2a))) (q (q (w 0x13dc5a085410a7e 0x2a621d0c8a3115a 0x1c545bd832f0a42 0xe8228fc53d0366) (w 0xb5c6bb43a18042 0x1e3c1978bfd141e 0x238c3bb8b5f0dca 0xb8c317875f0892)) (q (w 0x228c04488e111e6 0x14f43cd897f13ce 0x845a085410a7e 0x147e28f88b28c33) (w 0x22ec171875f04a6 0x1fdc3cd8b410c32 0x8414088a316ce 0x1f642bd8b8a85c7)))) (q (q (q (w 0x1eac475862f11c6 0x1d8c45d461992fe 0x22cc01081b31152 0x22ac3ec88b28f5f) (w 0x1ebc317851f101f 0x11e412983950c32 0x39fc3b9875f09da 0x21341d084f10a0a)) (q (w 0x228c5b387f70112 0xb8c458451f8502 0x22442683a10a3e 0x239404486310502) (w 0x330c1e28d3e85c7 0x1ef42428b530cc6 0xe864228a6912fe 0x147e06f88352059))) (q (q (w 0x14fc2a083a1115a 0x1f3c15285810b0a 0x23ac2c5809b1302 0x1c721d0c08911d2) (w 0x13c4282867d1cfe 0x211453487e70742 0x23a4475858b0012 0x201445b43a191de)) (q (w 0x25fc3de88ad0c5e 0xfbc294467d8112 0x1cd438183a9021e 0x2d4c00a83c50e12) (w 0x291c498809b1a6a 0x22b433e8009126a 0xe844bf87c70f7a 0x150429f858505c6)))))) (q (q (q (q (q (w 0xa044c087cf0b02 0x43c28f8008821f 0x1dca087c08905c6 0x22b473f84ed206e) (w 0x43c27884f70a0a 0x20d4339410f8502 0x1654004828184f2 0x22431582e3021e)) (q (w 0xb8e3cd88f2821f 0x43e4578949021d 0x33945b585011e49 0x1de419b85c1182a) (w 0x1e347c443a19302 0x339410e8d770d02 0x26245a08c150a92 0x1ef44c0877909ee))) (q (q (w 0xddc04843a992fe 0x18147e686ad164e 0xcbc37286e70cea 0x1fdc4c0882909ee) (w 0x99a048c1b316ce 0xc5c16b82dd0432 0x2445fe8a0f0e2a 0x24bc31589270366)) (q (w 0x2d0438b853d0752 0x13dc32c88e70dda 0x23e415288ad1516 0x1de45574091924a) (w 0x3b5436a42679302 0x33941bd8d770d52 0x20dc3bc8337182a 0x23f228fc5011302)))) (q (q (q (w 0x1c547467d8c56 0x35942b6478d80be 0x223c29e8e1a8f5f 0x162c5b78b411986) (w 0x8448088fb11fa 0x19dc08780890c56 0x23f2402c0211202 0x11e431588fb198a)) (q (w 0x23dc43a80dd09d2 0x201427884f70a0a 0x8448089050cee 0x170449148058112) (w 0x213626c8919123e 0x1a0249acc7f1b25 0x262449a86ad079a 0x283c10e82191052))) (q (q (w 0x26043bc837b05ae 0x248c70884d68d03 0x17c194832f0d02 0x244bf87bd0806) (w 0x14d429b84791396 0x25244518b410a7a 0xca249ac805021e 0x24d22b6c56d0f1a)) (q (w 0x25023c6c0890c56 0x1a0449c894b1e4e 0xca4196832f04a6 0x14dc23c840300be) (w 0x211429e8a690a6a 0x43c43c88a31682 0x224318878d100a 0x283a340c0890c56))))) (q (q (q (q (w 0x339419786d51e4a 0x13dc707856d1c46 0x260441b87790a02 0x14dc29e885e8f1b) (w 0x1a043c6832900be 0x244249ac10f100a 0xcb4129866118fe 0x14dc23c82d900be)) (q (w 0x20dc36a853d0a6a 0x257e4c0884514d2 0x252c4a081332001 0x874354895f1272) (w 0xcbc507837b0432 0x1e3441c8879126a 0x21143bc87e714d2 0x201408788a31302))) (q (q (w 0x1c72099c68109e2 0x1a062c587e714d2 0x18ac04486310265 0x2aec47e41338112) (w 0x18ac29e8a690fee 0x24045a0884516ce 0xfd47c7471d91f6 0x22dc331858b0e1e)) (q (w 0x17c19682531162 0x1eac28e80430806 0xfd623c84a50956 0xd643380351105) (w 0xf0c01a8d090cc1 0x8841fa84930726 0x94c50782170432 0x14c194832d065e)))) (q (q (q (w 0x24117805900be 0x272c16b82dd05be 0x14dc643826708f2 0x105c2278a690a6a) (w 0x26244bf88450a7a 0x228c38e86411682 0x84044810f0266 0x21121fac0890c56)) (q (w 0x21d433e80dd0d02 0x13c447d890111ee 0x162c315891a8957 0xb5c6b987b1091a) (w 0x1de4534837b0d52 0xcbc5078981108a 0x14742b68919123e 0xad2246c4fd09ee))) (q (q (w 0x198c2c5887f01ba 0x1a6c12980ad1c82 0x38d443f40ad864e 0x330c330858b04a6) (w 0xcbc1bd82c50d52 0x26043bc84f1015a 0x3172056c84514d2 0x8bc50982f3006e)) (q (w 0x157429e8d711ffa 0x2b401d895c806f 0x14f42ae8a29006e 0x14ec29b8479097a) (w 0x18ac28284f10042 0x194401a40378c5e 0x124c11786611582 0x195a01ac53508f2))))))) (q (q (q (q (q (q (w 0x1b7c5148ddb089e 0x1aa401a853d0a56 0x283c1bd82170442 0xca4196832f04a6) (w 0xdc02c805f00a6 0x2604422877914d2 0x12ac24688790c5e 0x13c427b85051146)) (q (w 0x4cc087802107ea 0xd604486310112 0x135c2038c471159 0x330c2c5859d11fa) (w 0x14f429a853708f2 0x20a433b8b410d5a 0x1d6c4bf87bd1302 0x21145348901120a))) (q (q (w 0x32c404403791f6 0x228c4bf87bd109a 0x1b3445d403b88f2 0x2d0416f8ed7132a) (w 0x220a056c9810ef2 0x21cc443887d0742 0xec40480dd015a 0x228c0878037000e)) (q (w 0x250201dc021006a 0x2b62e090351e66 0x24e46598ce51e49 0xea44a5413391d2) (w 0xf1409980ad11de 0x26245a088ad09ae 0x26044bf87bd0ef2 0x11e41f2803b188e)))) (q (q (q (w 0x2d0429e85350a6e 0xd401b88a30a3a 0x244201dc10f0042 0xf14099839f0b82) (w 0x11e420084d71c22 0x1ef429e85350a6e 0x25fc5a089890ef2 0x2b645188ad1302)) (q (w 0x14d429b849b171d 0xdc01d80ad16c6 0xee010810f006a 0x23a4477881b11d5) (w 0x2b62f286d5066e 0x330c27686a512ad 0x2504443858b01ba 0x14f405689391296))) (q (q (w 0x13c429d853708f2 0x1f9c4c088370ef2 0x23aa15ac84514d2 0xe8632e858b0742) (w 0x4ca1fac51f11dd 0x179405683f50742 0x260441b87790a02 0x2502056c84514d2)) (q (w 0x24e44a590351596 0x2dac19b8ffa8743 0x14d43b9853d01ba 0xe841fa80ad08f2) (w 0x2d9c3fb82b507ca 0x18ac27b88ad0a0a 0xd401b88a30076 0x18c40108089021e))))) (q (q (q (q (w 0x2aec43f40378112 0x1e1a01dc87d1106 0x202215ac0cb01ba 0xec15a83a1906a) (w 0x14d4133847905be 0x43c38e8b410a7a 0x2114534897f0f7a 0xdc3158b670fee)) (q (w 0xde01080350112 0xee27882ef1191 0x22b42828e7f0ee5 0xec45642b589ee) (w 0xd401b84f70a0a 0xd60448631021e 0x2d6201bc80b0011 0xee456839f0266))) (q (q (w 0x384447a83a911c5 0x135c1e2803b05b2 0x2d044c487790f7a 0x13dc28e898112fe) (w 0x23d201dc8a3115a 0x252401d413396b2 0x11e424f8499006e 0x196401085350a6e)) (q (w 0x13a201bc10f006a 0x141445684991cfe 0xee5a084f109ee 0xdc29e810f006a) (w 0x29cc7538166806f 0xb6613b8b1f0c56 0x81c19782210ed1 0x94c3bb8ba30dca)))) (q (q (q (w 0xb0415e815b0332 0x1bb43a885351146 0x100c0998267058a 0x135c29b805900a6) (w 0x1ef445684d90196 0x8416c849912fe 0x113c004853508f2 0x22b427b89890c56)) (q (w 0xdc29a849f0932 0xde044810f006a 0xd401b853d0075 0xd60448631021e) (w 0xde2ea803907c5 0x45c66482b51681 0x2408990028073 0x245c435891e8077))) (q (q (w 0xec27b89fd11ee 0xd401082a510f2 0x217c254403b861a 0x1c08b80391992) (w 0x24ba01cc0350076 0x23e4492892b0b82 0x39fc1d0403b8eb2 0x13dc28282b5115a)) (q (w 0x8401c88a30076 0x22431880890c82 0xee08f80088073 0x14e4828551111d) (w 0x6cc81a8b6f1131 0x2d040298a4916d2 0x464087ca8b1cd2 0x45408741338206)))))) (q (q (q (q (q (w 0x3e6c08181330012 0x23f4583888e821f 0x2da208ac8e1120a 0x2b447990351492) (w 0x1dcc23c8a8b022a 0x13dc28281031c6e 0xbbc00481190042 0x43c27884f7115a)) (q (w 0x22401080391f36 0xe6044862b006a 0x2b671b862f1091 0xd400481171ec1) (w 0x14f44cf8266821f 0x44c01082e71682 0xd408780b5015e 0x2b4456410f8072))) (q (q (w 0x43c28284f70112 0x2bc05b8746822b 0x13dc2788035022a 0x43e01a8f9b021e) (w 0x22b445786310f65 0x43c4bf87bd0112 0x22431888a0822b 0x22bc08780350252)) (q (w 0x14140564115822a 0x22408a84f7115a 0x456318875e815b 0xd405680b5015e) (w 0x29141f640ad8112 0x1ef426c800908f2 0x18c440440af92fe 0x14f464380af0196)))) (q (q (q (w 0xe405680891682 0x3712057c10f115a 0x2dc5a0853d190e 0x2b40448035015e) (w 0xb7c13340af8072 0x2024094ce371152 0xb6631884cf0042 0x14f416c80b516e1)) (q (w 0x18c408780351682 0xe60448039015e 0xbbc3188e371011 0x13c427b8505115a) (w 0x2b408780890072 0x38fa01cc0890c56 0x175401b86570496 0x1f6201bc4310726))) (q (q (w 0x33547fb887f0a8a 0x113c4c4850519be 0x3745ed84e5006e 0x1b6c317811502b2) (w 0x2b7c6fb829506be 0x16c08b89b316a2 0x128c004805d009e 0x20445e98479016e)) (q (w 0x2240108277167a 0xde2ca8039006a 0x2e8c42e847b1165 0x190431782c10332) (w 0x22a413382c51146 0x15412984610196 0x2477c8043009e 0x1e6c2ca86411176))))) (q (q (q (q (w 0x1d443dc81030a4e 0x1ea45b387f70dda 0x14f44c4844f090e 0x21140488b410a7e) (w 0x24645684f71146 0x244056c0b51ca1 0x22401086310b2a 0x24601b8039006a)) (q (w 0x11243bb81350dc9 0x49431781290ebe 0x3cfc0448b410a7a 0xd401b84cf115e) (w 0x1db2057c0910042 0x18641298777155a 0x14f415a8479022a 0x22427884ed072a))) (q (q (w 0x39fc2cf85431176 0xd408180910a0a 0x18c40578037115e 0xec01a40378112) (w 0x4cc004403b806e 0x3114710409189ee 0x136406581150eee 0x17408c853308f2)) (q (w 0x2d043dc853d0012 0x24479784f7108a 0x840448035006e 0xec45685950072) (w 0x33540ee88748077 0x85c5a085051ff6 0xf541e8865701ba 0x156450986d915de)))) (q (q (q (w 0x46429985e70a7a 0x394c59e800900ba 0x224010803b0932 0xe42ca8037015a) (w 0x22aa01ac8e5006a 0x3cec01bc8b30aea 0x162c7124039915e 0x11f2048c8f50077)) (q (w 0x309471040af8912 0x4565ab8e64821f 0x143ce84a71605 0x4a60e3832c824b) (w 0x4ce13c849d0ce5 0x2f520ccc36f1b41 0x47c547424b9592 0xff429942d9800e))) (q (q (w 0xff408f853685cf 0x2459c8bf285df 0xb9c1f6436f8b32 0xe8620182d885cf) (w 0x22b21d4c1651b1d 0x18e438943f59eb6 0x10063f488a287fb 0x2722218ce4d0e25)) (q (w 0x424381446182ca 0x3e1418b447b820a 0x11f61a58ae2862f 0x1b0459a83070cdd) (w 0x12363038704860f 0x246c48e847d1245 0x2b9446744ab9126 0x1bdc37789468a3f)))))))) (q (q (q (q (q (w 0x24542ba892e8a4f 0x20fc493452b9282 0x286c3e2852b0a4a 0x1047b9452b8082) (w 0x1bbc37889448adb 0x167e40788ae8b3b 0x1044bf45c188f2 0x179661889288bab)) (q (w 0x17bc2ba831115c5 0x26043fd87c7106e 0x181c3788eb912fe 0x1045a043118082) (w 0x18660208c148bcf 0x19461c6838f0ac5 0x1f042f88bdd0a45 0x1f0c3b583eb0366))) (q (q (w 0x160a340c0410fea 0x10422b807b1a0e 0x1b361f589f88d5b 0x18b42e0c5c11705) (w 0x1d3236fc6510a7a 0x32ba382c04102ca 0x1bcc36f471d858a 0x51477d46df8c56)) (q (w 0x1d362e98ccc8e8f 0xc4236fc6df1175 0x22ac45a88b307d6 0x2792188c6df0a7a) (w 0x11545d385130d4a 0x24a449689270082 0x14f418889090eb3 0x22d2188c6df0b3a)))) (q (q (q (w 0xcdc454475b8dbe 0x1dce0888d5a8ed3 0x22aa3bbc169149d 0x31e445447738ee6) (w 0x1b5c36a88b50ee6 0x2d9c50d86ed12d2 0x1dce020897f13ce 0x13f460586cb184d)) (q (w 0x11545d38111117a 0x23d447f88fb0b76 0x20a43b983370676 0x25fc4c089e7100e) (w 0x1d4a19dc59d0082 0x1f445c347538082 0x25143a989028ee7 0x167429e86330676))) (q (q (w 0x9f219dc3110dbe 0xe8c3bb4753893a 0x375c08884fd07ce 0x22d445888ab114a) (w 0x11e42928523021a 0xcec29e80211706 0x279c5b387c50ca2 0x18cc42287e712fe)) (q (w 0x10436f859d0622 0xcee1d183e68623 0x279c1888fb11225 0x1b7c2ce853d12fe) (w 0x22a2188c8af0082 0x1b5433a86c10e3a 0x2d9c50d86ed12d2 0xc4429e87690082))))) (q (q (q (q (w 0x24ec7ef86cc8623 0x38d21f3c041061a 0x279c5c346cd85ee 0x1bc437a88fe8e3b) (w 0xc4636f83110ed3 0x1dde35e85ab0cd9 0x1d4a3c3cda71169 0x1b04336866f05f6)) (q (w 0x2c44654478d979e 0x243c7d6885b15aa 0x1040a28f6c8f67 0x202e0208bbe900b) (w 0x1b7c29e88050acd 0x1bc43ad43118622 0x1ddc27343118622 0x1d6e0208a288dbf))) (q (q (w 0x2532188c3111175 0x50c28d45278a4e 0x203e3038ac4900b 0xc44278853d1d2d) (w 0x1bcc2f343118082 0x20d61f58b4c9037 0x20fe278853d0bcd 0x22ca188c3111175)) (q (w 0x2d9c3e28eb50aea 0x22ac45788498082 0x21760f886e2909b 0x23fa426c53d1099) (w 0x26ea42fca3f1d8a 0x2d8443f43b38766 0x25fc3ec89e7127e 0x1cf448748678082)))) (q (w 0x224239ec8f51122 0x1702435c90917ca 0x16546198565071a 0x28ec188853d0c5a) (w 0x10451d873c90f3 0x1cf451d88488e7b 0xe7b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3062420740409147867142),(9,10847144907794660253719),(16,1116998822741934174),(26,74961887142613322904313950),(27,12766200854575686836250),(28,12766281934770598952986),(29,109412029908202684592807978),(32,95),(41,1135012669683376192),(49,1950085030084952078),(52,9298023808193931870364),(55,9187577560622870315190),(59,6899906535768877908119),(68,74962256289190918019350622),(70,113811198722191),(72,7342742365850772844723108072390698),(73,986403230916870298),(74,5030644244868899708450371552673839),(78,139104395862189),(81,6368958884011645846577117779017768),(82,126447528566823),(84,13577871061738244931632),(86,133605830647955),(87,34759827421229969580310534),(93,139104932995244),(94,181972664418344),(96,1139544862318485692),(97,47189460052425859839010432891090083866),(115,117659959230615),(116,1657386792527913033),(119,38690090848692411543593007),(120,981890282352779328),(127,8966135548799832473746),(131,13651113095330943262770),(135,76473561092630749182853276),(136,1585333595462557769),(138,76171477315281164759916679),(144,68626344792006845190309010120823250970),(145,119857237680263),(146,8929206034605582499975),(147,105558351282222),(148,842270998598467723),(151,119853948723275),(153,1094498968694874259),(168,222104838832168),(176,13208413748962376736809),(179,626471110608410154864590667915),(181,16322417233370934451429382),(182,1139531116342124698),(183,6125540256393235927987932551790632),(185,788223404620783751),(189,75264635363083714307678358),(191,616564265785070719723181252782),(192,7933036814230610911367),(204,5132053817007227000730447018033308),(205,869295341987151919),(209,114852675792886373519163437),(210,1049444828667314345),(213,11142099159290017587238),(215,4237642504136466491769222900821201007961079848),(219,13355924648406880313355),(221,32038452888361113923944458),(232,579413066993516285054074077322),(238,423374103060545565),(261,11142887365099632590862),(276,11806492703664235683857),(279,9334894775043940892811),(283,130304208887976),(291,132503232192657),(293,5132048865247069985325532231336082),(295,1080969475564880016),(296,5050894460773731803735194545209366),(298,11585118260682304167978),(305,33798608172834084745915700856586253414964740284426),(307,626464155521392693811075358776),(308,34456525915544702910005266),(310,828762948898070675),(320,8966153571994233585811),(324,72544035643035234079670346),(326,4612109405175234822173),(330,9335146978823103701131),(336,134700644655253),(344,9150679553479170785427),(346,115461002829913),(351,986399382491603083),(364,8929210537655118815371),(368,1080981568514555993),(369,1135009366786375738),(370,36269877760486248263516184),(371,8634067138824709456011),(374,299616854830509825973505589292),(375,990912328303599755),(380,106115288629401),(383,1139531116141191322),(387,616567893005251421378190950552),(392,9298154428528460415035),(395,777492238729148972721857060906),(401,74958713987363626233298992),(413,255043154254593399433229557778),(414,14314948153214964662301),(423,37478951172067865624117276),(433,12322934004626561294350),(435,37782289530702285125312529),(439,70730536237648054674604166),(452,1135039056150757441),(453,220457719136328),(459,576508586361430038),(461,111834567592453638510764082),(464,8929210537655454359691),(468,113806366138407),(473,968386083560824967),(474,1040450275608486038),(476,1040450275608019079),(478,119310837670039),(488,1094495120404390089),(489,9150553451042148909206),(490,1094502817254269129),(496,128103306305670),(499,39881586234721108129432972288642637850),(502,8634067138824709456076),(506,117657945169943),(510,9187577558972327649480),(512,1859630),(516,8634062630277010899082),(525,14832836800),(536,623997044361407791259945992392),(541,8929264569304701395113),(547,8855504605810728960144),(548,8486470663288824971398),(549,869292046204240024),(560,93696215596106098189680687),(561,132505379938511),(563,74962293209714411527602344),(568,13577366650333306880080),(569,131955422773392),(570,3383424),(571,131955691233424),(573,1751932692586520582),(574,114852565058373786924490781),(575,626472924476854018960980017339),(579,28455207006),(582,616559428347343398083322413104),(583,34457559077345613054541851),(597,7707939643711617809718839538794561),(599,8523368657785053659340),(602,7627107077052457967525339045756980),(603,76472638732920062094139546),(643,36271058496239748084465688),(649,38690238436166247341867100),(651,136354006221005),(655,9150449851754151936057),(659,1135043461646393468),(661,69291121041790809157195973726378098714),(668,990912328102002771),(677,224306613780509),(681,37480131907821365445066780),(683,121510733349021),(691,138553297944732),(692,3468402265405987979312),(694,1116992771736477756),(695,871585959134056323021737558103),(696,12322848423038628798478),(697,1117024663345430617),(698,12765628834750780792858),(699,515041091275998237371667669128),(700,1139531116342476954),(702,1121529912375025817),(707,37783101309053563637989424),(713,9335174031210683621558),(715,1090000867967975594),(718,136355549028477),(719,8634058124473125273682),(726,114852565094406983399596061),(727,11585257889863274291250),(730,8523418197380820164758),(736,4746653365566989284954425950994524),(737,1139516821147631786),(739,36271648864101102147436584),(741,963856092365529116),(746,3506304),(748,9150666052579047956630),(754,72543592533806323371556943),(755,8590688344),(765,130305953980587),(774,8929093428670369226921),(776,102814740209692),(777,599232499111769452597506064552),(780,68723839295536),(786,4169446095851568455709),(808,138553297944777),(810,1974350),(830,132504036917312),(832,8377236837509392865375709563412527),(833,38688024574640084908064806),(835,37480832969660159670714408),(839,1121529913448792245),(845,9335169527061702738093),(847,5111783787408652625982233968566452),(854,4722780857471039037457),(861,193521630511183),(868,542278793643060786316937191446),(870,1121514516997619865),(871,299614435835041842712264810553),(872,13577348635934461386769),(879,75264635376620353927962834),(885,1094498968963571890),(886,28992077918),(897,213856219643910),(898,4722830383870988599310),(899,213308745809960),(900,213310893555784),(901,222652312666118),(902,224851335921670),(903,224853617901608),(904,1094498968963571893),(905,9187577558973267247304),(906,38689574254271261716135983),(907,3547451),(908,1914089222441615402),(909,3514641),(910,235852828213327),(911,216057524879400),(912,6125438744705404038538038238920710),(913,3547417),(914,108202698242195238399959087),(915,508963938672173104),(916,3514653),(917,3547421),(918,218256548134952),(919,220455571390504),(920,216059672625224),(921,3187043),(922,3187015),(923,1116992773347090489),(924,162181455118376),(925,82209907568657337390530567),(926,5030631863654232618461941490999355),(927,3350823),(928,3186987),(930,164378196393990),(931,539800193592076357294021623887),(932,132505379938449),(933,1914056233065988110),(934,1121528812863414441),(936,3547439),(937,73450176591902205642440883),(938,3186995),(939,1139547611231617208),(940,5030631863654675052072291938287695),(941,8590688336),(942,73450582456316567458594962),(943,8486326530506415587462),(944,3099395317538511470598),(945,4612109392530448465962),(946,3547447),(947,8929066404873044705419),(948,131954281291901),(949,3383611),(950,4722789854223926706202),(951,1103514961828012178),(953,228706002632783),(954,108202661326189092844003375),(955,75264635376620353927921863),(959,3023169),(961,38689795660247138023440432),(962,3219787),(963,131957099831405),(964,218258695880776),(965,3318091),(966,616567893005251421379734544570),(967,222656742391880),(968,224306009833544),(969,2434168958625181997713866424156184),(971,37783101309046965024546833),(972,3187019),(973,8389353560),(974,968391031765778567),(975,837771247530205330),(977,17531121683048928624328710),(978,1139547610761617589),(979,990912328639144093),(980,3481935),(981,3514703),(982,1139516821147066461),(983,6936818045462168944774),(984,3187027),(985,41377089726531610925557046160086753358),(986,1139544862318100653),(987,4908912642396202648349303235002568),(988,3449175),(989,133055739748507),(990,3514711),(992,11585037196439035723823),(993,3383643),(994,3416411),(995,3514715),(997,576522881019347023),(998,11806492703664504242205),(1001,74054823978158554413744268),(1003,4169450600000951689263),(1004,4722848418613416312911),(1006,1892398),(1009,73147133372170714242826386),(1010,1504264403250921486),(1011,3449191),(1012,1859759),(1016,36271907132035531643879464),(1018,3383659),(1019,3416427),(1020,623997044361407791259610415304),(1021,3481963),(1026,9150562458240732897437),(1028,599232499111764944048062873734),(1029,14832107600),(1030,508966138500808783),(1031,896306371543924372040243961903),(1032,1099011914909311159),(1034,76473745650166568704188588),(1035,3416435),(1036,9335151499467107565724),(1037,8389361752),(1038,8855274904080005603375),(1039,1121523865061097589),(1041,1094478076094660755),(1043,36573880323514957748928556),(1045,38690090862203211298308152),(1046,73450729886136376067539078),(1048,164380478373928),(1049,8633923006042299809964),(1050,109412398870107956041179215),(1052,69521167570066619963170950),(1053,981878737481195666),(1054,9335047902930104828061),(1055,14832836736),(1056,124258908258418),(1057,4722929496601989464156),(1058,28186771550),(1059,4612194984015461744688),(1061,65893393987040003142942866),(1062,70730314890234365276586043),(1063,981870490338172944),(1065,1080969473349263407),(1070,1139544861982433421),(1071,136355549544577),(1074,111829881547431942942285874),(1075,614088987254382781900335497295),(1077,104580127104908851625443387),(1078,128657693171867),(1084,2765623199126184425840152419302117673618604091),(1118,1657386792527921231),(1119,626472924070831977511016300697),(1121,9335169527061367193780),(1123,842272098110234792),(1125,9150639005139001606187),(1129,11437765008663691845682),(1191,1094495120471548102),(1192,1504246261309063238),(1193,869297544769175725),(1194,14832836817),(1196,3383655),(1197,2941249),(1198,1117019161626460249),(1200,38690090808156164995727385),(1202,783720353071489158),(1203,103366643605651),(1204,3547457),(1205,3793251341227086400811801053454418),(1206,3449209),(1207,36574175471422335386771481),(1208,1878064824006098994),(1209,4722789847626051567654),(1210,119311441690777),(1211,3383599),(1212,36574175471425634928361497),(1213,4464634535077439209528),(1214,13872496542763753201752),(1215,28723642462),(1216,27717009502),(1217,4722911475605470642232),(1220,70375053131856),(1221,11437499272096421175334),(1222,1080990364070625361),(1223,16107307089),(1224,106114953126063),(1225,3099395317540793450536),(1226,4722911482202540408888),(1227,3481959),(1228,38689869460746878073749542),(1229,7084252354570109820987),(1230,4464634545523806421080),(1232,1094495670428688586),(1233,119311240405195),(1234,824256600088977543),(1235,38690090848697360352673840),(1236,116562259992721),(1237,1053939631262097546),(1238,37480722275689318188646449),(1239,37480722275684918531293224),(1240,11142297321521979711530),(1241,1094478076094898346),(1242,1441214007528063023),(1245,968386083359498375),(1246,1085473625619234989),(1247,11142315338119512449038),(1249,911162559004888571988586995760),(1250,124523824041331083014840368),(1251,1094477525801844870),(1252,11437526296992653131814),(1253,1053958323832209555),(1254,1135043461982617785),(1255,14020088512500382261301),(1257,109962371203209),(1258,128107534688406),(1259,134706416558269),(1260,8744666513181148037259),(1261,837771247731761298),(1262,139104596893867),(1263,1121523864993988761),(1264,1139547611231568050),(1265,118207567044679),(1266,4612194984016132948048),(1267,3514721),(1268,4169378535259148582959),(1269,4612095889978306289712),(1270,1572993),(1271,2089320948200596116642836349575182),(1272,3449143),(1273,3121473),(1274,707150362641645626),(1277,3416379),(1278,102814874558598),(1279,1094495120471548054),(1280,3481903),(1281,3383607),(1282,76473708734147778764562586),(1283,4464634531777360658488),(1284,1445686270402904086),(1285,777500098112323837167787278395),(1286,4722875441308947120175),(1287,576512433712496688),(1288,38689426680315922522431502),(1289,139103053766856),(1290,1117010367546597430),(1291,2892119),(1292,1035937327380496551),(1293,3416445),(1294,1121530462063755417),(1295,9187573042176412975271),(1296,1121496924475826326),(1297,869297544769192109),(1298,1139516821147631770),(1299,103366643826827),(1300,70375053164624),(1301,842269349062525062),(1303,1085473625686343855),(1304,1139547611231699122),(1305,103366642786331),(1306,3383631),(1307,2892111),(1308,136352327803005),(1309,16644571265),(1310,1139547611231748312),(1312,2031745),(1313,539802914745270831757384581259),(1314,990912328639307915),(1316,1134992872366907451),(1317,563001634830286877),(1318,8486340029205837258813),(1319,13208413754460270542886),(1321,128650578813027),(1322,133056611278947),(1323,1080959577744744497),(1324,16644964481),(1327,3481969),(1328,13651396827605965365330),(1329,623996742129952822722942402616),(1330,1116994424628682904),(1331,11806492703664302841873),(1332,3449203),(1333,986391133134454928),(1334,1139547611231699154),(1335,4612208486566060326968),(1336,8486484158686758821927),(1338,102816753819802),(1339,98967926169768),(1340,8633918497494601515146),(1341,17833685210871661313736710),(1342,1918659564040838266886),(1343,32340684347767820887670790),(1345,1693419988129865753),(1346,138555109056627),(1347,11142315338119445266446),(1348,9150639008432972570679),(1349,1974318),(1350,1139531664957087853),(1352,1135028616293875868),(1353,1116976274834137143),(1354,83571004350519),(1357,13208332681418425950255),(1358,1892430),(1359,1711436585663037469),(1360,11806461178466844139537),(1362,1089992620221554834),(1363,9335146996416430424203),(1364,9335142492817742848157),(1368,9187460452737296728210),(1369,105561236906039),(1370,1139531116342493384),(1371,1117027414004408500),(1372,139102986346675),(1374,9335174031210683580598),(1375,139100838338653),(1376,9335169527061367455956),(1377,11585073225236054728730),(1379,7505115550093248009750285254524978),(1380,1103514963975757970),(1382,73148645725928042867335277),(1384,8634058074443668545626),(1385,11437445227251558137903),(1386,131955220938833),(1387,186372858675272),(1388,9298086821201158496334),(1389,1139544860908855483),(1390,13577871088677286715472),(1391,136355885326525),(1392,1080943079768596527),(1393,14020088508102268911676),(1395,972895730905194646),(1396,1094495120404332698),(1397,13577366650333239574576),(1398,118211594215559),(1399,995413729243398294),(1400,1049465171377447046),(1401,936862535503896711),(1402,972895728220422279),(1403,70125667395848190443806784),(1404,118211594494102),(1405,120410617782426),(1406,963872585039945786),(1407,1135043461982617789),(1408,134704738697353),(1409,968389382498336903),(1410,1094495120403939478),(1412,1116998273120706712),(1413,121510196502728),(1414,1035947225669755014),(1415,8634112159971199967296),(1417,136903694680169),(1418,136903694032953),(1419,783705505234690097),(1421,69955552220664109067963232467118645286),(1422,1094477526070509718),(1423,1094477526070542490),(1424,869297544030929050),(1425,1085497268139327537),(1427,13355929156955920621615),(1428,100616656593031),(1429,1121530462131003561),(1430,16913006721),(1431,133605831188693),(1432,9335174031210079281335),(1433,1121530462063894697),(1434,136905573990569),(1435,8154384215269987958920),(1437,851278746333962378),(1438,1094498968359362743),(1440,70375053164632),(1441,4722789871818260496410),(1442,38689795678261536532955184),(1443,68725584314442),(1444,1441220604597829661),(1445,1099011915244781735),(1446,13356005721448725102666),(1447,4722762847470978908182),(1448,134702725243050),(1450,102815746965565),(1451,76171477315281164759933111),(1454,8966176068551893532811),(1455,193522167308361),(1459,27918336094),(1460,4722789854223926640666),(1461,4612231017210527318076),(1462,102816485187731),(1463,576529478089113629),(1465,34156139369259239916372048),(1466,1085473625149415596),(1467,132504104632497),(1468,8966176068551625236614),(1469,4722789853673566847002),(1470,4722789852024635015190),(1471,118761685926023),(1472,1139547611231748280),(1473,8486475169637500305608),(1474,8486470663288825380953),(1475,193521630543951),(1476,109413756493959),(1477,12322906976431257542726),(1478,13577312604387052888111),(1480,8486331036855090659496),(1481,79170139185167),(1482,75264487744112722557165768),(1483,13208413754460270772294),(1485,1094498966614499475),(1486,1121529913046130869),(1487,37783212016548400826384464),(1489,113259361722383),(1490,1121530463808970968),(1491,62128581705807),(1492,1139547611231781084),(1493,75264598406563314047271062),(1494,972895731106103367),(1495,119305602318428),(1496,1080992019110371495),(1497,623997044361407791257462669479),(1498,1058466873409683661),(1499,896342341883292443312474710090),(1500,9298276039463033012434),(1501,1121530461929537689),(1502,986403780672577675),(1504,869297544366366874),(1505,102816753819818),(1506,6936818041062713122950),(1507,1040450275608510671),(1509,1121515618656845980),(1510,101167352135815),(1512,1695846),(1513,133605831123122),(1514,9335151511563212128460),(1515,1842040971433844776),(1516,544987236320862256),(1517,119861331779735),(1519,195164521971718),(1520,69290938346567771454956415572857290778),(1521,134156726722611),(1523,1139540462862344379),(1524,76473487157030168680571050),(1525,1139531665762771132),(1527,120960976576539),(1528,626472622245376595656147402902),(1530,1040449725516660871),(1532,1925166),(1533,136902151184556),(1534,576512433712496696),(1536,995415378779332754),(1537,79169199677487),(1538,1666466560019808338),(1539,127557845844088),(1540,85222285721734),(1541,37783101318056363772248104),(1542,13577366650333239771215),(1543,76473745650166570851860680),(1544,9335174027361318961352),(1547,1139543762806513837),(1549,118211594018951),(1550,9335151508261589835914),(1551,6775131975356348764950071230414920),(1552,139103053611165),(1553,13429788193594314154028),(1554,139104597278893),(1556,114852675792886373922201692),(1557,118761685827667),(1558,8929206035155875692742),(1559,222664862629960),(1560,576522881019379791),(1561,1139544311555875029),(1562,972895730301067417),(1564,12322848430735546228806),(1565,127555697582167),(1566,1012735900909727103666564030482),(1567,6937420966373282454330931436748870),(1568,6899911046515666395271),(1569,6775141880085588885621298107613254),(1572,61147003124512628533347499552801423432),(1573,9298280542513239957673),(1574,1630361895557636173),(1575,198465338834984),(1576,106114953125934),(1578,1445725855439093848),(1580,114852565094406983399596124),(1581,1058466873409495179),(1584,1139516821147566234),(1585,986391685037965469),(1586,12987084357369613451293),(1587,1089975025887764626),(1588,8929066404872709161106),(1589,1396214294534086678),(1590,1139544311555645621),(1591,1855553419583356976),(1592,846779546028187787),(1593,1058449279075721355),(1594,118207768879242),(1595,5132066197919072479645585781776598),(1600,13577348635934797389872),(1601,1666466566462398514),(1603,9335169527061703000269),(1604,599233709255209296722970951818),(1605,9187347846252058771629),(1606,1094477526137757862),(1607,1139514622124392616),(1608,12987377106740635902046),(1609,55497418992198156086805039802011418694),(1610,1121502422705299632),(1611,1139544862318362829),(1613,136901546647641),(1615,1121528814004502732),(1616,136903762043084),(1618,136903761952921),(1619,9298280542513911234761),(1620,1585335795895197713),(1621,136901614207129),(1622,914332989407846546),(1623,11806492736650255753272),(1624,1094495670428213395),(1626,626472924366146514227314466984),(1627,1139539913106481325),(1628,1139547609687875765),(1629,8929070911221921120426),(1630,11806425149669825175577),(1632,819738705199775883),(1633,4722888963654916227154),(1636,138553096110173),(1637,136901614297260),(1639,1121523315305275561),(1640,8486484121854260568154),(1641,134156727500975),(1643,8966176069101918019757),(1644,1094498968963309715),(1645,9335174031210750632136),(1646,8892393620597372199057),(1648,130306826453197),(1649,9335174031209609765079),(1650,1441220608355999797),(1651,36574175471425633317494801),(1652,1094478076094898330),(1653,1121529911972421813),(1654,76473745663680668939780273),(1655,1058466323519676623),(1656,9187568552321285021865),(1657,51683221241921),(1658,9335174029561080512725),(1659,134704336044232),(1660,16913465473),(1661,113809252556943),(1662,1139544861915488429),(1663,4169450601101067157521),(1664,986399382491603098),(1665,13651153627726985224245),(1666,76473708738656327737770163),(1669,139101174472872),(1670,995415378108162204),(1671,1842034374364004401),(1672,623997044361407791257462661287),(1674,63140926257734053179022696360545189960),(1675,8966176086144348250251),(1676,1094493471136735379),(1677,1121529913046376658),(1678,7140032177226632345236223594332254),(1679,1666430276136091730),(1680,1085495068377850032),(1681,13208332681419164295238),(1682,1089990971155439762),(1683,1121523315305160857),(1684,9335151511563211866289),(1686,626472622208523650349258932396),(1687,38690090848692412147572792),(1689,76171514204247570341306537),(1690,12618090910408166268950),(1691,963876435344416913),(1692,8965964399367460831366),(1693,9335174003719671251113),(1694,8154375214670621786268),(1696,9335174027911947329752),(1697,1139547609419415733),(1698,1121523865128444088),(1699,9335174031760506552529),(1700,1139544311153000629),(1701,139104932995265),(1702,4722776353871411855374),(1703,1121523315305357481),(1704,76473745663672971553079447),(1705,106115490054193),(1706,1135041812513890484),(1708,1630397080600928354),(1710,103916131229862),(1711,104575551798932480008347677),(1712,972895730904776839),(1713,32038674276311596202786826),(1716,136347831197721),(1717,114852675792881974466011165),(1718,1116992769119141913),(1719,1085497266528452713),(1721,1747432393037717551),(1722,11806492703664504217625),(1723,1819489987075645487),(1724,102816485294234),(1725,986394433816969373),(1726,133605831155925),(1727,1925222),(1728,981904030141407378),(1729,1094478076094881962),(1730,73450730012249808406995078),(1731,1121529913046163637),(1732,869298644482097320),(1733,103366643761299),(1735,1695790),(1736,968374537145409671),(1740,126457662332999),(1741,1974499),(1742,1139547611231781052),(1743,8486321992267675230262),(1744,9335151511563211866284),(1745,626471413208682846405227020459),(1746,1139513522210095274),(1748,7969961829223346929810),(1749,96217066512527),(1750,6494042137350181625991),(1751,1139540462124204220),(1752,9187577558973266985127),(1753,1058466873409249419),(1754,128106997809320),(1755,1925198),(1756,111225640025577860217970735),(1757,1139531114798727325),(1758,1139516821147680944),(1759,179773641162792),(1760,6174736449),(1761,423374102792110105),(1764,1121523865061171383),(1765,136349643120727),(1766,136353804386393),(1767,10201538649),(1768,134704335896755),(1769,1049465171041706152),(1770,1103483076057931942),(1772,869298094524981415),(1773,8597218685024632193230),(1774,1139516820946280621),(1775,8929061902373466046630),(1779,1044952773643403353),(1780,918845935957803149),(1781,594281947880267333963476230187),(1782,106114953126033),(1783,175926223011896),(1784,12322888959833657434129),(1785,74960522101592658407694488),(1787,9298276039463032750258),(1788,73146875099735434166681735),(1789,102265051635847),(1790,120406858768467),(1792,13208386729564038815782),(1793,74960522106096258035064984),(1794,1139516820879220912),(1795,1117012018358452376),(1796,869297544769151130),(1798,1094478076094881946),(1799,1135024762164027481),(1800,9298194954321929101383),(1802,101167351849095),(1807,9150639029324163661929),(1810,13355924648408021327914),(1811,819740354534367366),(1812,121506437988496),(1813,846779546229514387),(1814,846779545692528779),(1816,9187564022332975931565),(1817,8486484144393913065499),(1818,968375087236792473),(1820,1139543211641249949),(1821,12953198620),(1824,842273747646120104),(1825,869297544769167533),(1826,1135041812513841332),(1827,9298249016208954138736),(1828,1121502422705234089),(1829,8043694750228364476572),(1831,113643749955257346237980728),(1833,1099011914909573335),(1834,1094495120471548039),(1835,4612194984015327518780),(1836,990912328102273181),(1837,1058466323049701515),(1838,6899906535768945041562),(1839,7121285486199533084817),(1840,842270998262898835),(1841,1121523863517585497),(1842,1094477526137757831),(1843,6899911046515666509959),(1846,1094498966681591986),(1848,8154424767462272884882),(1849,5132063722038993922395282962063532),(1850,842273747645841542),(1851,1139547609755197624),(1852,136903225057464),(1853,7674777890850203615367),(1854,9298262511619103187123),(1855,118209782145048),(1856,626472622208523650349258932401),(1857,131951059410991),(1858,120410617364555),(1860,8523238036351483216022),(1861,7121285486749288890539),(1863,1139543209829400749),(1866,12953559227),(1869,1892458),(1870,9298280542513306992820),(1872,11437499272096421175318),(1875,1094495120404078731),(1876,846779546028318867),(1877,8486430115490425069607),(1878,66526762467408),(1879,1139544861982597307),(1880,76473745654669618575777965),(1881,66526762434640),(1882,85768014356507),(1883,9150620988537844391975),(1885,11806492730053185994799),(1886,824242854582960266),(1887,11437247068317056942099),(1888,1121502422369714342),(1891,109412398870107956040917039),(1893,1099011913835569335),(1894,972895731106341011),(1895,124806113878154),(1896,37783101309054662545375249),(1897,38689795615202894204452902),(1898,222659493994568),(1899,1441218405574606873),(1902,747805852612901954708832616486),(1903,224308761436232),(1904,297140974715081595626671513649),(1905,828762947891437703),(1906,6863017558368784269427),(1907,842259452384067718),(1908,139100906021032),(1910,1914089222441812010),(1912,1121530463808970936),(1915,15053083660431359901748),(1916,8966135553199758000274),(1919,1121529912375124149),(1920,68727060275217),(1921,34155253821948813988233265),(1922,1837535174393954376),(1924,921139219441970303187357696050),(1925,1139547611231649980),(1926,38689869402176441069002778),(1927,13872496542763753201720),(1929,576512435457490973),(1930,4612194976866689835055),(1931,891425031574052344718489354278),(1932,111225898334040836727963696),(1933,108211921663782136115421222),(1934,61479310120983581885907971940762877992),(1935,950361788171845811),(1936,1139544311153205436),(1937,1089998668676251814),(1940,824242854582894726),(1941,9335174031207529119901),(1942,9335174029561348661427),(1944,508958439301939247),(1945,38689869460746878073782314),(1946,7261399777570449922909246547361830),(1948,5132051341127000919071551087108270),(1949,16913219677),(1950,1135043460169924701),(1953,6899906535768945041547),(1954,134154512908402),(1956,76169411027718040785748122),(1957,19646963250823611354791942),(1959,995398884292706461),(1960,121508585685149),(1961,9298262516566905512115),(1962,4722789856972504424465),(1963,9298239962828331688015),(1964,9187577548526832779416),(1966,1139547609419391129),(1969,1121524414548639913),(1970,9335174031209408135340),(1972,9335137985368885264541),(1973,101717107900569),(1975,1139543211641364653),(1976,792356585258722914493996171311),(1978,1058448728246075526),(1981,134702188167317),(1982,792357796324418884869007278127),(1983,981870491076804751),(1984,15089729419808250069021),(1985,139104933027954),(1990,132504976441422),(1992,6491118844266153752437046743785486),(1993,1121528813870317752),(1997,120409073868934),(1998,4612104892779514535976),(1999,119859250946183),(2000,8707655931444491026493),(2002,421970740470230873575832562115997887414300),(2003,1094492919233421465),(2004,4464621024277013389359),(2005,623997043402050974995499638963),(2006,8855491110951476633678),(2007,9150512902143969075257),(2009,1139540462795194525),(2011,1135035763588415581),(2012,9003105606937009922230),(2013,1824007880823758854),(2014,936862535504150543),(2015,9298276039463033053394),(2018,108203104088588605979025455),(2021,2064513),(2026,9335151511563211907253),(2028,15975961310911032246286),(2029,1094498966950027442),(2030,16913399937),(2031,8855491099955487432747),(2032,1080963428250927248),(2033,8855364976073895190575),(2035,106115422945456),(2042,8855473044873370263623),(2043,1117005967486820430),(2047,1139547609419407541),(2048,1135043455740772441),(2051,1135043456009175133),(2052,1135020366264770638),(2054,4746623651983399795855580090941575),(2055,871584749913088801013112750172),(2056,1135024764043100249),(2057,74962256181087484129296476),(2062,128107668955304),(2063,626472924476808980763803721880),(2064,316950131222090942203143372888),(2066,8965959893569615552647),(2074,9298212957725321977899),(2077,38690090848697360352739384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e439e85e51211 0x17960208a3b0a7a 0x13a407f80b10ce5 0x1cf415a88b88e7b) (w 0x18b42ca859f08f2 0x28ec186853d1682 0x165439e42b58082 0x11e427484af01ba)) (q (w 0x25fc4f3900f0b3e 0x158429e8041061a 0x179451d83110abe 0xe3468642b5856a) (w 0x22ac22a88b48bcb 0x104514862b1093 0xad451d853d10f3 0x220e4248a28856b))) (q (q (w 0x13f445e89ad0c9d 0x44422a8ba70b76 0x21ac44f889b112e 0x1f3c40387c71abe) (w 0x446020898112fe 0x13b21bcc22306f1 0x276c51885ab01ee 0x1b7c24e814b05ee)) (q (w 0xad434586bd0eae 0x52a435c30d0622 0x19bc24e89db05ee 0x1d5c43585951706) (w 0xc4415a85e50d16 0x12743cf486b861a 0x27542ca8ddb0cde 0xc344358c210b9a)))) (q (q (q (w 0xad434586bd0eae 0x18ac389479f8622 0x21ae319868b0bca 0x228637e870111fd) (w 0x21ac61085d110f2 0x1a2c35e853d0f3e 0x13aa15ac311056a 0x10444147778eee)) (q (w 0x21ae52080208f3f 0x1c5c45981b30631 0x10475a85250f92 0x19b41298479115e) (w 0x228c31685950cde 0x213218cc53d0c62 0x19b218cc31914b2 0x18ec2ca8cd30ea6))) (q (q (w 0x12be25785948ea7 0x1f261c7838d0cda 0x14f4426ca410b3d 0xc4461087c908f2) (w 0x69432b43198632 0x16c439e41a588ce 0x21323e4c4e71706 0x14f43e4884d88f2)) (q (w 0xad23e4c5e5061a 0x1f2602087c910d6 0x14f442684af0e79 0x1f242b08691061a) (w 0x195a18cc3190622 0x21ac18c44af847e 0x44218cc041056a 0x159420688af14b2))))) (q (q (q (q (w 0x18cc5c18479097a 0x1b1c29e862b0bca 0x44618883190bc2 0x22e445a8b971161) (w 0x162402088450fce 0xc34273873d072a 0xc64319862b14b2 0x13f419d85a48e7b)) (q (w 0x4345d385bb02ca 0x22e445a88b1114a 0x1f1c3f385230a4a 0x2964455897f108a) (w 0x1cf423c88af0082 0x18ac1c983c30c66 0x14f408885610abe 0xc4418c86371146))) (q (q (w 0x843158a58821b 0x10415a8319021a 0xe4c25e84e6821b 0x165421685cd0b56) (w 0x5646858cfd1b3a 0x1af459a878d05f6 0xad4086868b0eae 0x23d2086c311061a)) (q (w 0x1045d741119b82 0xc6639b837e856b 0x20fa19dc621095d 0x2f2c257c10d1482) (w 0x1a0418b473d821a 0x6cc3ed87cf0e2e 0x1044508580862f 0x16bc5f185248d03)))) (q (q (q (w 0x1f0c3ed87171d6a 0x4822d7c0410f9e 0x1f3c18b88990216 0x1042c041218082) (w 0x226c08583e6862f 0x48418b86fd121e 0x16546a8817a8243 0x3f543a9863b05e2)) (q (w 0x484451868b1a96 0xc3429e873d1a96 0x130c40c832f09e2 0x43425783110d16) (w 0x14341888c21115e 0x1a02090c10d095e 0x1a2c278862b0b5e 0x21242bf417b865e))) (q (q (w 0x13c40bd8d4b0b5e 0x5ee020832f0d16 0x2fc1d1847b0259 0x20043cc872d1886) (w 0x1c9c0ef86150ffe 0x28d452f85b9117a 0x1f3c3ea8b810e56 0x2e1c0c283010fb6)) (q (w 0xd94494815908aa 0x249439e8d4b19fa 0x5ec484887b112a 0x159440c840d065e) (w 0x130c363853d0c66 0x12bc28883110d16 0x10409085e1021a 0x434257850d1842)))))) (q (q (q (q (q (w 0x104507410d8622 0x253437d89048243 0x1045fe412d9472 0x1fdc33a8bb682f7) (w 0xfac5b385130fb2 0xf9e08688a68623 0x11ee58e8af51059 0xc42257c0411e61)) (q (w 0x167429343118082 0x22d418888aa8a4f 0x27cc75d459d9166 0x21840b288548b5f) (w 0x1a0613988c68c2b 0x34e2395cecd1b51 0x3fdc088472d98e2 0x11403c80008e7b))) (q (q (w 0x1f0c21e85230aea 0x115c2c187cf146a 0x22cc428804107d6 0xc9a03cc8ab0003) (w 0x123a340c3290d02 0x22e42cf803909fa 0x114c5a08b670f8a 0xe6020875b08a2)) (q (w 0x2c72247c4791759 0x3b9a3a9c17d01c2 0x1e364d98ce900b6 0x1045a084f10b81) (w 0x18b4328853d165a 0x1e665ed8baa8b83 0x4ac29e8fcb00f1 0x17042b3810d028a)))) (q (q (q (w 0x24bc379874680f3 0x14f42e080791212 0x1cb203cc0410ace 0x22aa2e0cc711dce) (w 0x133c09686590072 0x1c743fe40398a7a 0x23cc4768835025b 0x271a38ec8e311d6)) (q (w 0x1cb61928329022e 0x199c36183051b51 0x5644b381cf144e 0x22182c4e919d6) (w 0xc140e189c71c56 0x16ac5bf878d0e5a 0x18ec2c4871d09ce 0x14f408680790ace))) (q (q (w 0x315465e43058072 0x23d448788d110ee 0x32f443f45ab8082 0x389447e88d91276) (w 0x1f6c3e789690fea 0x45c19481a90b02 0x13c42c48b2d0012 0x44c411472d8082)) (q (w 0x1e3445185ab0e5a 0x14442788b2d0a7a 0x22cc41a88b48227 0x16043e787f51176) (w 0x44c3a988a30b56 0x2cb418284f10a22 0xe431d85890e3a 0x14f408680790ace))))) (q (q (q (q (w 0x19ac7a741138082 0x159c2c4871d0226 0x44e29e810d00f2 0x36a4395800714f1) (w 0x332c0bb82ba860b 0x4f4089417784ee 0x181c3eb41138ace 0x23cc47088ed1146)) (q (w 0x2b8a2d5c8e311d6 0x1d4c3c645af8b5e 0x1cb633483068e3b 0x70c0ac8d271b52) (w 0x208c1938329138e 0x1c9a3a3cd8713fa 0x1d1c2d547c38446 0x1cb419347478a7a))) (q (q (w 0x2dfc1dc80db026e 0x1c7429e85ab0e8e 0xee609e853d0b56 0x16ae29e8b2d0569) (w 0x1c7613b87991679 0x18ec08985ab0771 0x1e42b3810d0072 0x18ec3eb88c48073)) (q (w 0x23e449389290c0e 0x14f401c8909125e 0xc44476403980f2 0x149c47188eb11e6) (w 0xc160a183048227 0x19ac18284c31009 0x219a182c355064e 0x2ee423c88ab0286)))) (q (q (q (w 0x149c29e8305165e 0x44c1aa878d13fa 0x43403c86510c76 0xc162b380390a7a) (w 0x38241dcc1430611 0xc9c0e7827302a6 0xc1aa81370652 0x14f408681130ea6)) (q (w 0x1e401c85670c76 0x1d644974113860a 0x14f429381131212 0x4dc340411380f2) (w 0x33fa182c3551c92 0x216c3d98fe309e2 0x10448a8fad121e 0x51400045ab828a))) (q (q (w 0x16ac7ee812b0a7a 0x618288a30a7a 0xe408988af114e 0xe603c8567021a) (w 0x11e4293853d0b3d 0xe42ca8b2f1772 0x14f4188411380f2 0x23b437888e311d6)) (q (w 0xe24482430591e6 0x345408843118ed2 0x260450d880701d2 0x3eb4487890b16ce) (w 0x4460208311122a 0xe265c186690e25 0x1041888c31128d 0x444188859d0a4f))))))) (q (q (q (q (q (q (w 0x16545978563081a 0x1e401c81130d46 0xc14000853d0cb2 0x44c03c8567021a) (w 0xe631b8001915e 0x2c6a03cc62b0001 0x1df44da4111859e 0x130c5c141138222)) (q (w 0x2941544305897a 0x10442280a593e2 0x21c46b68cf28623 0xc4602087370622) (w 0x23ec467851f15a5 0x10442289f10622 0xd642ff8df68623 0x2ee21acc327065a))) (q (q (w 0x149419284790bfe 0x14f41ac81030272 0x3ea445a43598082 0x21144f882a91d6e) (w 0x4ec080451f8082 0x31d4018851f058a 0x72c0e28b7902b2 0x94c5c1866b0c06)) (q (w 0x34bc499403184e6 0x228c15488d31d6e 0x251228fc04109e2 0x147c7d782cf174e) (w 0x21144f8803109e2 0x14f445182530622 0x2e1c46d40318082 0xc41ac431191a2)))) (q (q (q (w 0x279c1888b670f8a 0x14f41828cf912fe 0x10450640318082 0x108401888a88623) (w 0x159c1828563085a 0x4319865107ce 0x404a018c03900f2 0x14f40a180398082)) (q (w 0x159c018807919f2 0x12f42648eca8063 0x9dc7a8856680f3 0x23b2018c3e70062) (w 0x238c29e862b170e 0x408689810f9e 0x3b4a1acc041165a 0x147e020890f1d56))) (q (q (w 0x22a428f896b0a4d 0x19d433286030352 0x2e0c389838908f2 0x236a28fc041165a) (w 0x147a292c93302ca 0x228c596853d056a 0x2e0c33287128a3f 0xc4315851e8a4f)) (q (w 0xd6431b8421085a 0x194431983050ac6 0x30c447643598002 0x238c47986f30c56) (w 0x104000810d0a7a 0x18ac1c48f4e8a3f 0x3f742f3438986aa 0x147c315838909e2))))) (q (q (q (q (w 0xc42b3853d06b2 0xd6600086330ca2 0x34640708f750c05 0x2c7a1c4c47b0a4e) (w 0x1c742ff89b30272 0x10b432885670712 0x158c31586370842 0xc4319835900f2)) (q (w 0x645783e70002 0x2112018c0411d59 0x32c63541398082 0x1bb457786730eca) (w 0x10429e87d908f2 0xe260208bd886b3 0x1e7a28fc72b0ce5 0x14f431685279476))) (q (q (w 0x85c6b781108ac7 0x242c7558bd9108a 0x28ec47a891311a2 0x11e45c2459d8082) (w 0x22cc02087d91682 0x18c4451859d115e 0x109c29e85e51476 0x16546198565085a)) (q (w 0x264a2b1c0010ac6 0x149a2cec50109fa 0x44a293c53d0ac6 0x242c2dd88d11d56) (w 0x44e4898faf121e 0x22c40b285bb0221 0x22e416789b50efa 0x18dc451885f116a)))) (q (q (q (w 0x22a429386330c56 0xb3c4f44111914a 0x236c2dd87c28a4f 0x18b4487456391ae) (w 0x167e02089131f52 0x24ec3ec82b51855 0x16ae16789e91252 0x16ac328cc311289)) (q (w 0x28ec29e859f0c5a 0x40888c210762 0x167e020863b1146 0x237431680ef11b5) (w 0x18ec451859f11a2 0xdea077c0411476 0x8643bc87651f4a 0x2f644c086ed043a))) (q (q (w 0x1044898faf1d56 0x22cc1ac88ae8b3f 0x451d8561059e 0x91c32b45ab8b2a) (w 0x21a43368ddb0db2 0x1ab423c844f09e2 0xfac3ec8a291682 0x167c2d5892d127e)) (q (w 0x43429e86311146 0x44451d812b0d8e 0x4077859518da 0x1702086c04107ce) (w 0x44c39e88c10766 0x14f4809459f9476 0x24ea2d5c0411476 0xb3c293892906b2)))))) (q (q (q (q (q (w 0x228c32885950a7a 0x167c2d583b30b82 0x28ec2b0853d021a 0x4441f383611842) (w 0x229402080ef0002 0x14f429388b481df 0x18cc08988b90ac6 0x3bc31586371146)) (q (w 0x3be4548a3b0a7a 0x22086c9e70b01 0x170c19381c70246 0x4461ab849d0cd2) (w 0x146c4c880fd1b79 0x31b440c81111706 0xd5c31d87e9060a 0x3f600083e701de))) (q (q (w 0xd5c6d08d291be5 0x10b45bb81a48223 0x18fc6368565084e 0x41ab8595060a) (w 0x18b452c879e8227 0x3bc29e80fd0226 0x212c2e140fd87ce 0x179407e41a586ae)) (q (w 0x170c3338eae81fb 0x2d0a1acc5ff0be6 0x19a40d245278082 0x4343a741a5893a) (w 0x85c1218ba3040a 0x13c428d82f91b7a 0x7140ac81a51706 0x10b421086030352)))) (q (q (q (w 0x179452c85651032 0x228c1ac8c6d1866 0x3f431986370c56 0x3bc1f383570a7a) (w 0x16da07ec0410002 0x1cac07183dd15da 0xc9c333866917e2 0xd5c08881371046)) (q (w 0x30840a1862d0762 0x1654426851e821b 0x13c452085e6834b 0xf9c07e810d034a) (w 0x43629e800101de 0x19b201cca590071 0x4dc0a28a05012a 0x18ac1ac88a314b2))) (q (q (w 0x50c08686330c6e 0xf9c077835701fa 0x4bc45940958002 0x3f60ce8cec81df) (w 0xc14086cc8f1031 0x404a868b07ce 0x12f4086412f8bca 0x2cd417e812f0dbe)) (q (w 0xf9c0a585110eae 0x43600080950d16 0x12f43bb812301c5 0x362c2f288190e26) (w 0xbec181823718c2 0x10b46508757166a 0x4346a583571d5e 0x404a868b07ce))))) (q (q (q (q (w 0xc1c07b89d4821b 0x1af42e68f2b0b2a 0x4be34583611942 0x56413981370655) (w 0x4bc55e861d0bf2 0x308434585611666 0x8dc41e412f86c2 0x3cac599812f05f6)) (q (w 0x157c1b0847f1842 0x254345810d0ac2 0x26ca04ac00107ce 0x204456f8ce91076) (w 0x26ca086cd9b0266 0x52a097cce900b6 0x2d2c0ac8c8d05e6 0x4bc36e835b06be))) (q (q (w 0x9dc00087530012 0x220d2c09507ce 0x20446c88adf025e 0x9dc0d285950c7e) (w 0x43604a83e7021a 0x4cc1b785b10891 0x1c158849d01aa 0x35604a810d000a)) (q (w 0xe4c0e783b31611 0x26cc0978d911cca 0x3542b083610f1a 0x41f3827700f2) (w 0x38404440d5812a 0x10442f851b08f6 0x4ce1af8cd6821b 0x3e9c71a82f302b1)))) (q (q (q (w 0x17943198637021a 0x18ac099807904ee 0x2541f380d50002 0xd8409b8ce880f3) (w 0x404a83e700f2 0x18c42f2811280f3 0xf9c0108a590c5a 0x4dc0208079012a)) (q (w 0xd5c04a8277064e 0x356000807907ce 0x72431586331e71 0xf9c06a82770b86) (w 0x1e604a800100f2 0xd6c1af817702b1 0x12743a98009025e 0xaf206ac68b1d96))) (q (q (w 0x4cc665875717b6 0x9dc76580d50b2a 0x1e41f3868b1662 0x20aa000c001012a) (w 0x10426b40798082 0x3560208584812b 0x160a086c0410a45 0x1042bf41138082)) (q (w 0x69602084da82ef 0x1362158c04109b9 0x10429442fd8082 0xd6602089c4860b) (w 0x10fa1b7c0410879 0x10422043b18082 0x10f60208a4a87cf 0x25e221fc0410ad1)))))))) (q (q (q (q (q (q (q (w 0x1045be44418082 0x11fe0208b7288f7 0x1bb226bc0411329 0x1045b344d98082) (w 0x121e020848689b7 0x307a26ec0411885 0x10461e451b8082 0x148e0208b7a8a3f)) (q (w 0x30e2294c041187d 0x10464945638082 0x15fe0208cfe8ad3 0x1d8a2c0c0411311) (w 0x10414645838082 0x161602089e4851b 0x330a2cfc0411331 0x1044bd45ab8082))) (q (q (w 0x17060208ce68b63 0x26722ffc0411b85 0x10464846518082 0x19ae02088428ccb) (w 0x1db2356c04116d5 0x10476846df8082 0x1c760208eb28ddb 0x211a38ac0410e29)) (q (w 0x10478a472d8082 0x1cf60208be08e6f 0x3cca3a3c0411e25 0x1044b9474f8082) (w 0x1d660208a108ea7 0x2da23b1c04113dd 0x1040ee47698082 0x1db60208fa883bb)))) (q (q (q (w 0x40823bbc0411e19 0x1040cd477d8082 0x1e36020903a8337 0x144a3ccc04114c5) (w 0x1042b845138082 0x1ece0208c648ae3 0x260a3e4c0411a39 0x1045b747fd8082)) (q (w 0x860208020900b 0xd2191c0410645 0x1047aa40358082 0x22602080889057) (w 0x34ba3e5c0410f95 0x1044d3483b8082 0x1b2602086c8907b 0x692020c04104cd))) (q (q (w 0xfd445242678f7a 0x20fe14d8f6487eb 0x223c47083410f81 0x259a421c90511fa) (w 0x399c072815906a2 0x33c472082bd1d82 0x32ea422c2f11c62 0x211e6de835705f6)) (q (w 0x3c5a425cbfb1b79 0x6fc425484d82b6 0x6fc0fb4847908e 0x13fc28187909097) (w 0xbac6ea86c089ff 0x44c20e864c90bf 0x219e22d87cf100e 0x33da435c0e11ac1))))) (q (q (q (q (w 0x21c636286c10ba2 0x1b61ae806d1095 0x71c08f80770429 0x212e4ea85dc80ef) (w 0x39243cc11b1cb9 0x80a441c003000e 0x6442e348958312 0x5be44a816e9143)) (q (w 0x22564b487511f21 0x31a462ca1b09b5 0x4fc263829701f6 0x1c194832700a2) (w 0xf7c01f4051822e 0x231e0d9852287bf 0x115406a8a370761 0x10637d80409193))) (q (q (w 0xc5a37dc34b1d75 0x88c21f48d38a0a 0x34f42cb48e58a8a 0x246e13a8e6091df) (w 0x247e13a83211911 0x24ae08e80b30811 0xb0415e81791ce9 0x24d633b8904925f)) (q (w 0x3be41b9813d0a6d 0x33a413b859502ce 0x113431a886c82cf 0x3544671875690db) (w 0x149e24285269293 0x22e24abcd591975 0x2f0c65d495f8176 0x25ae1af832892c7)))) (q (q (q (w 0xb624b9c25f11d9 0x16524bcc1cf00be 0x376c35e45a98b52 0x12824bfcba512f7) (w 0x195a250c6950f6e 0x25e40e647b79a82 0x260623a8c6e92f3 0x14ea4c1c1570175)) (q (w 0x113c3ad49858806 0x1ed4197817a930f 0x3ffc0ac86c1058a 0x20ac42d49898e9a) (w 0x8740af8752932b 0x2c9c2f884130d0e 0x266626d87f70366 0x26644cec6311181))) (q (q (w 0x162c32f82591333 0x4e4534862b121a 0x9660ea86410d8e 0x1edc12986b71721) (w 0x29a412087490cbe 0x162c415813910b6 0x1884373862b121a 0x238c1af86311182)) (q (w 0x1a54345891104b2 0x56448589890cea 0x370212cc74d1ffe 0x1884373853d09fe) (w 0x75416a82db0e1e 0x10343a68fff02b2 0x1b142e886950726 0x23d44c48259058a)))))) (q (q (q (q (q (w 0x1ede31789ed0c5a 0x1edc1af899911c5 0xb54315890d0b16 0x242c32086c704b2) (w 0x2624345891103aa 0x3ffc0ac89ed11ea 0x966316862f0e9a 0x1ede32f8a690271)) (q (w 0x162c3188b9104a6 0x21dc17b862b121a 0x19d43a6890b04b2 0x23d44c4868b1222) (w 0x96631789ed0c5a 0x32c26a84eb120d 0xb142d0847b072a 0x1f9c35e86c10b72))) (q (q (w 0x198c33a84790272 0x29a4485825f0cbe 0x18b412c88d10272 0x255a26ac9ed0c5e) (w 0x482275c6050db6 0xfb42e9841f1646 0xcbc1af81590a66 0x136c3fb84eb0dce)) (q (w 0x1a5c26a88e30bc2 0x27b433a85ab08f2 0x18bc48888f504b2 0xe54755859e883f) (w 0x242c3188c2d1182 0x242424289071222 0x19d42d58695083e 0x964488862d13da)))) (q (q (q (w 0x1247a5441f8c5e 0x17c4101859f0022 0x23040d48eab0e0a 0x107c36e86311976) (w 0x1a5c32f826104ae 0x4e4534890b0cea 0x121c50084db0fee 0x96447a88d113da)) (q (w 0x244426a88e30c5a 0x3aac4ce441f8c5e 0x107c35e85b90b46 0x96409c87e71216) (w 0x107e4f6862f0c5a 0x2e43da835f04f9 0x19b43378f5d1956 0x9643ab868b060e))) (q (q (w 0x24442c5841e84b3 0x242c2f0859504b2 0x18bc7c6862d0c5e 0x9f64c088a884b3) (w 0x176a183ca5f090d 0x3ebc47a441f8342 0x260452f89c289ab 0x151c39e44eb890e)) (q (w 0x1cf63de82b08bb7 0x1752460c8c50da5 0x25c426d495793da 0x26263d4848692e3) (w 0xc5a38cc719090d 0xb144f449998a86 0x22bc31288b2933b 0x222445588a7116a))))) (q (q (q (q (w 0x1a3e17d868e8c4b 0x23024cfc7fb090d 0x1d5a460c6070de2 0x150c5c349a7994a) (w 0x303c67786c0935b 0x15541c8838f0d2a 0x2e605c827e936f 0xc424dcc45f0225)) (q (w 0x27c13443118dfe 0x9a614382689383 0x117c4dc87ad0c99 0x270e72481588f5b) (w 0x224c49185510955 0x20560ab88148957 0x224e1ad8b510dc5 0x135a491c2a71e2d))) (q (q (w 0x35547c949c585a6 0xfac38c49d19de2 0x19cc0568e708e33 0x1d2432b49d5864e) (w 0x14b405b84a293b7 0xfec72c49e5897a 0x366c7ed883293d3 0x27be13981570c56)) (q (w 0x207236bc8c50dad 0x207610382091bd6 0x1e42462c40f07e5 0x23224f9c4f309ea) (w 0x27ec26d48c98dfa 0x35450b8d3493ef 0x15443ad49f989f2 0x99c2ea4a058de6)))) (q (q (q (w 0xcdc36b4267873e 0x283633b866a8daf 0x283e2998cad0a69 0x1f9c2788b130b41) (w 0xe7c2c5813904ce 0x285e4f684da9423 0x23824cfc99f0be1 0x9f2478c8f1059e)) (q (w 0xd2c45d427d93da 0x28b612f85229453 0x812101c2230405 0x177251bc7511d06) (w 0x12b42484a3987ba 0x1a12248c1a50562 0xcdc36b86d30972 0x2e32342c475106e))) (q (q (w 0x272c20446d38efe 0x9fa3bfc007023a 0xc9c4d581cf1916 0x1b4c75d49cb8652) (w 0x28ee2ae8e588da7 0x3ca251fc0330201 0x2d47bf4a4781b2 0x110622a84409497)) (q (w 0x294629b8a910a75 0xf861f08dd30131 0x13c43c3880d1155 0x174c45a86370b72) (w 0x6847f34a5b9d3a 0x23a52ecdc90566 0xd4c0f18e5f1c5a 0x254e0ac89531c86))))))) (q (q (q (q (q (q (w 0xacc00e826b14ba 0x74135895294bb 0x15463049538566 0x34ec72f8965011e) (w 0x23c6998fe6811f 0x9dc00e89530566 0x22ec31e8a5a811f 0x23c11a8dbd12cb)) (q (w 0x9ac13b8a5d12a6 0xacc4b2408f8566 0xa224a9c27704d6 0x22bc45988ab07d6) (w 0x39146808ddb0f0e 0x22ec03485b90bae 0x9ac3d78e9d0d82 0x15402c801d0566))) (q (q (w 0x18dc0458631011e 0x22a2034c15304ee 0x254c03442898242 0xf747d540698c76) (w 0x9dc74e85dd071e 0x18c415985dd84d6 0x1eda034c0690c76 0x115439647b78b16)) (q (w 0x259637e88b492a7 0xe6a52dc8a30336 0x22ca1cdca17102e 0x22dc45688b11422) (w 0x21944834a1193da 0x2424488890d1216 0x272c72f8a6a9223 0x9d413b83571b7a)))) (q (q (q (w 0x3d4c7ac49cb84d6 0x22d460688ba94bb 0x1b02531c8b31156 0x12ee72284a50976) (w 0x1e9c7ee819b0295 0x9dc13a826b0976 0x39d406c80e114ba 0x284445547a78566)) (q (w 0x18b4315884514bb 0x32c13b87a70c5e 0xacc73a80d901c2 0x29ae554814a8f4f) (w 0x14dc56485f50dc1 0x180429d45f58a6a 0x3d6436e84a50652 0x165a2fac5f51cee))) (q (q (w 0x14be7ac86d90a5e 0x14bc3738c770dc9 0x14be2fa831d0642 0x1e9c29789cb14d5) (w 0x364159827504ee 0x14be73a81f901c2 0x1ee42f38dfd05f9 0x88c57545f58272)) (q (w 0x18f448f82148c03 0x9ac13b86371322 0xacc70a82b71146 0x1b862978e7501c2) (w 0x18f43d3c63b14b9 0x18dc07080cb04ee 0x39d429786e11146 0x27e447b452f8566))))) (q (q (q (q (w 0x88c48088f910ea 0x379c17085b90c9e 0x22da170c9ed01aa 0x1b0433a86e18736) (w 0xe341c8851910eb 0xb84227844d0816 0x297c50889110c5e 0x279c09c8a69090e)) (q (w 0xb8247bc9ed0baa 0x23dc31586351092 0x121c2ea8a5f13ce 0x27e445642e193da) (w 0x212445788b710de 0x27b4170862d0c72 0x384012852f01b2 0x32c1598e751c2a))) (q (q (w 0x3eda170c25304ee 0xc6c37390110b0a 0x193c3028217042a 0x14f46f385b90c92) (w 0x244422a8b870f96 0x175452f8a6913ce 0x18ec45a84870272 0x228c31b86310c7a)) (q (w 0xadc12989ed05c2 0x38406c82b31c2a 0xb8613b852f1cea 0x14be4c88e8b0429) (w 0x38413b884514b5 0x3854170852f01b2 0x9ac15982b71cea 0x151c3c38b9e85c3)))) (q (q (q (w 0x22bc45a88bb1112 0x22ec3c3864a8a8f 0x10946f44845916a 0x2640f381ce91ef) (w 0x247e183864e9223 0x32841cc8c2f02a1 0x19fc23c815f09ce 0x297445583bf0962)) (q (w 0x197c33185a10b46 0x265c3158a550c5e 0x228c50b8487102e 0x7544de863113da) (w 0x17442e988b102b2 0x3a744e888bb0b72 0xc065826b04a6 0x9dc45b82b305c2))) (q (q (w 0x19d42cb839a8733 0x8bc31686e300ba 0x54c310835f0386 0x22dc1cc8d4b0176) (w 0xe66170827704a6 0xe6e6508ca501c9 0x39f21dfc1071131 0x4823e9cf530fa6)) (q (w 0x138459549cb94ae 0x2ef41178a130dba 0x1ebc02c80690a6e 0x166170811f0006) (w 0x1afc1cd89d705dd 0x7ac0ac81a10d8a 0x47c3d7805900ee 0xc135827504ee)))))) (q (q (q (q (q (w 0x1f2a02cc2b305c2 0x48447a407793da 0x68436284f100ee 0x22d419781eb02b2) (w 0xacc29789ed0732 0x71c10a821704d6 0x22aa03bc2b705c2 0x68436284f10f96)) (q (w 0xad45c146dd93da 0x1b9c29e87bb0bca 0x1b740ac85dd03de 0x27b403b8bc518e2) (w 0x9ac297863b042a 0x22d41598003056e 0x9dc02c82e1038e 0x11543a340778732))) (q (q (w 0xd844558889115e 0x23c03489ed0f5e 0xb84001807700aa 0x39402c8399116a) (w 0x16613a82e10006 0x228a03bc4bf094d 0x14bc451405980b2 0xacc15b826b011e)) (q (w 0x32c13b87a68dbb 0x18dc02c80dd0566 0x177202cc6dd1146 0x1a431d82150342) (w 0xacc13582771d3a 0xb840e38399056e 0x1b76667863e80d3 0xe6c028c56100a1)))) (q (q (q (w 0x31cc08b822f0dba 0x72c2cb47a78006 0x206435a8f230c7e 0xe442ac8421085a) (w 0x186c791863e8f5f 0x1ebc37286e70d6a 0xef6001839b077a 0x9ac31186dd02b1)) (q (w 0x1b761cc805903f2 0x7bc2e68c8b0dc1 0x94c36e86270726 0x1b1436086950cea) (w 0x1640fc87a7077a 0x9d415b82e10732 0x56236ec2b304ee 0x1b7465b861b1ec6))) (q (q (w 0x1b0434a86c50dce 0x7e413587a7077a 0xadc170839900b2 0x1b76159827704ea) (w 0x1b823d7c1cb11dd 0x1b1466781a11b7a 0x22d23ddc6c10cea 0x85c45587278e4e)) (q (w 0x13c3dd815903ee 0x1b142dc82530652 0x1b0436c87af0a7a 0x1e9c36e82b7077a) (w 0xacc1cc805903f2 0x9dc170827504d6 0x2e8c51b84d8809f 0x36f41c98b3713da))))) (q (q (q (q (w 0x8bc0d085d7034e 0x13c0d480570642 0x1b0436286950dba 0x9d413b87a7077a) (w 0x7e415982e1056e 0x2ef2027c39900b2 0xad436043bd89c2 0xacc29e8f531fba)) (q (w 0x31a15ac04f0732 0x4fc36080fb098e 0x3ee13582750fa6 0x1640fc85cf0c7d) (w 0x9ac1598e9d0732 0x151a263c277009e 0xe0c0a545479092 0x33244558727042e))) (q (q (w 0x16e406e8329023e 0x33243cf46d98386 0x3a7436c84bb05ce 0x1ac07d44bb9fba) (w 0x131c0ac84bb022e 0x9ac13a8277056a 0x13c159839905c2 0x13c440688b480d7)) (q (w 0x18a41c887f91156 0x18cc2ee81530bae 0xca402e85970c0a 0x3a742dc806b0396) (w 0xb841358277009e 0x2412027c3990566 0xb62035c9470446 0x8bc7a18567077a)))) (q (q (q (w 0x10b42cb863f0b9e 0x1b0435f839b0842 0x391207dc00313ae 0xe6c66786c1045e) (w 0xbbc62d85350c7e 0x1dc36041cb8006 0x19d42a342b59a4a 0x3ec0e586c50b72)) (q (w 0x7e4027831d0636 0x9ac170839900b2 0xacc360827704ea 0x6847f3837285b3) (w 0xb6431985dd02a6 0x1b141358399009e 0xffc2cb42d98566 0x333c2eb863f0726))) (q (q (w 0xb6411786950db6 0x7e41cc82e104ee 0x13c18e831b00b2 0xb6615986c50d82) (w 0x22a2177c4af1169 0xef645a88ab0f86 0xc6c07d81cb1992 0x1640fc804f063a)) (q (w 0x16e413a82e10732 0x9ac15982771d3a 0x22ba1ffc04f1d2a 0x22d4454888911ca) (w 0xb6427883ff06ae 0xc6c07d81cb065e 0x1640fc804f063a 0x9ac15982e10732))))))))) (q (q (q (q (q (q (q (q (w 0xef216cc27704ea 0xd8474e85b91e76 0x9ac0e582d906aa 0x13c18d831d01f6) (w 0xb841cc805903f2 0x13e13b82750566 0xa2202ccf3b0eb5 0x177207dc08310a6)) (q (w 0x3a541c181a10c72 0x13c1cc82771d3a 0x1b120e5c26b0566 0x1b9c07c85e51b6a) (w 0x3d0c223811f0292 0xd5c6de822f14ee 0xe6c0288148845f 0x54c0d08dc9117e))) (q (q (w 0xd5c6de8003045e 0x14bc0e58dbd1cbe 0xadc1358275011e 0xacc027839905c2) (w 0x18d4129887480a3 0x9dc15980510c72 0x138c1e0408f809e 0x11342148dae8397)) (q (w 0xe6c1c683f90396 0x13c0018639011e 0x1132047c27505c2 0xfe40e580610856) (w 0x21d4001839b071a 0xc6c18e86350c72 0x13c0288253011e 0x9dc13a82b305c2)))) (q (q (q (w 0x228c19780fa811f 0x15402b808b0652 0x13c1cc82e1011e 0x211202ac05113da) (w 0x23e4298475100e 0x16e44f682e10106 0x228c13582b31d3a 0x13c31a827700a2)) (q (w 0x3ee1cc805500d2 0xc1cd84650aed 0x21d20e5c0dd10ea 0xc0e580e501f2) (w 0x17740d081a7011e 0x27b4170827504a6 0x9ac1598e9d0b72 0x18d413b80511146))) (q (q (w 0xe6402a8069009e 0x13e027863901f6 0x21fc44382231e31 0x214c4c040519102) (w 0xbd42e98e9c80ab 0xb047448d1080d3 0x9dc0ac82f500d2 0x179a034c04f04d6)) (q (w 0x66c451408f89f2 0x72e4b3800881f7 0x377a03cc6f900f1 0x23f2117c19501fa) (w 0x192403582230c0e 0x22d213ac9ed0c9e 0xec2144c969136a 0xf3445042b788b2))))) (q (q (q (q (w 0x65c53a815885b3 0xd5657982c085c3 0x22aa1ccc05f02cd 0x259407d83b18c7a) (w 0x2e0480e8756877b 0x3f521fcc6390c26 0x37740ac83ff8d2e 0x3b0225dc63705e2)) (q (w 0x9bc77f868f1762 0x22ac31783bc898f 0x138e02782c0877b 0x2297c2f11d82) (w 0x1b9c67489d50a5a 0x2f4c59e835f0c42 0x1d244ca454784ee 0x26cc0f48a770cae))) (q (q (w 0xef447a88a313da 0x19bc35b82c517a6 0x27bc6cd85471bee 0x18c413b81531722) (w 0x29ba2b3c62f0c5a 0x159c197835d2012 0x2e441628547122a 0x23d4318862d02a6)) (q (w 0x19bc33a83bd0c5e 0x241a2a3c2771b36 0x13846f38f9b0bea 0x174c3a680cb17b6) (w 0xb144898e65057a 0x11d43bc837b1dae 0x18ac419832f13da 0x18c44f7854702b2)))) (q (q (q (w 0x3b413b8d9b167a 0x159e31783bd11ea 0x3be408f8399163d 0xbcc5948e350012) (w 0x151c0ac856710ee 0x18bc6cd89ef0502 0xef431586310c5a 0x9458e428184ee)) (q (w 0x7c8124027804e 0x246c0f28966803f 0x151e27d8a068733 0xb8658f81e505c1) (w 0x22bc44485db1175 0xdec45445678ef6 0x2cf22b3c9ed0ace 0x246c05983991d9e))) (q (q (w 0xb846744399800e 0xb8613b82bd0586 0x2b43f485b31059 0x141cc82c305c2) (w 0x36dc2ca439984ee 0x9dc16185b30aef 0xa3627c828c8b2f 0x11344d4885304f9)) (q (w 0x14c4301863f0b67 0x45435c84ed1df2 0xe6418f835f03e6 0x2cf45e982e1058a) (w 0x5f400f80271146 0x65c337829d02b2 0x45613b82c3057a 0xb1477c85310b65)))))) (q (q (q (q (q (w 0x9c13b8b3d17a6 0x158409145b3803e 0xc2c6fb89bb0dce 0x16cc43584990d72) (w 0x26cc66b82370c7e 0x9c0be8159022a 0xb0c0cb82e10732 0xaf4337829d167a)) (q (w 0x20b208ac8a304ee 0xa041de8115153a 0x22b208ac3b10b2e 0x22a4444886f051a) (w 0x11344d488531176 0x7c07081230a62 0x2cf413b8bd3004e 0x47c2b341978b2a))) (q (q (w 0xb1417b81970012 0x228c2ca8b9116ae 0x22ac31e86350c72 0x40c0a9832f0732) (w 0xd7c13b835d1e92 0x60a146c3bd02ae 0xa7c6ae8cd31696 0x2cc4044418382aa)) (q (w 0x27b408b83730aee 0x60c140828d077a 0xe64004811504ee 0x323417a8088822f) (w 0x214c454868302b6 0x394272844d1352 0x3740b3435d93da 0x2cf45e9815906ba)))) (q (q (q (w 0x71c2ca88a30c7e 0x2402b805f16ba 0xef408b8b1f0352 0x454146832f0732) (w 0x2a7413b81830502 0x1efc17e892080af 0x37344548289140e 0x11e433a815905ea)) (q (w 0x18e42ca8b3d0cde 0xef445188ab0c6a 0x45e73282c504ee 0x19d417a85471225) (w 0x49c0ac8877120e 0x45c0fc863d19a6 0x36407082c50536 0xcbc14680571cca))) (q (q (w 0x32c1408277077a 0x27543734057822a 0x3b3c6fb85f717a6 0x5540a982f51066) (w 0x45e4d9812f04ee 0x2c241858ecf1cd9 0x165408d8ef8824f 0xe6413b8639032e)) (q (w 0x367445580e101b2 0xbac0ac8cd703d2 0xec44518117024e 0x72c73280d901c2) (w 0x15c674812f1366 0xef413b8281022a 0x45614484d880af 0xb144f688a90c5e))))) (q (q (q (q (w 0x4564f68114822f 0x240208bc3bd022d 0x27b447e88fb0f6e 0xbdc6528a3e824f) (w 0x60e0ab8be882cf 0x25f20cbc559190d 0xfdc226428189ee 0xa6e27b8316851b)) (q (w 0xaea185c4f701a9 0x276c431435d89c6 0xec611182211276 0x138e1c784930af1) (w 0x3640ba82f30571 0x5d417a835c8573 0x264016814a8a8f 0x72e09781ca8ac3))) (q (q (w 0x1bac24c85b50b29 0x15de1118fde8acf 0x318a2cbc9b51145 0x352c12c45b386c2) (w 0x16d631889ee84b3 0x9b22edc6f30f65 0x1441c426d85d2 0x17d637a8cae8bbb)) (q (w 0x26e2301c6ff1d75 0x1bcc4cc46138dfa 0xd637c80348c53 0xeca173ca4505cd) (w 0x1bfc37d43b3871a 0x1a3e37e88668d07 0x16ba35bc0071255 0x1c0436945af8de2)))) (q (q (q (w 0x144e37885128da7 0x1e0a36cc6f31009 0x1bdc41e46db8dfe 0x1bc6380883a8dbb) (w 0x12821d8c2170761 0x27b41be44a18d6a 0x1a8c01a437d86ea 0x1bde37b878c806b)) (q (w 0x1b5a377c6ef1419 0xbac65a46d78dea 0x1bee37e87ca8deb 0x12820b3c0d902cd) (w 0x144472a44a18d16 0x1c064f386ba8dff 0x1c9e0b285bb12c1 0xc9c56d89e50ce1))) (q (q (w 0x13dc03c467186ae 0x4a608f812880f3 0x3672064c1310191 0x3ba41c986e5085a) (w 0x4c634585cf0b9a 0x288a3a6cab31149 0xcfc0d1477b94ca 0x22e437c80208347)) (q (w 0xcfe1b28d488043 0x22d44588d99149d 0x8ba3c1c8ad1172 0x8be0aa802105e2) (w 0x10ea3c6c1711145 0x8417885cf1702 0x1462117c22f0877 0xb0407c83dd1292))))))) (q (q (q (q (q (q (w 0x16543ab8b811afa 0x56421d860d02e2 0x841788ddd0c6e 0x322c6c48c948877) (w 0x10ec52d45cf8042 0x841788e051b7a 0x8bc25d80208877 0x8be4b280fb0876)) (q (w 0xbc41ae820f14b5 0x83e11780210876 0x1afa117c63714b5 0x183414c885f1472) (w 0x18ec10782f10d3e 0x842978ec114b6 0x26440e88c948877 0x14bc1788e15045e))) (q (q (w 0x296c31d843b098e 0xb0405880090042 0x74601082f11d82 0x2401082f11735) (w 0x18ec2ca81d102f2 0xa7c6ec422f94b6 0x18ec1178bb31b62 0xbc410781d114b6)) (q (w 0x74652d86370042 0x172a117cdd11b61 0x10ee2c09011140a 0x16142c085b91cc5) (w 0x259402c44bb8042 0x36cc45944c7841e 0x281425d853d1112 0x22d445d84c70eb6)))) (q (q (q (w 0x2b540e8820f12ca 0x173a1dec3bd0866 0xd7452d81710472 0x12ee1de802105e2) (w 0x268c28c89a11485 0xf7c04c83d912aa 0x84403383e11b92 0xa7c34f81590d1a)) (q (w 0xc1078db102e2 0x32540e880810976 0xbc411c8147028a 0xdc2033c3bd0042) (w 0x19c6ae82150382 0x8e40408c95028a 0xef40e8820f0042 0x19e4b280fb0976))) (q (q (w 0x19e033863b14b5 0x840338d4b1175 0x84379819a8043 0x352010c0671516) (w 0x249a033c77113ce 0x1f044a0886306ce 0x8842a1843e8103 0x204479885711ce)) (q (w 0x366404a406780ce 0x1c1cd88708103 0x290446988b8812b 0x5c601088a481f7) (w 0x22ea0cdcab902b1 0x70643788af1ad2 0xf608081470079 0x5220e8c103006d))))) (q (q (q (q (w 0x27ac454420f9bda 0xa7e45788a71176 0x19ca178c54702b1 0x1d6a1b3c49d04f6) (w 0x3740a7437188ae 0xe6e3a688b8829f 0x25121dec8f11199 0xf6646d88ff059e)) (q (w 0xf7e4588e4f1171 0xc1c3738add0705 0x24cc4ae86fa860f 0xb4c2e043e19216) (w 0x22e443788b510a2 0x251221fc8b1114a 0x25a47be44bb8df6 0x3c2c0f98ba8898f))) (q (q (w 0x14be16785f483e7 0x8b645a822d10a1 0xa7e14f85c19152 0x11022e5ca410b01) (w 0xd2c479444185a6 0x5322e7ca49111a 0x2a9429d460d8106 0x100c15f46738a6e)) (q (w 0x11341ca85a4857f 0x26c40b280750c8e 0x243a34fc44f0e0a 0x115447a47719fea) (w 0x302429a479f91fe 0x12645bf840709d2 0x3240b344079342 0x254420885688193)))) (q (q (q (w 0x2dc05a89e08f4f 0x3542298ede8f5f 0xb7c45c47b3862e 0xb1471a87b790de) (w 0x30e1e580c28f77 0x13c427b8e551159 0xfd427d82668f87 0x482133c86f115a)) (q (w 0x18dc45947cb845a 0x99c45c47d39146 0x1d8c42d47f994b2 0x1d8a402c85510c2) (w 0x22da406c07b044a 0xfac1b7482d9b3a 0xe7c2c58b969073 0x11c630384709077))) (q (q (w 0x23d241ec68b1669 0x1da2422c891066a 0x1f2c45447698366 0xe3c34e8bd48f97) (w 0x27b43e5469d871a 0xdec30183d88f97 0x29644e2485b93da 0x24ec432893290bf)) (q (w 0x218e48e89431252 0x2492433c2230c99 0x24b449389171076 0x149c519897090e3) (w 0x12ec4894485890a 0x149e57480008977 0x329a43ac0051b09 0x6ac383488d8cb2)))))) (q (q (q (q (q (w 0x6ae16382cb1ae6 0x6c60d8807d0e09 0x17aa45fc0d11d7d 0x168a207c40f0832) (w 0x22d2469c1910312 0x239644488bb1e02 0x20fe785883f0ead 0x142e24a850b09d1)) (q (w 0x1b022afc55f1e41 0x1bcc33548ef9f72 0x23ac2c588e88cd7 0x23c66cf88d88de7) (w 0x22b445c84f70b01 0x22d427b877c9203 0x22b4480898d1172 0x240613f865914b2))) (q (q (w 0xf9a483c1b31361 0x126460d49178f56 0x20fe0f9883e9237 0x389402583a30ec1) (w 0x103c1e2848b0902 0x1f642c5857507ce 0x1fec3d483eb1072 0xf162ea87c7090e)) (q (w 0x360a1f3c3511c19 0x3f469d448186a2 0x3d6207ec48102b2 0x3b8a3b0c68b134e) (w 0x13dc38e47d985ee 0x248622b8580923b 0xfca495c0211151 0x2f620981e1017a)))) (q (q (q (w 0x162c0b78347112d 0x1240c480bd0bda 0x13643a882050ea6 0x2f614584870ff6) (w 0xfcc4308415012d 0x1e84469818f118a 0x198c244870d14fe 0x17a40da832504a6)) (q (w 0x121c4cb80bd0352 0x260414584db102e 0x25e45b8121065e 0x29fc19284891a3d) (w 0x162c3a788d30352 0x136c40b8487132e 0x260414588b1017b 0x22b445b8121065e))) (q (q (w 0x147408d88ad012e 0x5bc05e88b6812f 0x6a40e781d5115a 0x484145832f0652) (w 0x1d4445182a51302 0xf9401089ed09b2 0x27b415280970ce6 0x18e44ab871b0016)) (q (w 0x84495863d1146 0x228c601843300ae 0x18d4459892b0c7a 0x15c1258ab4812f) (w 0x1c720b7ca130866 0x2f520c4c9450ae6 0x165a0c7c46b08ca 0x40401482c502f2))))) (q (q (q (q (w 0x16046e680d9005a 0x63c26284cd0312 0x13644b4844f010e 0x303c4d4802113da) (w 0x18d423584651426 0x110c0b7418f88d2 0x11a42358635031e 0xbdc803416f88ca)) (q (w 0x36401684f70202 0x3964260843b0956 0x1d6c23a88370a66 0x17544f380d509e2) (w 0x26a4222802113da 0x5bc405844f08d6 0x18d401089ed089e 0x228c16284c682df))) (q (q (w 0x18f431782c109b2 0xb401789d30032 0x24420c7c02113da 0x274c1ae424b9356) (w 0x39741258117005e 0x10cc2a3863d1146 0x641604117810e 0xca4125802f13a6)) (q (w 0x26d425782c5065e 0x228c53c8253158e 0x13644b480870c7a 0x27b431c84db102e) (w 0x2d5425740198042 0x62017c8a30496 0x15c4958141022e 0x18d408d862f0866)))) (q (q (q (w 0x66495809702de 0x45e49c834b112d 0x25041408acd1b71 0x201c25580bd127e) (w 0x2f623a88371052 0x252c140c55108f9 0xd521f9c93d113a 0x45a20ac44d004a)) (q (w 0x2e2205ec28b017a 0x3640a54117858a 0x402221c0210582 0x2f541c984cd156e) (w 0x323c69e44658d3a 0x92c135814b08ca 0x5d4011801b1722 0x15c00180210886))) (q (q (w 0x10541fb86390866 0x92e043862f0c7a 0xe4c0a585150201 0x6c6d889b71ef6) (w 0x151c1ae8b910046 0x15c0108aa90496 0xfdc31c86350866 0xb1420a862f0c7a)) (q (w 0x25c043892b02de 0x2f2011c003000a 0xbc25783f3063a 0xaf46888253158e) (w 0x63c0a580d90052 0x20dc40b80230032 0x18bc23a84db1146 0x10541f281170c7a)))))))) (q (q (q (q (q (q (w 0x2c01089ed058a 0x18e421980570c6a 0x25c043892b02de 0x228a005c003000a) (w 0x24ac005863d0512 0x18bc01089ed09b2 0xe341ed900c8017 0x2a141ef40198006)) (q (w 0x844f680548047 0x1566c782c51256 0x25e20a801d06a9 0x22c445788651165) (w 0x136c40b88ad017b 0x2c31c802113da 0x45e2198057116e 0x15408b82531799))) (q (q (w 0x24da02ac62f0c6a 0x15a08bc9190616 0x12e4176416f8866 0x2604358894303b6) (w 0xb7c359896f1dae 0x11d441484d912d2 0x22e42c085e7082e 0x63e01089ed1256)) (q (w 0x36e4378845d0d9d 0x2214440853f095e 0x179c20b818f10f6 0x11d4403892b0b02) (w 0x3734005802113da 0x21f416f86f0831f 0x37340c789371266 0x18bc0b788a31256)))) (q (q (q (w 0xdfc1628c4082df 0x13644b4892b042e 0x63e0b7802113da 0x25c0c781e31c95) (w 0xdfc09082c5065e 0x13644b4892b042e 0x50401089ed0016 0x25a0c7c16f00aa)) (q (w 0xca2125c8f71ed6 0x26412581f103ce 0x2c0a08123031e 0x5bc02a8087005a) (w 0x247c1458792805b 0x88c25789b50dba 0x279c15281170312 0x27b426c896912ae))) (q (q (w 0x78443341178042 0x113c0c48117095e 0x18bc23a8807005a 0x844f6816f01da) (w 0x18f431c88a31256 0x102c4368bea805b 0x218c4d4844d005e 0x36c440b835f0d2a)) (q (w 0x18d431784db1a22 0xc495802113da 0x2c5c48055010e 0xd74733801b1cca) (w 0xb42a38b9104a6 0x6e01081148017 0x2c162862f1256 0x2e31e86391146))))) (q (q (q (q (w 0x239a016c6191175 0x1582017c02d05c6 0x85c57080870282 0x40d4291402f805e) (w 0x15ac09d816680ab 0xcbc03341158726 0x1b1429981f709e2 0x93c213842b0852)) (q (w 0x39e44d483931b6a 0x844f6844f088a 0x18d40e9862f1146 0x8401740678006) (w 0xfdc451800b1256 0x36d436284f1084a 0x1a340338097071a 0xa641fc81591766))) (q (q (w 0x5f43178db11ba2 0x5d406c82bd04a6 0x18f4495800b0fb2 0x45429a402f85ee) (w 0xbc1c9840b0192 0x2ecc3468067012e 0x374414c83f902b2 0x18bc15e8db104a6)) (q (w 0x1f640be81750c6a 0x1449580d905ee 0xbe31e800b0006 0x40c453833700a9) (w 0x23ac111848c80cf 0x25e4fb831511da 0x19c04b805511e5 0x13e46e040558206)))) (q (q (q (w 0x14f423a880700a2 0x641fc80550a6a 0x16e46da8dd10532 0x844f686c50d82) (w 0x228c00588ad1256 0x3854017862f0c6a 0x18e431e8b9104a6 0x12bc36f88ec8033)) (q (w 0x374429a810300ce 0xf7473d86bf0816 0x14612980031cf2 0x15628c8db51a89) (w 0x179c29e838d00a1 0xf7435f829907f2 0x2e4400c84f100aa 0x24ac01089ed1c2a))) (q (q (w 0x18d431e88a30016 0x66017862f0c72 0x88c03585f511d9 0x27b426c898112d2) (w 0xb1400d88a280a3 0x18bc31e892b0032 0x6e111802c8033 0x6c7ef8583128d)) (q (w 0x544074878e805b 0x370430385490692 0x88c257868f05aa 0x21cc47988eb15fa) (w 0x201c01688ed11d2 0x94c80f805108ea 0x5d417a82bb1bbe 0x165400c8155030a)))))) (q (q (q (q (q (w 0x27b431a86390c5e 0x228c005892b0042 0x22ea00cc02f0c7a 0xbe453802d8bea) (w 0x37e2028c2c50db5 0x18bc4c74055800a 0x13c401089ed0b02 0xe4a033c01910d6)) (q (w 0x14342c0844f051a 0xedc3ce812509e2 0x844f6886b01c2 0x1ae00c8067010e) (w 0xdfc1bd82171f41 0x239c31488f2810f 0x3e7c09f832f0f82 0x279c18b8cc91f6e))) (q (q (w 0x21c3bc87810ed6 0x2c2c211825303e6 0x26a403881810cde 0x16540e981591942) (w 0x1ae424c80c70c6a 0x1e7402b84f10a1a 0x6443580e11606 0xbdc17582f500d6)) (q (w 0x140018433058a 0x7e431c802113da 0x8bc15e406780ce 0x18e40708b030582) (w 0x1b9a00cc0190c5e 0x3284311835f0ab2 0x3840928e671a22 0x39941ae8b9110d6)))) (q (q (q (w 0x18bc31c800b0a8e 0x228c0fc80670032 0xf8a00cc92b0c7a 0xb82019c3af0066) (w 0x2cf477c80b70166 0x2864276406784ee 0x1d6c32286d680d7 0x13ac38e40718c32)) (q (w 0x4bc2e740978446 0x3efc5bf40b7865e 0x22ec2c288b4818f 0x22d43cb88a88193) (w 0xae015873a822b 0x45e68788250d09 0x2f02092c4f70bb5 0x3ac432b413b8236))) (q (q (w 0xb6c4c0413f8c42 0x1ca40614167843a 0x175436c8a0502f6 0x1aac3f840c38aa2) (w 0x1bc20b7c191079e 0x10644d741758a0a 0x62616982ac8303 0x1020c7c4551409)) (q (w 0xa3c0bd41d38a7a 0x79e6878bd71182 0xf2c27e82911325 0xdec3fe86af03b6) (w 0x11d43bc813912da 0xb7c27d804083e3 0x8be365865e83ef 0x198a125c10b111d))))) (q (q (w 0x1c0c3c4825b0906 0x185c34387ff1002 0x440ef818d0c86 0x8243a983c90092) (w 0x265c26c87511c02 0x104c26d8817090e 0x442127c58b133e 0x126450541118042)) (q (w 0x19dc460425b916e 0xa364c48b8a8513 0x1c2215dc58b1069 0x22da16dc53f0a82) (w 0x1bac45b42df957a 0x28b45f7897085c7 0x2ed84be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(5,963884132261617799),(9,10847144907794660253719),(12,136903090692231),(13,1134969232866893871),(15,1094477526070321287),(16,1581239),(17,931007081019862647212843343928),(19,1094484123408851079),(21,82209907568657337927475207),(22,1441290423586218040),(23,1441290431706439736),(24,8120926288),(25,70125667467950870095929479),(26,126456119214201),(27,12766200854575686836250),(28,1117024662808887388),(29,109412029908202684592807978),(30,4381495708741934918596408827347078),(32,9335043359741414219832),(39,1121499123834839191),(40,6825804271210400849968),(41,1135012669683376192),(42,8929061901823173116039),(43,133603213631566),(44,138553095880784),(49,1950085030084952078),(51,8966135553199758074039),(52,9298280512273448853676),(53,69521204589650608743833750),(54,71333523232276441975726225),(55,9187577560622870315190),(56,4722929494951648043067),(59,1103514964244193426),(60,544999332760969272),(64,12618608887587232473170),(67,792352958149339777471309422648),(68,9150666050926625734784),(70,113811198722191),(71,70374918905881),(72,7342742365850772844723108072390698),(73,986403230916870298),(74,616566985130195992902158606470),(75,4722911480552333254703),(78,139104395862189),(81,6368958884011645846577117779017768),(82,15533194368767754649647),(84,13577871061738244931632),(86,133605830647955),(87,34759827421229969580310534),(91,76171292577585963893006397),(92,1089987120515678387),(93,139104932995244),(94,111834272426527463511351346),(96,1139544862318485692),(97,38690238206453525394989082),(99,76171477315281166639186055),(100,1135039054674198608),(106,193522637144144),(115,117659959230615),(116,1657386792527913033),(119,128657490829387),(120,981890282352779328),(125,193530690240537),(126,5132066197314535751313687005462698),(127,8966135548799832473746),(131,13651113095330943262770),(134,1558296054712647754),(135,76473561092630749182853276),(136,626472622282310626644432740504),(137,193522637176912),(138,72542633289610837612781585),(139,21270183530899178409064774434367635505),(144,70373106745392),(145,119857237680263),(146,1585335796432035869),(147,73148646198845036336513074),(148,986391134678147211),(150,199568944496719),(151,1094478076094898315),(152,76473745663676820716421307),(153,9335147005211651268781),(156,3440768),(157,986394433817034909),(159,626472924402940925382088851629),(167,968379485283082384),(168,222104838832168),(176,13208413748962376736809),(179,576496489585778713),(181,16322417233370934451429382),(182,1139531116342124698),(183,4132543599405718667321),(184,1581110),(185,788223404620783751),(186,544997681681334297),(187,193520221225040),(189,70373106745400),(191,616564265785070719723181252782),(192,37480722275687667310362664),(193,9335142475223409205418),(196,11437526291493953937430),(199,68727060684829),(203,9335169527061702992077),(204,5132053817007227000730447018033308),(205,1139531664017686696),(209,114852675792886373519155245),(210,1540279456911376406),(213,960732746783178471124440047654),(215,4237642504136466491769222900821201007961079848),(216,38689426612764127604891659),(219,13355924648406880313355),(221,32038452888361113923944458),(224,138555109884056),(229,8965964399369407094918),(232,12766200854579914702939),(233,9334597487985141751864),(238,35738087718941),(243,1012673642373863717014589546536),(248,2596448042191980901121382808952872),(249,1139547611231649965),(251,9335043359741347110937),(257,11142342363015744405542),(261,11142887365099632590862),(263,869293696008552600),(276,11806492703664235683857),(278,131951059542065),(279,111830250518345513156714546),(283,130304208887976),(291,132503232192657),(293,7084252335878412132379),(295,21270163236108662985882585866734747686),(296,5050894460773731803735194545209366),(298,11585118260682304167978),(300,1139547611097399374),(301,777500097263769103972054827067),(305,33798608172834084745915700856586253414964740284426),(307,64684246648843011349078095),(308,34456636623030742931537938),(310,100617461899411),(314,7464550728467797665528642026471471),(318,12885360688),(320,14020088508102268690461),(324,4612231017211802509372),(326,4722848418062922276934),(330,9335146978823103701131),(333,1585337445699518551),(335,76171182054767302957727824),(336,134700644655253),(344,1540278906820018198),(346,9187568539678109270162),(347,12322933991431280402446),(348,824256599686324359),(349,896306371617738378730550288463),(351,986402131270672523),(364,36271648864106050285371436),(365,213311497658440),(367,9335174026812032729202),(368,1094477526070411414),(369,1017933926738837618),(370,36269877760486248263516184),(371,1053963273782313099),(374,544759810697080185555228483626),(375,131945757900847),(376,9187320822455069933703),(380,106115288629401),(382,1540279456911474710),(383,1139531116141191322),(386,1558295504352788506),(387,626464157919771214049058889808),(392,62126769504303),(395,193522637176920),(396,96723215973969597569703984),(401,9150233641035598856240),(413,9335137996364538454189),(414,14314948153214964662301),(415,1139544311153041589),(423,37478951172067865624117276),(428,15200662114419358572592),(430,1121499123901980838),(433,12322934004626561294350),(435,1094498968694907027),(439,1504246261309063182),(440,70374918840337),(444,96718788444595699669467183),(446,175926223011888),(452,66524816007216),(453,220457719136328),(459,576508586361430038),(460,133603213631635),(461,136352328237113),(464,8929210537655454359691),(468,113806366138407),(472,584378429263391017159820189743),(473,118210990121095),(474,1040450275608486038),(476,74960522092585459421347997),(478,9150449853955188408377),(479,916146356987535491015058538524),(482,316947410622438424082054242318),(488,1094495120404390089),(489,9150553451042148909206),(490,1094502817254269129),(492,9150666030035837517881),(495,113648177664733993184927800),(496,9150666050928169386086),(499,1094480824873951386),(502,8634067138824709456076),(506,117659959230487),(510,9187577558972327649480),(511,9335174029561348759733),(512,1859630),(515,8966176086696251818199),(516,8634062630277010899082),(519,1630361895557537869),(525,14832836800),(527,1117024664621465777),(536,623997044361407791259945992392),(541,9298122869241979863120),(542,68723839205405),(543,9150666050926558773392),(544,4464621029225755238425),(547,8855504605810728960144),(548,8486470663288824971398),(549,869292046204240024),(560,93696215596106098189680687),(561,132505379938511),(563,74962293209714411527602344),(568,13577366650333239771216),(569,131955422773392),(570,3383424),(571,131955691233424),(573,576491542320398358),(575,4169450606598894059600),(576,1094480824873951402),(578,465521976776258930930501771351),(579,3473536),(583,972895727079022663),(584,846853145309220564801958363154),(592,5132066197918740406717715165331656),(599,62126769537071),(602,7627107077052457967525339045756980),(603,76472638732920062094139546),(605,1117024662808625240),(618,9150512907648506642489),(619,576527280542253112),(620,3539072),(621,3408000),(622,827043686533867342118183862342),(625,1139531116678127770),(639,224306345377817),(643,36271058496239748084465688),(645,1094492921246458006),(649,563013732679901276),(651,136354006221005),(653,827042477460455760500823244872),(655,123624987840968476690931730),(657,576493191252230170),(658,8855473083357954695207),(659,8966113033551817031834),(660,846853145309220565352855535686),(661,69291121041790809157195973726378098714),(663,11806479223652350386231),(668,990912328102002771),(675,1121499123834757255),(677,224306613780509),(681,37480131907821365445066780),(683,121510733349021),(687,1139544310683238557),(689,1504253408134668358),(691,73450877604221746274427030),(692,6774587278111916776881606179225670),(694,1116992771736477756),(695,871585959134056323021737558103),(696,1504245711217238030),(697,1117024663345430617),(698,12765628834750780792858),(699,72544183090809514660061227),(700,1139531116342476954),(702,1121529912375025817),(703,508966137426739217),(704,8590655568),(705,562985691509047338),(707,37783101309053563637989424),(713,9335174031210683621558),(718,4464512927989479342120),(719,4722884455657577693222),(724,15705383139),(725,576524531696156754),(726,114852565094406983399596061),(727,37783101309053562094321711),(728,544999332492476472),(729,1139531114798792861),(730,133606837543093),(736,131954281414705),(737,1139516821147631786),(739,36271648864101102147436584),(741,16643719248),(743,1135009371148263485),(746,3506304),(748,9150666052579047956630),(749,193522435817501),(750,8486470650642897944723),(754,121510666248348),(755,8590688344),(762,1441220604597854264),(765,130305953980587),(767,35737819283481),(768,111225787599529898595065903),(769,1441214007528095791),(774,932350686452113547),(776,102814740209692),(777,193521630543889),(778,8486322008206566809616),(780,68723839295536),(786,8855491117553982849180),(808,544999334170386520),(810,1974350),(818,1585373181975175281),(821,68727262249052),(824,76473561196225635710099634),(825,8929210537655118545042),(830,132504036917312),(832,8965964399368870363290),(833,11806479219254303776797),(835,37480832969660159670714408),(839,226506979254320),(845,9335169527061702738093),(847,487334531986583714675317283691045404925994),(854,563016481593065532),(859,8634062628076712550547),(861,193521630511183),(868,66196141802131443239542806),(870,1121514516997619865),(872,13577348635934461386769),(873,4169450592853186543663),(876,8389328925),(878,544997684231667760),(880,8929278100444950724658),(886,4612194984014454849553),(887,563016481593196636),(888,544997683224911928),(889,8634112156672665083962),(890,76473745650164369345388712),(891,544997684231733304),(893,7584022607),(895,9187573043827760636039),(896,235852828180559),(897,213856219643910),(898,4722830383870988599310),(899,213308745809960),(901,222652312666118),(903,224853617901608),(904,1094498968963571893),(905,9187577558973267247304),(906,4722848401019082522671),(907,3547451),(908,4722852930459380867114),(909,3514641),(911,216057524879400),(912,6125438744705404038538038238920710),(913,3547417),(914,108202698242195238399959087),(915,316949224232528772159135670297),(917,7969961829223347151000),(918,563012083009585200),(919,220455571390504),(920,216059672625224),(921,3187043),(922,3187015),(923,563012080190840879),(924,162181455118376),(926,1932092074401251350),(927,3350823),(928,3186987),(930,164378196393990),(931,70374851739677),(932,132505379938449),(933,1914056233065988110),(934,105565331071033),(936,3547439),(937,576487143736950822),(938,3186995),(939,1139547611231617208),(940,4722830383871055749134),(941,8590688336),(942,73450582456316567458594962),(943,8486326530506415587462),(944,76473745663670222505738424),(945,255041945181199821217651351566),(946,3547447),(947,8929066404873044705419),(948,4722848401019082498074),(949,3383611),(950,544997681681326127),(951,1103514961828012178),(952,8855473096552094556231),(953,228706002632783),(954,108202661326189092844003375),(955,4722884429816101527578),(957,74960522101592658541912216),(958,38690201565196648218157144),(959,8634062628076712738963),(961,108208011521560239842902054),(962,3219787),(963,131957099831405),(964,218258695880776),(965,3318091),(966,100616656707630),(967,222656742391880),(968,224306009833544),(972,76171477310785256679997496),(973,8389353560),(975,1080977173152145472),(977,17531121683048928624328710),(978,1139547610761617589),(979,6774587279018832520536411041497158),(980,3481935),(981,3514703),(982,7464798320403150999807371289952273),(983,1139547611231117459),(984,3187027),(985,15054128501592962039887),(986,1139544862318100653),(987,136349642924089),(988,3449175),(989,9150553435097082110009),(990,3514711),(993,1094495115034959961),(994,3416411),(995,3514715),(996,871585959134110393705593700480),(997,131954281414716),(998,11806492703664504242205),(1001,868398),(1003,4169450600000951689263),(1006,1892398),(1009,73147133372170714242826386),(1010,1504264403250921486),(1011,3449191),(1012,1859759),(1018,3383659),(1019,3416427),(1020,74962256217132775433363535),(1021,3481963),(1022,576527279736946744),(1026,38219483505848382429570116017480400910),(1028,599232499111764944048062873734),(1029,14832107600),(1030,279805581928444819058503049233),(1031,896306371543924372040243961903),(1032,1099011914909311159),(1034,9335174029561348718773),(1035,3416435),(1036,9335151499467107565724),(1037,8389361752),(1038,747788327911460538984306098190),(1039,1121523865061097589),(1041,1094478076094660755),(1043,36573880323514957748928556),(1045,576496490189807633),(1046,1139547610761625714),(1048,164380478373928),(1049,8633923006042299809964),(1052,12322906976431257542670),(1053,886401642377635721902182555727),(1054,1139547611231617193),(1055,1139547611231650008),(1056,124258908258418),(1057,6369300608055669179713394143805487),(1058,7600923335263932358715),(1059,626472924439766858985140256943),(1060,16107814993),(1061,8855486620552029077654),(1062,891425033308082321392344514600),(1063,981870490338172944),(1065,1080969473349263407),(1069,792356587398761429513231892527),(1070,1139544861982433421),(1071,74962255798261721908830233),(1077,972895730905047175),(1080,59487983428382150590640564383324520527),(1082,8966153565948462940307),(1084,8080516178031825715357),(1089,117657945956491),(1094,9298280541962477576307),(1097,1139540460647653546),(1098,1072111387911986405949902807054),(1104,36271648864101102483046444),(1118,1657386792527921231),(1119,11437373171306787553299),(1120,563013732679901244),(1121,9335169527061367193780),(1122,12175256457150223441930),(1123,4722848400468722704410),(1124,508955141706661902),(1125,9150639005139001606187),(1129,1612345298024603689),(1138,138554572505105),(1143,75264635376617605148655798),(1144,8634112154473641828406),(1152,41210936217154370778969664502736486524),(1155,91277847448039477437923375),(1163,1932087675817869326),(1165,1094495120403849351),(1166,8120885328),(1167,576522881690370096),(1168,70374650404881),(1169,59822521210098784730594229708680224808),(1173,1499200),(1175,6899911046515867697290),(1178,9298023770806375309376),(1191,1094495120471548102),(1193,563012083009577008),(1194,14832836817),(1195,3506368),(1196,3383655),(1197,2941249),(1198,1117019161626460249),(1199,139104395559032),(1201,8929070911222122463402),(1202,1966209),(1203,103366643605651),(1204,3547457),(1205,1139513521673158810),(1208,576524531696025650),(1209,8855274888140710928435),(1210,119311441690777),(1211,3383599),(1212,73148646149317538956542123),(1213,75264635318065312367788238),(1214,13872496542763753201752),(1215,75264635367604908268863694),(1216,70373106712624),(1217,139104932995253),(1218,986403781007851659),(1219,14026801244),(1221,11437499272096421175334),(1222,1080990364070625361),(1223,16107307089),(1225,3099395317540793450536),(1227,3481959),(1229,7084252354570109820987),(1230,6825804264613263974447),(1231,576519582752784426),(1232,1094495670428688586),(1234,824256600088977543),(1235,9335174031208602861721),(1236,116562259992721),(1237,1053939631262097546),(1238,1585335795895197775),(1240,11142297321521979711530),(1241,1094478076094898346),(1242,1441214007528063023),(1246,1085473625619234989),(1247,11142315338119512449038),(1248,34456525915544702910005271),(1249,9187347846801613250732),(1250,4722911482202137485337),(1251,1094477525801844870),(1252,11437526296992653131814),(1253,8855220860889174908988),(1254,1135043461982617785),(1255,14020088512500382261301),(1260,8744666513181148037259),(1262,139104596893867),(1263,1121523864993988761),(1264,1139547611231568050),(1265,118207567044679),(1266,121510397894811),(1267,3514721),(1268,8670960626971792859293),(1270,1572993),(1272,3449143),(1273,224306345467980),(1274,707150362641645626),(1277,3416379),(1278,102814874558598),(1279,1094495120471548054),(1280,3481903),(1281,3383607),(1282,8389263389),(1284,1445686270402904086),(1287,8117553796211801292946),(1289,139103053766856),(1290,1117010367546597430),(1291,3408064),(1293,3416445),(1294,1121530462063755417),(1295,9187573042176412975271),(1296,1121496924475826326),(1297,869297544769192109),(1298,1139516821147631770),(1299,103366643826827),(1300,138542827675677),(1301,842269349062525062),(1303,1085473625686343855),(1304,1139547611231699122),(1306,3383631),(1309,1139531115805499549),(1310,1139547611231748312),(1311,65289410679054060817121415),(1312,2031745),(1315,100615582834826),(1317,981883135527706767),(1318,8486340029205837258813),(1319,13208413754460270542886),(1320,9298145413631751454874),(1321,128650578813027),(1323,1080959577744744497),(1324,16644964481),(1327,3481969),(1328,13651396827605965365330),(1329,13577938677313427849320),(1330,1116994424628682904),(1331,11806492703664302841873),(1332,3449203),(1334,1139547611231699154),(1336,8486484158686758821927),(1338,102816753819802),(1339,98967926169768),(1340,8633918497494601515146),(1341,17833685210871661313736710),(1342,1918659564040838266886),(1343,32340684347767820887670790),(1345,1693419988129865753),(1346,138555109056627),(1347,11142315338119445266446),(1348,9150639008432972570679),(1349,1974318),(1350,1139531664957087853),(1353,1116976274834137143),(1354,83571004350519),(1357,13208332681418425950255),(1358,1892430),(1359,1711436585663037469),(1360,11806461178466844139537),(1363,9335146996416430424203),(1368,9187460452737296728210),(1370,1139531116342493384),(1371,1117027414004408500),(1372,139102986346675),(1374,9335174031210683580598),(1375,139100838338653),(1376,9335169527061367455956),(1377,11585073225236054728730),(1379,7505115550093248009750285254524978),(1380,1103514963975757970),(1384,8634058074443668545626),(1386,131955220938833),(1387,186372858675272),(1388,9298086821201158496334),(1389,1139544860908855483),(1391,136355885326525),(1393,14020088508102268911676),(1395,972895730905194646),(1396,1094495120404332698),(1397,13577366650333239574576),(1399,995413729243398294),(1400,1049465171377447046),(1403,70125667395848190443806784),(1404,118211594494102),(1405,120410617782426),(1407,1135043461982617789),(1408,134704738697353),(1410,1094495120403939478),(1414,1035947225669755014),(1415,8634112159971199967296),(1418,136903694032953),(1419,783705505234690097),(1422,1094477526070509718),(1423,1094477526070542490),(1424,869297544030929050),(1427,13355929156955920621615),(1428,100616656593031),(1431,133605831188693),(1432,9335174031210079281335),(1435,8154384215269987958920),(1437,851278746333962378),(1438,1094498968359362743),(1442,38689795678261536532955184),(1443,68725584314442),(1444,1441220604597829661),(1446,13356005721448725102666),(1447,4722762847470978908182),(1455,193522167308361),(1462,102816485187731),(1466,1085473625149415596),(1467,132504104632497),(1471,118761685926023),(1472,1139547611231748280),(1473,8486475169637500305608),(1475,193521630543951),(1477,12322906976431257542726),(1480,8486331036855090659496),(1481,79170139185167),(1482,75264487744112722557165768),(1483,13208413754460270772294),(1486,1121529913046130869),(1489,113259361722383),(1492,1139547611231781084),(1498,1058466873409683661),(1501,1121530461929537689),(1502,986403780672577675),(1507,1040450275608510671),(1512,1695846),(1513,133605831123122),(1515,1842040971433844776),(1517,119861331779735),(1519,195164521971718),(1523,1139540462862344379),(1525,1139531665762771132),(1530,1040449725516660871),(1532,1925166),(1533,136902151184556),(1536,995415378779332754),(1538,1666466560019808338),(1539,127557845844088),(1541,37783101318056363772248104),(1544,9335174027361318961352),(1547,1139543762806513837),(1550,9335151508261589835914),(1552,139103053611165),(1553,13429788193594314154028),(1554,139104597278893),(1556,114852675792886373922201692),(1561,1139544311555875029),(1562,972895730301067417),(1565,127555697582167),(1572,61147003124512628533347499552801423432),(1573,9298280542513239957673),(1574,1630361895557636173),(1575,198465338834984),(1576,106114953125934),(1580,114852565094406983399596124),(1584,1139516821147566234),(1587,1089975025887764626),(1588,8929066404872709161106),(1590,1139544311555645621),(1594,118207768879242),(1600,13577348635934797389872),(1601,1666466566462398514),(1604,599233709255209296722970951818),(1611,1139544862318362829),(1613,136901546647641),(1615,1121528814004502732),(1616,136903762043084),(1618,136903761952921),(1620,1585335795895197713),(1622,914332989407846546),(1624,1094495670428213395),(1627,1139539913106481325),(1628,1139547609687875765),(1629,8929070911221921120426),(1630,11806425149669825175577),(1632,819738705199775883),(1636,138553096110173),(1640,8486484121854260568154),(1643,8966176069101918019757),(1644,1094498968963309715),(1645,9335174031210750632136),(1646,8892393620597372199057),(1648,130306826453197),(1649,9335174031209609765079),(1650,1441220608355999797),(1653,1121529911972421813),(1658,9335174029561080512725),(1661,113809252556943),(1662,1139544861915488429),(1665,13651153627726985224245),(1666,76473708738656327737770163),(1671,1842034374364004401),(1672,623997044361407791257462661287),(1674,63140926257734053179022696360545189960),(1675,8966176086144348250251),(1677,1121529913046376658),(1680,1085495068377850032),(1681,13208332681419164295238),(1682,1089990971155439762),(1686,626472622208523650349258932396),(1691,963876435344416913),(1693,9335174003719671251113),(1697,1139547609419415733),(1699,9335174031760506552529),(1701,139104932995265),(1702,4722776353871411855374),(1703,1121523315305357481),(1704,76473745663672971553079447),(1705,106115490054193),(1713,32038674276311596202786826),(1717,114852675792881974466011165),(1721,1747432393037717551),(1722,11806492703664504217625),(1723,1819489987075645487),(1724,102816485294234),(1725,986394433816969373),(1726,133605831155925),(1727,1925222),(1728,981904030141407378),(1731,1121529913046163637),(1733,103366643761299),(1735,1695790),(1736,968374537145409671),(1740,126457662332999),(1741,1974499),(1742,1139547611231781052),(1744,9335151511563211866284),(1745,626471413208682846405227020459),(1746,1139513522210095274),(1748,7969961829223346929810),(1749,96217066512527),(1750,6494042137350181625991),(1751,1139540462124204220),(1752,9187577558973266985127),(1757,1139531114798727325),(1758,1139516821147680944),(1759,179773641162792),(1760,6174736449),(1765,136349643120727),(1766,136353804386393),(1767,10201538649),(1768,134704335896755),(1773,8597218685024632193230),(1782,106114953126033),(1783,175926223011896),(1784,12322888959833657434129),(1787,9298276039463032750258),(1789,102265051635847),(1792,13208386729564038815782),(1793,74960522106096258035064984),(1795,1117012018358452376),(1799,1135024762164027481),(1800,9298194954321929101383),(1802,101167351849095),(1807,9150639029324163661929),(1810,13355924648408021327914),(1811,819740354534367366),(1812,121506437988496),(1817,8486484144393913065499),(1818,968375087236792473),(1820,1139543211641249949),(1821,12953198620),(1824,842273747646120104),(1825,869297544769167533),(1827,9298249016208954138736),(1828,1121502422705234089),(1833,1099011914909573335),(1834,1094495120471548039),(1835,4612194984015327518780),(1836,990912328102273181),(1837,1058466323049701515),(1842,1094477526137757831),(1843,6899911046515666509959),(1849,5132063722038993922395282962063532),(1850,842273747645841542),(1855,118209782145048),(1856,626472622208523650349258932401),(1857,131951059410991),(1858,120410617364555),(1863,1139543209829400749),(1866,12953559227),(1869,1892458),(1872,11437499272096421175318),(1875,1094495120404078731),(1876,846779546028318867),(1877,8486430115490425069607),(1879,1139544861982597307),(1882,85768014356507),(1883,9150620988537844391975),(1886,824242854582960266),(1891,109412398870107956040917039),(1898,222659493994568),(1902,747805852612901954708832616486),(1903,224308761436232),(1904,297140974715081595626671513649),(1906,6863017558368784269427),(1908,139100906021032),(1910,1914089222441812010),(1915,15053083660431359901748),(1921,34155253821948813988233265),(1922,1837535174393954376),(1924,921139219441970303187357696050),(1925,1139547611231649980),(1927,13872496542763753201720),(1931,891425031574052344718489354278),(1933,108211921663782136115421222),(1934,61479310120983581885907971940762877992),(1935,950361788171845811),(1941,9335174031207529119901),(1942,9335174029561348661427),(1946,7261399777570449922909246547361830),(1949,16913219677),(1950,1135043460169924701),(1954,134154512908402),(1963,9298239962828331688015),(1964,9187577548526832779416),(1970,9335174031209408135340),(1972,9335137985368885264541),(1973,101717107900569),(1975,1139543211641364653),(1976,792356585258722914493996171311),(1981,134702188167317),(1984,15089729419808250069021),(1985,139104933027954),(1998,4612104892779514535976),(2003,1094492919233421465),(2006,8855491110951476633678),(2009,1139540462795194525),(2013,1824007880823758854),(2014,936862535504150543),(2018,108203104088588605979025455),(2021,2064513),(2026,9335151511563211907253),(2028,15975961310911032246286),(2031,8855491099955487432747),(2032,1080963428250927248),(2047,1139547609419407541),(2048,1135043455740772441),(2051,1135043456009175133),(2052,1135020366264770638),(2074,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573160 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2e40387cf0f59 0x22aa1aace731b41 0xbe401088b10ff2 0xd5c1c18da10d16) (w 0x18ec318863d0c6e 0x3c2c4f28a6c86f7 0x27943348ada875f 0x29940a3890087b7)) (q (w 0x3aa45908325075e 0x1fa4636837b037e 0x1b1c010863b0c62 0x368a1bdc3570706) (w 0x8c40ac84810d26 0xd5c1bd823b046a 0xd5c31b8da086f7 0xc1c2b943dd8476))) (q (q (w 0x2b5452c880b0b96 0xd5c34b83810472 0x8d40ac83dd0476 0x18c41aa42358c7a) (w 0xe0c42389630392 0xdec1ab8021046a 0x8d40df8182846b 0x21ba11ac02106f6)) (q (w 0x305c4568965011e 0x230c1818be70a7a 0x78c1c1815703d2 0x23e1ab80210306) (w 0x27740f1868b1c05 0x229211dc3570042 0xc1e43788b910be 0x2f9c78584471c05)))) (q (q (q (w 0xdee0a983570042 0x263a03cc0791171 0x13dc29e85b11ede 0xb140a388ad00f2) (w 0x15fc45a40798606 0x13dc741885107bb 0x19d475787b50c0a 0x228c1ab88ad00f2)) (q (w 0xc0c45c8147046a 0x29644c7875a80f3 0x7bc5f38d9d0a7a 0x51c03c8dbd1d1e) (w 0xdea03cc08f06ae 0x36f4747823d1c52 0x1e411d8b21046a 0x261c04c423d811e))) (q (q (w 0x17940918a4b007e 0x36740fa853d0702 0x3c2c4b281370292 0x54c0ab83091a96) (w 0x8ec192823d1642 0x841ab808f00f2 0x2fc0c985c683eb 0x3cc07a88bd1112)) (q (w 0x1f543918a5f116a 0xc5c43788ab0fb6 0x4c41e186bd09e2 0x7d42aa8a130c72) (w 0x181429e86a303aa 0x4dc1fa859b1b3a 0x1a2c67e859512ca 0x352c78583db14da))))) (q (q (q (q (w 0x2c840a981570612 0x8ec192823d058a 0x841ab808f00f2 0x2af42fc80fc80f3) (w 0x1a2c6ce8da10b26 0x352c03c83570042 0x13c44b285e6811f 0x67429e8d4b0d8a)) (q (w 0x1e40ac8d3b0342 0x3d62079c697017f 0x2fe07980bf0526 0x2ae26580ab0189) (w 0x34ea062c2fb0545 0x2ac06281590896 0x3cc05f8327026e 0x20ca055c07906ae))) (q (q (w 0x32ec5f382350bee 0x32e41ab808f0042 0x73a05fc0790156 0x2fc3b780070bee) (w 0x2b6c5f38cb91976 0xd5c010808f0156 0x22c2055c079046a 0x22d445c8a590e4e)) (q (w 0x22b4451886f114a 0x2fe01080ab046a 0x31634982730ce1 0x2fa079c02107e9) (w 0x257a07ac8ab0c5e 0x1efc3b282ad05a6 0x22c40b2839f034a 0x2fc451807901ea)))) (q (q (q (w 0x8d445680ab1b9a 0x2fe0b8886f01e6 0x2fa079c6f901a9 0x373418340f58c5a) (w 0x1e41ab8da10cea 0x18cc01080f50156 0x290424340ab817e 0x18bc5d182071402)) (q (w 0x56c0ca824d1a96 0x51c6de82171146 0x2ac11a807905f2 0xf8c27883dc817f) (w 0x19b440286910726 0x186c56a84731746 0x228c31986350be6 0x48c07540f58c0a))) (q (q (w 0x3dec28b8ce10202 0x22b407a8da10c4e 0x22d461d832281eb 0x199c2db80fd9162) (w 0x50c45680f50dc6 0x67c0d080bf042e 0xc941ed8d8b049a 0x3f840108cbb011e)) (q (w 0xbe40a38dbd046a 0x2fe055835700f2 0x3d66de821701f9 0x22d44558c3b1191) (w 0xe5407a86391746 0x22b465d808f017e 0x6847f080211146 0x8d41ab8147049a)))))) (q (q (q (q (q (w 0x1e405582f91b7a 0x1f6c61d8176811f 0x2b545d180630a7a 0x26ac2fb863517ce) (w 0x68404781a900b6 0x8d445188ad049a 0xbe40a38dbd042e 0x224a02dc0ab00f2)) (q (w 0x194c0ac88330642 0x16c1ab82450c56 0x8d403c82f91b7a 0x2f445d1405b8156) (w 0xc2c4bb82051362 0x229442888b50dfa 0x6a410b88a30042 0x130c01e408f98c2))) (q (q (w 0xc2b285e501d6 0x30430f89ab12f2 0xa6413882971d5e 0x9145bb819b018a) (w 0x16c6308a25011e 0x50c17c8dbd028e 0xd5c11a80790156 0x18bc000403d8042)) (q (w 0xee4747405b929e 0x352c010815702a6 0x23e1ab883280f3 0x230a055cc171065) (w 0x3ad401b40bf8cb2 0x29ec1894037915e 0x162432d88408183 0x16a45c040c588f2)))) (q (q (q (w 0x3f5207ac8b71462 0xa4c1c141018d26 0x4c64f088b68247 0x25944f68d4b1f95) (w 0x352c40a41719482 0x64e4e188a282ef 0x22da0cacca11a85 0x19bc45b419b9bee)) (q (w 0x69647788b6833b 0x13620fac4591019 0x8ee3b2823582e2 0xe8c3c48d230519) (w 0x267c0dc87a30e86 0x5c409c87e707d6 0x91643a88b6847b 0x241447e828911fd))) (q (q (w 0x22a4116827c849b 0xde2139c39b045b 0x5c448f427d82e2 0xa5e70f893a8527) (w 0x3aaa151cded1745 0x2a203dc61500f6 0xd9434b86e31092 0x63c45d8171116a)) (q (w 0x22ac45a8475100e 0x2a60b881451112 0x1e9401e861b0329 0x2a20cac2fb07fe) (w 0x2a65d182170492 0x14144e28abf0bcd 0x373c45c430782e2 0xc2e24c88b68613))))) (q (q (q (q (w 0x22da137c26f116d 0x271c45b43238cda 0xdee32c859886f3 0x9fa1bfc17106fd) (w 0x1964253427f8cb2 0x3560b880d48703 0x22da18bc171062d 0x5c435843b98d22)) (q (w 0xf760b886b287b7 0x22da1f9c1710d5d 0x125c45b43f9892a 0x102e32c84a487ff) (w 0x22da20ac6590951 0x127445b4419893e 0x109633488b68847 0x1922214c1710c99))) (q (q (w 0x5c4325442b82e2 0x44e0b881128887 0x22da223c1710da9 0x1a3445b427784ee) (w 0x9ee13d88b68897 0x193a13cc279116d 0x287c45b445982e2 0x11f657488b688cb)) (q (w 0x2ada240c6591591 0x5c45a744838cb2 0x12360b885e68913 0x11ea24acb3d116d) (w 0x2ea445b447b82e2 0x126658e88b6892f 0x22da24ec6591581 0x5c423a449f9866)))) (q (q (q (w 0x12960b884d688eb 0x136a09cc1710271 0x5c42ea44a782e2 0x121e0b884868953) (w 0x22da255c1710a45 0x2f4c45b44c1965e 0x13160b88d148987 0x22da263cce3116d)) (q (w 0x5c46ba44cb9afa 0x135e65888b6899b 0x202226cc75d116d 0x1c4445b44db8cb2) (w 0x13ee59888b689d7 0x1602037c06f116d 0x361c45b451782e2 0x148e32c87e28a33))) (q (q (w 0x167a299c6590ecd 0x208c45b453f82e2 0x15560b885aa8a83 0x22da2b0ca31116d) (w 0x394c45b45739caa 0x160655388b68aff 0x1a6a2c2c1710eb5 0x196472345938cb2)) (q (w 0x166673288b68b2f 0x22da2cfc811116d 0x196469645a99366 0x16c632c8e808b57) (w 0x22da2dbc6591895 0x3fc45b45d599d6 0x179e75388b681ff 0x22da2f4ccdb116d))))))) (q (q (q (q (q (q (w 0xf4445b45f999ae 0x185e58288b687a3 0x22da313c1711a99 0x5c438a43d587aa) (w 0x4860b881208c53 0x22da324cb9d116d 0x1d5c45b464b9e16 0x193e79588b68c9b)) (q (w 0x344225ac1710969 0x5c43a3465b8cb2 0x19a60b887528ccf 0x15b2336cfa7116d) (w 0x5c4533456d82e2 0x19c60b887588cdf 0xe5a114c1710451 0x5c42b7439782e2))) (q (q (w 0x1a1632c8cba8adf 0x1df2345c1710eed 0x19643cc468d82e2 0x1a4e32c8c168d23) (w 0x2b1a34bc1710f91 0x354445b469b8cb2 0x1aae0b887fc8d3b 0x20aa357c1711ad5)) (q (w 0x5c404446b182e2 0x1ace66c88b68113 0x65a35ec1710d91 0xa5445b41978cb2) (w 0xe8632c83a0852b 0x22da056c0ad116d 0x5c438240018002 0xc660b883188d7f)))) (q (q (q (w 0x22da364c9a1116d 0x1a0445b412f825e 0x4ce09988b68d03 0x10c2367c65918cd) (w 0x2c7c45b44318cb2 0x1b5e32c8c888dab 0x225236dc1711301 0x29b445b46df82e2)) (q (w 0x1be651e88b68dd7 0x1f3237ec6590edd 0x269c45b470582e2 0x1c360b88f708e13) (w 0x1c62388c171133d 0x16d445b471582e2 0xa6e0b8829a8b6b 0xad202bc057116d))) (q (q (w 0x196409342b58cb2 0x10ee0b8843a824f 0x22da170c2e1116d 0x196463441cb8396) (w 0x1c7632c8d248e33 0x22da2b3c567116d 0x196437046ff8dfe 0xe661cc88b68dc3)) (q (w 0x22da391c17112e1 0x196403b401f803e 0x68e0b881a280ef 0x60a013c027116d) (w 0x346c45b41838cb2 0x19ce32c86728e4f 0x22da0f9c1f3116d 0x3d9445b47298f5e))))) (q (q (q (q (w 0x101e20388b68e77 0x22da34fc1710d3d 0xcfc45b45278a4e 0x1d0e0b889ca867f) (w 0x99a0bdc17102f5 0x5c45a2426782e2 0x1d3e0b888c68e8f 0xf7a3a9c1711851)) (q (w 0x20f445b43df82e2 0x1d660b887b28eaf 0x1623adc7c3116d 0xd9c45b405982e2) (w 0x12160b8848486cf 0x22da0d8c1710361 0x157c45b40b7816e 0x59e0b881668abf))) (q (q (w 0x22da3aec761116d 0x5c43b443e787ce 0xf160b883c48ec3 0xdc2038c17100e1) (w 0x5c404b437182e2 0x15632c8054812f 0x22da011c1710045 0x345c45b4767907e)) (q (w 0x1dbe4ff88b68ed3 0x21a285c50b116d 0x196405c408782e2 0x31e06388b68173) (w 0x45a3bbc1711241 0x5c4061411782e2 0x19e03388b68187 0x79a3bec91b116d)))) (q (q (q (w 0x5c40f841e782e2 0x93e0b8824e83e3 0xbb2146c1710519 0x19641aa417182e2) (w 0xd561d788b685db 0x2aa02dc05b116d 0x40445b40ab8cb2 0xebe2be88b68203)) (q (w 0x23e22becba31039 0xca2048c8fb0122 0x20da2a0c5411456 0xb340bd465988ea) (w 0x1e4e18584088f13 0x23d23cbc67707e5 0x162c776479986e2 0x242c486879d890e))) (q (q (w 0x1c5466885ec8f4b 0x10a23d6c4870ff6 0x2c9a3d7c8b5131e 0x1ece45888b314a6) (w 0x110a3dfc5bb1c01 0x1bd216cc42905b2 0x3f1446646f582aa 0x3c0a3e0c8eb11d2)) (q (w 0x97c09347c388ba 0x3f1446747c9919e 0x1f664108f088f9b 0x1f3647d87cd11f9) (w 0x381a3a7c25f0e9d 0x1bec46d47db871a 0x1fa619781208fc7 0x4e2266c4cd1a1d)))))) (q (q (q (q (q (w 0x2d47a247f18f72 0x1ff62a185848ff3 0x123422e86a90989 0x11d441b85850cd6) (w 0xf340c88f9c8cd7 0x1a3c221866b0852 0x11d440381210db6 0x19ae16788b8879b)) (q (w 0x8a47c047ff82f6 0x240c43489f306fa 0x12343bc84f7113e 0x13dc246480188ea) (w 0x121a402c53d1172 0x20144564809932e 0x2a4c5048318900b 0x47c45480090766))) (q (q (w 0x3fc10b8a770652 0xcec32b8adf04a6 0x15fc17180cb0162 0xc2c57783d507a2) (w 0xa945098d9b100a 0x1564310815302ae 0xc662b688a881ff 0xda4152833b865e)) (q (w 0x3fe31080ff0dce 0x30442e88d470cad 0x3e0c416855903d6 0x3fe31080ff03e6) (w 0x1b1442c82c5010d 0x195c1208a7703da 0x55c2c2844f08ae 0x8d44b485d102a6)))) (q (q (q (w 0x14f45098259010f 0x7b607f86930c42 0x14f40f684f1062d 0x33720f6c4750f9e) (w 0x11e42bc431788de 0x97c34586610206 0x174431888a30f82 0x1f9c33a82a50b72)) (q (w 0x18b4315813914d2 0x1884373832f184a 0xece07f81ed1ede 0x1f241be86290761) (w 0x4821e8c2a504be 0xf4447088570442 0x195c3a486311146 0x18ac11a89690766))) (q (q (w 0x18b40f586750d2a 0x1b9c7b78c25065e 0x3fc349862103da 0xece1de817a83db) (w 0x118449843d191c2 0xc4c31488cb11fa 0x1d9438b83d104be 0x18c431588a3046a)) (q (w 0xd7c1978693054a 0x3fe07f81ed0b26 0x3fa0f6c2cf1bdd 0xdb42c940ff8c5a) (w 0x55c1af80be87a3 0x1794236846687ab 0x174418b44618aca 0x11bc6108e3888df))))) (q (q (q (q (w 0x188404345798c42 0x14f461082591a96 0x14f42c240879c72 0x21c278848c84b3) (w 0xf44043ce390a7a 0x41d6805a87a3 0x123414d84f1115a 0x11d43e7855f1ed2)) (q (w 0x18841e886e70a7a 0x22b202dc0ff06da 0x244c00085b90e4a 0xd3a18bc62f062e) (w 0x88411482c7120e 0xc5c38688690cde 0x4e44b487510fce 0x24fc49b8f69046a))) (q (q (w 0x18c4451805b1206 0x3fc0ea82a50d8e 0x1b9c2af80870256 0x18b41b6862107a2) (w 0x119a02dc0790c56 0x54c37385e51b5e 0xda411f8d4b0c42 0x3c2203cc05b01fe)) (q (w 0x1c3c41087f31246 0x21e16382cb0e5e 0x228c71281fd0789 0x14f4317863111c6) (w 0x1b6c0bd832f0dce 0x190447588e7010e 0x1f9c31081d50d8e 0x121c3fd813914d2)))) (q (q (q (w 0x87479a422981fe 0x1b6c31888a302ca 0x4e43f381d50c82 0x19d432f8257010e) (w 0x1904114835f0dc6 0x1f9c31081d50d8e 0x2432114c13914d2 0x12846ed423f8c5e)) (q (w 0x19a41d885d10d6a 0x60c24281a9115a 0x228c0b2823f0866 0x18c429e86750d2a) (w 0x249c1af86e70dc6 0xa94114858b0de6 0x3fc31586a30c42 0x38940d486848453))) (q (q (w 0x18bc47a423f91fa 0x23f41af858b047e 0x18ac11488f911c2 0x121c3fd8157054a) (w 0x2382114c0ff00f2 0xf541de832f02f6 0x22c211fc6210b26 0x1e4152823f0452)) (q (w 0x23ec19a868a8453 0x21a11fce33112e 0xb3c085862b15a2 0x190419a87051586) (w 0x1c5c4b481d50d8e 0x4e453487e7046a 0x16c03c8229047e 0x19d43e4431781fe)))))))) (q (q (q (q (q (q (q (w 0x1a2c197862b0dc6 0xa9418b88f90216 0x8a407f80790c42 0xc5e2c588988217) (w 0x1b8c33a862b077d 0xc5c04343698c42 0xcbc0bd862b059e 0x8fc085888f06d2)) (q (w 0x97c09c87e714d2 0x75436386410452 0x21e07f807900b6 0x21a085c24b11f1) (w 0x13c40d240878c5a 0x3e0c0d2cd9b091a 0x1ffc114c1f30a7a 0x16c07f82a50216))) (q (q (w 0x42e186808700f2 0x1d8433e8a8902f5 0x1e431888a30c56 0xc340d2410b8216) (w 0x42c0f9853d1f06 0x1182085c087054a 0x1b9c42c84c10482 0x2384078879906be)) (q (w 0x366c317862102a6 0x348410b812081e3 0x179426085df0aca 0x6947b783b2834b) (w 0xa943168d9b01e2 0x1e402d80ff02a6 0x22b2078c10b010e 0xd7c114410b9002)))) (q (q (q (w 0x188415280f1105a 0x279c08940f1810e 0x408541a58f02 0x103429e81d50c5e) (w 0x119c03c8241042e 0x1b8c2648565084e 0x1b9c07f85e502a6 0x3c4197882d00b6)) (q (w 0xaa202dc0870c42 0x2009c2ab0026 0x2c430b40798c6a 0x21e26c82e3015a) (w 0x2342056c6b90905 0x1cf425440f18fc6 0x42e0f688de81ff 0x2412114c24d1205))) (q (q (w 0x2b8a11fc5cf1336 0x181c3ce424b8cb2 0x15607080548557 0x2e1a18bc7c30b09) (w 0x8843a543698a7a 0x33ec4548851090e 0x840a7436d80ea 0x81c0af82e4829f)) (q (w 0x4840ec8a010516 0xdb407684870d62 0x22c401a814f01ca 0x88400e82a500ea) (w 0x2144059808d1146 0x23631c80211152 0x2452380191b95 0x15c1d0841481cb))))) (q (q (q (q (w 0x112c25140ed8866 0x113420186c1056a 0x16e406442e58106 0x26a425f8cf50d86) (w 0xe54172844f08d6 0x1ee417e82b109e2 0x11e431a88b30272 0x25423b42e5915a)) (q (w 0x45445d40958722 0x25420584630c9a 0x25642880b3089e 0xad44c7869d053d) (w 0x254226862f0806 0xbf415884f1072a 0x165445981390f72 0xbdc172808d0c6a))) (q (q (w 0x11e406580351172 0x229c06c88ad0042 0x2360598a4701da 0x39404ac7f105f9) (w 0x11e4065808d1106 0x252046c8ad0166 0x22b404ac8b909ee 0x23631c808c81cb)) (q (w 0xff445c87b702e9 0x8473f88a9116a 0x13841c784bf01ba 0x53c04640ed811a) (w 0x3b631780ec822b 0x22ec32682b30ac1 0x165431e88a30e6e 0x8445486390112)))) (q (q (q (w 0x229c31788b510d6 0x17c02e83810daa 0x240768403080a 0x23405984e110d6) (w 0x20c4d4844c80bb 0x3b402e8115029f 0x138443584e50012 0x238202ec0b3011a)) (q (w 0xdf2046c8ed0622 0x1e1c1e640ed94ae 0x214c45488b51176 0x383c4a641159146) (w 0x8fc2e788e082eb 0xa7e27b8eb6847f 0x25645684790129 0x15ec47e85131209))) (q (q (w 0x11d44038275095e 0x3d453c823f116a 0x19d424084250b72 0xbf404a86c10d8a) (w 0x113429884a90f7a 0x18d400188ad08f2 0x25631e88a30c5e 0x11a425f871301c9)) (q (w 0x3dc0a080951352 0x11e4065814701f2 0x3ac00e802501ce 0x17431c862f0166) (w 0x85c20f80fc812b 0x1b040ce8b3b0706 0x3a5441940fd8b2a 0x37ec07e84251446)))))) (q (q (q (q (q (w 0x3f600188ad029a 0x4d408a835504e5 0x3f62ca80fd0286 0x102c07e82590a6d) (w 0x18bc227844508ee 0x39207ec6390c7a 0x117c06441158e12 0x5364598851116a)) (q (w 0xe4c01985b9022a 0x392019c47907fe 0x11e401984810d82 0x3dc07e844d07ee) (w 0x18d407380cb01f2 0x2cc075801d004a 0x9604a805d0c5e 0xbf450a829f055d))) (q (q (w 0x8d412987bd0eca 0x228c2ca84c30952 0x18f431c86350e26 0x12fc317838f115a) (w 0x946c084a3082a 0x17405984790196 0x2cc00e8008804b 0xce2dc8250803b)) (q (w 0x22c4149858b02ca 0x229421f88b51d06 0x228c00480db1166 0x113431e844f1352) (w 0x11e40658639003a 0xc2c270805d0166 0x1394249862f0c6a 0xcc45c401d804a)))) (q (q (q (w 0x1b44149858b02ca 0x22d44c78e831162 0x201c45288b310a2 0x18f4451863908ea) (w 0x32c317801d029e 0x1394270805d08f2 0x18d4012830b0926 0x6a438c88a6803b)) (q (w 0x1fdc33185f104be 0x4e42538a5314d2 0x18e445288b31162 0xc2c00e83e50a62) (w 0x9402e80b308f2 0x144c45d401d8c6a 0x193433a80339e76 0xb4c45c82b50d82))) (q (q (w 0x228c0b282ad058a 0x2406d863d10de 0x22cc27080b30196 0x229445882350eca) (w 0x18d4012801d00ba 0x228c7418458812b 0x113431e814f089e 0x50c44440e5916a)) (q (w 0x3941f2810d0a8a 0x22e41ef874d0b76 0x165445784790ac2 0x1f1c23a8829100e) (w 0x22c445a80330952 0xea415740339166 0x32c01980e584a6 0x22c411a876509ca))))) (q (q (q (q (w 0x38c31a801d114a 0x17445a80950006 0xce01283f90166 0x229406580e50339) (w 0x1d942ca80330cea 0x18d402e88b1046a 0x228c74186708067 0x22e03a808b19f6)) (q (w 0x16e416286c31171 0x5947e282ad0f7e 0xcc03b863d1146 0x32c45a80950116) (w 0x1d9445984e10166 0x22c409c87e7046a 0x9400e805d114a 0x7631c862f0c6a))) (q (q (w 0x22d4454839b0621 0x128c1c78b94804b 0x277a019c0b317b6 0x1ec03140778ba6) (w 0xcf2031c669046a 0x41431487030672 0x58c3a7825f0212 0x33c0c4407b82ba)) (q (w 0x1b6119806c812b 0x5ec09084b91dc1 0x37ba059c8c10496 0x14f43b340cf97ae) (w 0x161445c80e389e2 0x56c11d82a881cb 0xc946d58253042a 0xb145fd81bf1d52)))) (q (q (q (w 0x8445282390706 0x7cc02c40e79d2a 0x2c84342811b026e 0xbec5fd8149037e) (w 0x39c74a80210706 0x5640ca88ba81d7 0x3ac10b82310dda 0x18c431b88b51166)) (q (w 0x214422b8e951c92 0x39e31e88ab01ce 0x654075ca051175 0x28bc0ac8239131e) (w 0x222474a8e490706 0x39c18181431c86 0x30c21e40e7914e 0xbac733835c8187))) (q (q (w 0x137c58640f782ae 0x2f1c00e83b481fb 0x4260ec8d62820b 0x3e0c3b38c971941) (w 0x3de07b82f0821b 0x43208ac56b07d9 0x4d42d4410d8002 0x4de1198dac826b)) (q (w 0x6262d0848f0cc5 0x22e20cec4510225 0x3ec437423185a6 0x14f4184848c81f7) (w 0x8e622d84c48467 0x94611582cb06fd 0x77c111821d0d0d 0x11d43bc885a83bf))))))) (q (q (q (q (q (q (w 0x1fc03e870284b3 0x9ce1ba802480ff 0x22e2079c4f701e5 0x13e406a4275923a) (w 0xb6c1e3828c81ab 0x14842b8428d8af6 0xa7e25487ab06e2 0xac60ac8e411b49)) (q (w 0xdf46f7818b0145 0x1a42051c9690e2e 0x1ab44a2418b87b2 0xad62c5893a8567) (w 0x13a204ac1650129 0x4d436a42db81ae 0xb961a48826826b 0x34da056c29d0159))) (q (q (w 0xd940bb429d8042 0xbae010852282ef 0x2aa178c0210ef5 0x8fc25740ab86ae) (w 0x3744137810f1086 0x18e431a875f04a6 0xc45a84a713f6 0x14b402e843300ae)) (q (w 0x18f445180210232 0x78c0e6410f8c5e 0xf5c030863d0132 0x26a431a814f00ca) (w 0xb02032c4030106 0x1b6c16280891b62 0x18f458b875f1ba2 0x18bc02e80030c72)))) (q (q (q (w 0x14ec1ff80651256 0x19621980570806 0x27744ec885d00c1 0x1d7c6e8826f0332) (w 0xc31a86390c7a 0x17421980570042 0x183431784030a76 0xffc1c680650ad6)) (q (w 0x8420185370a76 0x1de44bb820a80bb 0x1d40418a5701da 0x113431c83c080cb) (w 0x18f411f863500ca 0x1742c08093057e 0x11f421980570006 0x84201892b0c5e))) (q (q (w 0x18f417788a280bb 0x1bac04440658c5e 0x18bc31c85950ad6 0xc1c6838f0c6a) (w 0x43c0038119141e 0x20e219805700ba 0x23b447985af11d5 0x180c4a340ed91c2)) (q (w 0x1de441b8447120a 0x94c07683150ed6 0x228c19188410cea 0x18d431e85950c5e) (w 0x1c507853d0206 0x100c0418ab5047e 0x10cc02b8021021e 0x17631c805d0232))))) (q (q (q (q (w 0x22a4010823f00c9 0x113c39640658042 0x14ec00e84da8107 0x17420180070006) (w 0x3b2087c63901db 0x19431e86390232 0x3b63a188a880cb 0xca40e180690111)) (q (w 0x8400180ed065e 0x3f4218808880d3 0x1d7c034814f075a 0x18bc31c801d0006) (w 0x100c29b8bbd0926 0x17403283a1023e 0x328404440658c7a 0x12dc31c862f09da))) (q (q (w 0x2ef417f84e3003a 0x100c00183a1023e 0x43c02ec06500ba 0x222411181dc80cb) (w 0x18bc45a88a9114e 0x8445180650232 0x222202ec63d00ba 0x19645488bb0d06)) (q (w 0x22d425489e70c25 0x100c29b853d10a2 0xfd46e586bc80d3 0x23ac297893e81db) (w 0x43e4a088d911fa 0x2142034c62f00d1 0x2554226411991ca 0xfd407f4199961a)))) (q (q (q (w 0x82e20185368387 0x51c11f82590451 0x54c0f18b37007e 0x10c42178061039a) (w 0x18e4528814f01fa 0x82c25e85571426 0x228c02e84030006 0x18d431e80690c5e)) (q (w 0x144c47f403f930a 0x18648288fd15ee 0x237c49c869f0b09 0x92c356893e839b) (w 0x1f9c11a8751039a 0xacc4a341cd8272 0x1a7c4ae41cd839a 0x1a6c24688f10b0a))) (q (q (w 0xcbc19382530cc6 0x9cc0308147039a 0x14f400387190352 0x29a43f382350ea2) (w 0x3f421885d90272 0x24c31c8a13089a 0x7401f83a10a6e 0x100c001898508f2)) (q (w 0x1a431788a300ba 0x19ca01fc63d0c6a 0xfc1c7814f075a 0xfe0348403000e) (w 0x15ac45681410385 0xe5429b805d08f2 0x11f400183c1071a 0x14ec1ff814f0c72)))))) (q (q (q (q (q (w 0x1862018069007e 0x22b4012814701d9 0x2bc403086f908fa 0x18e41ff8199029e) (w 0xfc23e853b0a6e 0x100c00180690c5e 0xfe31e88a300ba 0x18bc452808b1161)) (q (w 0xfc31c805d000e 0x1860758888807f 0x1ec41d2800d0921 0x87c456870714f6) (w 0xa1c12e81db0f7a 0x12a435f8669010e 0x5943a784ab0ec2 0x22c445388b50366))) (q (q (w 0x165428e88a51166 0x17402186350c5e 0x47c081863d1146 0x14d201fc639007e) (w 0xd9c04340438616 0x1bdc4f18a4e80bb 0x22e4048e0080d3 0x9dc2cc81cb0579)) (q (w 0x147c2b189f28127 0x1c1a075c0d109a6 0x48436d834905ba 0x3b623a877919ca) (w 0xbe23a8779005d 0x229c00dc01b1169 0x53e1f781b681fb 0x666189804b0629)))) (q (q (q (w 0x6de37c87571095 0x22f20e1c24f0f39 0xd2c06141cb8b76 0xe7c48b84a88187) (w 0x78e4b988da839b 0x82e29e86e71e75 0x21ba11fc0dd0f6d 0x8cc020424b93be)) (q (w 0x16e460340418612 0xa4c1ac82c509e2 0x8ce23a86db0df6 0x1aec14583cf1141) (w 0x1de43e7837d06fe 0x9be424823284b3 0x11441b784110b09 0x962139c4a90f56))) (q (q (w 0xace22c842903c2 0x59403480cb0559 0xaf621187f880d3 0x1d9a15fcaf90725) (w 0x85445142ef8a22 0xbf600e84e6842b 0xcaa06bc0d70489 0x1bec440431384fe)) (q (w 0x1b144ef84f110ee 0x186c24b4315858a 0x3c008853e8647 0x12c0268710801f) (w 0x12e0df88a28023 0x1d9c37c85cd1425 0xabc12980c4809b 0x1232062c1650eea))))) (q (q (q (q (w 0xccc1be41bf83a6 0xce61ff872683a7 0x15242298ad70a51 0x145c3dc87a90ac6) (w 0xcf609c8487091a 0x2d321a5c53d0919 0x1bc445a43558872 0xd6645488b90736)) (q (w 0xd9679d80711175 0x24ca1b6c53d0a71 0x145a1b8c90b0df6 0x35cc076437588ba) (w 0x3c650a80f081db 0x2ca1bec4f70d19 0x2b5428b4381866e 0xe3e197856c871b))) (q (q (w 0x17a21c8c84900c1 0xe8628a8ca50c36 0x28a1d2c7390025 0x2f7c2c840a38432) (w 0x8242bb82068753 0xece26a817a8763 0x28e11a80a30c31 0x13c427b81051159)) (q (w 0x115412c8458876b 0x11442a6811284b3 0xefe27f8758877b 0xb561de82d50e1e) (w 0xe9212cc80704b1 0xe9619983310456 0x74e3bc81d304b1 0xf062a583431a1d)))) (q (q (q (w 0x221d2c3a503d9 0x157426b83cd85ce 0x15401a43d18616 0xf563d687a480ab) (w 0x6720b8c67502e1 0x544387878f0a96 0x1404624419d8686 0x31221ebc80709fa)) (q (w 0x1bec5c38b5f09fa 0x15445143df88aa 0xe9e6df83a680ab 0xe24167876d0749) (w 0x1de449988d704be 0xe9609c89f108ea 0xc3c2f68c230e21 0x1c3c40188251e12))) (q (q (w 0x4e453483310666 0x6340c3808a861f 0x162c0bd86db061e 0x6060f081808117) (w 0x61e20786090855 0x12d20f0c0e10069 0x101a1f7c70f104a 0x1aec5c384f10a7a)) (q (w 0x21604288a287f3 0xe4a1fec3490241 0xc21ffc97515ce 0xf5e23a86fb07ae) (w 0xe161c284171891 0x1372177c00105dd 0x1cc41e383cf08e2 0x37c12244038f0a))))))))) (q (q (q (q (q (q (q (q (w 0xc8c650876681bf 0x5fe286817e848b 0x2e0a191c4c70099 0xf32202c4930a12) (w 0xfe4278853d0ae6 0x102e18586fb170e 0xc2c7c184c712fd 0x3e0c263897a8823)) (q (w 0x193c42244158616 0xc4425782c5065e 0x107e2c18938882f 0x11d440382b30241) (w 0x1c4c23c8c048567 0x112c5dd44239706 0x11e433a8722884f 0x116c1c28584885f))) (q (q (w 0xdd62808374870b 0xe1623a88070709 0xeb44ba82fd07fd 0x18b43c342fd8726) (w 0x181410543ad9176 0x1ecc2c5822e8417 0x14f4546422f9162 0x199c2c284291112)) (q (w 0x201c4c788b51d06 0x93c54d43ff88ea 0x22c43d9858b02ca 0x129c3fb81390fce) (w 0x18bc1ff424f8366 0x32a445d4431915e 0x10fe4578851116a 0x11545c3839f0f4d)))) (q (q (q (w 0x1bea222c4f509e6 0x212413a444b89ee 0x1166424805888a7 0x1c3a16dc49b05b5) (w 0x22f43c8867b0c16 0x584626865f0966 0x1bec5c385bb06ea 0x22d445c825f14a6)) (q (w 0x279c45388ab1162 0x1f9c23a88070952 0x129c3fb813914d2 0x244c56c810688bf) (w 0x3c05741079216 0x25ec456836309ea 0x197c331867508f2 0x294c278814f189a))) (q (q (w 0x22d412f86fb170e 0x1eac45388ab1162 0x4e453484a913ce 0x117c057c4a70fee) (w 0xa3439a851a829f 0x12a43d588af01de 0x18a4117824e86c7 0x1fdc09c8a6904be)) (q (w 0x117e316822f894e 0x150c45683f9115d 0x16141eb891d13ce 0x178474d88b10952) (w 0xfe422288ac88c3 0x119e22286fa88c7 0xea406980c501fd 0xe7c3ba81b1117e))))) (q (q (q (q (w 0x8d43b285e102ca 0x32b2062c1390fce 0x10c36483d105b6 0xc243ad853d115a) (w 0x1bec2c2891d09e2 0x68c0a843d19172 0x17143528ed5139e 0x1bec5af8b870c0e)) (q (w 0x22d445c88bb14c6 0x12a44f388a71156 0x68e23a8837100e 0x22ac37d846101c9) (w 0x118a072c849116a 0x1bec3fe87ab13ce 0x39445d80590952 0x178445588b51092))) (q (q (w 0x1612072c6331162 0xf44071c6fb01c6 0x86c12a899288c3 0x153425983cf043e) (w 0x161406489530e2e 0x22d40d982350df6 0x229c230821b9176 0x82c38a4255916a)) (q (w 0x22ac1b588af0b0a 0x3cec096880e8417 0x22bc312820b1176 0x22ac45a884904aa) (w 0x4b645388b30366 0xe7c3ef858f0e21 0xa6c19e8ed5086a 0x279c5af891d09ee)))) (q (q (q (w 0x1e6c19e420b8952 0x363c31c824e84ab 0x18d436388a71166 0xa6e2a886ae849f) (w 0x5143d78e831b1d 0x22ec3c3829b1112 0x11d44038837049e 0xa6a127c635114e)) (q (w 0xf5c6bf429b8c0e 0x212445588b51172 0x283a19ec6c70bc2 0xdae16d8a1d085e) (w 0x1f7c268858d0cc5 0x111427a878f0ad2 0xcf4181836b115a 0x2224333854f115e))) (q (q (w 0x279c3d584f10286 0x14f409c8a690952 0x1bec42485850966 0xcf62f088ab116a) (w 0x5142a98e830d1d 0x1a22095c8b50256 0x32c3918ea1051e 0xe5427384ed08f2)) (q (w 0x153c1c585691042 0x11d412f812b1112 0x1d9425487ab09e2 0x1bec2c284b3046a) (w 0x38ec1ff412b916a 0x18dc451812b0cce 0x13e42818505115a 0x2124363833d10de)))))) (q (q (q (q (q (w 0x22d437d88a704be 0xeaa095c5e11156 0x3a0c5c9802b0ce2 0x18dc3ca85691146) (w 0x100c42884f90a06 0x1ff42a6814510de 0x4ac45d80610cca 0x279c3d5871b0bc2)) (q (w 0x12cc23a88070952 0x22d437d88490b0a 0x15f2015c24f1156 0x50c44487dd00f6) (w 0x8d43a888a7028e 0x93c01588b3029e 0x30940d9817080f7 0xd8c31d81591146))) (q (q (w 0x13e428181771a9e 0x166c03d886f0612 0x1bec27888a7029e 0x161429e88ab116a) (w 0xac459824f1092 0x1cfc162801280f7 0x21bc27f86c50b36 0x15342dc818d015e)) (q (w 0x68c10d89530cca 0x22cc03d88bb14c6 0x279c3b288070056 0x8d423a858509e2) (w 0x212412f86fb0952 0x93c45388ab116a 0x4c31a80e48027 0x1ee42485ca8057)))) (q (q (q (w 0x39628b8a052001 0xd0436c8c9b088d 0x4ae23a88370aa2 0x50c31284311b1d) (w 0x22b41848087028e 0x84363837d0d1a 0xac45a85950026 0x38ea0a7c8b11172)) (q (w 0x53c45d814d0536 0x22c423a85bb106e 0x22cc45388b51172 0x18e4096414d8056) (w 0x18ec451802b025b 0x1baa0a6c013029a 0x228a0a7c5611e3e 0x53c2ca863b025a))) (q (q (w 0x53401580210202 0x21c45641018026 0x10fc0a6c0d5025b 0x22244378145131e) (w 0x22d445d829b0cca 0x20dc0b8c021114e 0x1654254847513ce 0x162476387dc82ef)) (q (w 0x279c41b87f702e2 0x229c2548475094e 0x3bda0b8c8bb116a 0x5c40bb41a3870e) (w 0xac45980130202 0x1c42015c62b0027 0x29a433184791d0a 0x18bc00941018272))))) (q (q (q (q (w 0x21c22f8a8a82e3 0x9d433388ad115e 0x50c428888908ae 0x16544598021028e) (w 0x5c4455802b114e 0x96a043c0131a96 0x228c19788af08be 0x222431883070a8a)) (q (w 0x14f433a8851028a 0x3ec1338a830eee 0x257c043886f0612 0x4c010805b1a96) (w 0x22ac45888a71166 0x8d438b84a913ce 0xac0b884751052 0x214422b8060810f))) (q (q (w 0x2a2a0bbc1470286 0x53402c421b845e 0x4b401b414d8042 0x222436c855109f2) (w 0x53422b8851028a 0x22ec0bb886f0436 0x12a43e389e7010e 0x4c01088a71156)) (q (w 0xac0b885951166 0x622009c0130c5a 0x294c12f8ea10196 0x29a43f382350eca) (w 0x1dc454d402b8272 0x4b60e488a2810f 0x73a0a6c1791145 0x71c451417183f2)))) (q (q (q (w 0x5e610988a282ef 0x228a0e3c1f90c7d 0x83445141c98422 0x8360fc875e839f) (w 0x228a108c5331145 0x2694451417382e6 0x86e6c888a28427 0x2e42117ce491145)) (q (w 0x7e42ee424f83f2 0x9d634088a284b7 0x228a147c1f914f1 0x7e4419429b925e) (w 0xd060fc877e867b 0x228a1b5c1f91355 0x7e403541298252 0x2ae0fc80aa80d7))) (q (q (w 0x23a14ac2951145 0x28ac451408f83f2 0xe1e2a088a286fb 0x228a036c06d1145) (w 0x4dc45140e781ce 0x5fe0fc817e826f 0x4e01080131149 0x1e3c113829102a1)) (q (w 0x9441f981ed070a 0x20a427e850106fe 0x22a423a86f70ef2 0x1b1c45a85bb0026) (w 0x22e445882a50736 0x20ba0fcc5e10026 0xa462dd83dd0e02 0x22a20fcc62b03f1))))))) (q (q (q (q (q (q (w 0xa941cd81f9005e 0xcc41f7402f8026 0x5ec414822b044e 0x7e616784750712) (w 0x2a6c1ca80cb09dd 0x5945018959055a 0x1b046418dda870b 0x1054000438b8d8a)) (q (w 0x34c3904245848a 0xe7e0b282af117e 0x19c44d880470211 0xe7c78e410991d2) (w 0xa2c084825f0666 0x88c25782510622 0x1d943a884750ef2 0x42609c8a69046a))) (q (q (w 0xcbc162864f1031 0xe7e7c184af0622 0xcbc162875d0c95 0x22b21d5c4af0622) (w 0x13c407582c50716 0x1bec5c382a9055e 0x23d43cf825f02ca 0x4c47088fb11fe)) (q (w 0x8d43b284750f9e 0x4e453484a90f56 0xa4c0c0844281d7 0x201c36383150b72) (w 0x606145822308ea 0xc440c081091159 0x1a8c65e84af04a2 0x3ac23a87790d8e)))) (q (q (q (w 0xc56288838a8303 0x22b445f80d30e05 0xb141668881062a 0x262c15781ab0362) (w 0x23b4292890f03c6 0xa9407581811266 0x29a411a87650ea2 0x31447a40eb8272)) (q (w 0x31600988e111f6 0xeac197861b1059 0x21c4994181895e 0x91445680c50302) (w 0x18d407582df0b12 0x4e43f385e1054a 0x1d12017c02f17f2 0x340ec81bd013e))) (q (q (w 0x262c15482ad008e 0x360b286711362 0x262c198815d1e39 0x34474825f0666) (w 0x207a006c22304fa 0x11e42d287230b72 0x32c27684e9072a 0x1f9c11a8765055e)) (q (w 0x4c45440878272 0x21a00dc01b018b 0x594043c8ad0a22 0xb1449c8109110e) (w 0x1a8c1888737197a 0x3ae12f84750ef2 0xbc5fc801b114d 0xbe04f82ac8037))))) (q (q (q (q (w 0x1b1200dc62b0035 0x27e6528427193e 0x328444684050725 0x18642ff888682bb) (w 0x22e427b83588303 0x6e319801a8357 0x23d20d8c1411111 0x6f648188ff0896)) (q (w 0x1e843c883c709b9 0x13c42dd802a83c7 0x6ac1ac88b5115a 0x22e445888a70736) (w 0xae00d82a50026 0xac00d80af1165 0x2be28882da8057 0x24c2015cd8f0055))) (q (q (w 0x24ec49f890d07be 0x9f623a88070f9e 0x2e1c33183e506d9 0x23d447e8b0f169a) (w 0x11d43e7890511fe 0x129c3fb813914d2 0xad615a893285b7 0x14f432287e90dd1)) (q (w 0x44023857506de 0x12c42458675047a 0x1f1c3d586630cbe 0xec09c8a690952) (w 0x17ac304860b0c0a 0x4625387f707d6 0x23d447c82bb11f9 0x8f647d890511fe)))) (q (q (q (w 0x29fc39782610fb1 0x80c0ec800f0577 0x16fc30182c70762 0x23b404681650b76) (w 0x1bcc3e088eb11c2 0x1de4152801311d2 0x1f9c11a875108ea 0xac00d813914d2)) (q (w 0x241c3218b26811b 0x23fc47e8b0f0f9a 0x21a16fc2a511f6 0x21fc0848165058a) (w 0x1de449d8931001a 0x29a412f876508ea 0x1fdc015808d05be 0x1d4409c87e7094e))) (q (q (w 0x1a8c009801b046a 0x24ec3b68cbd127e 0x23416f84750ef2 0x1f9c25387f70056) (w 0x6c11a87510272 0xddc4c5400d8026 0x97c3148165120e 0x3eec7d98a70810f)) (q (w 0xb640a881630c0a 0x88c18882510406 0x21c49983a5149a 0x18a419783310666) (w 0xb7c00681b30e9e 0xa94009808d04be 0x1d4423a88070ef2 0x4e43f382350eca)))))) (q (q (q (q (q (w 0xac00d84a70fee 0xb7c470400d8d8e 0x1f9c11a87510026 0x6c25387f70272) (w 0x1134471408d8056 0xf9421c844f00ea 0x2d3430083b1072a 0x23b447981651536)) (q (w 0x201c47486f311d6 0x1f9c11a875108ea 0x6c25387f70272 0x426006808d0056) (w 0x4c49d80eb021d 0x6c23a8779054a 0x424006808d0056 0x6cc043841e81d7))) (q (q (w 0x3408480eb04be 0x1d443b2802b011a 0xae3ee800d846a 0x92043c3cf1dbd) (w 0x18e4006408d8026 0x3ac0e988aa81d7 0x31423a859b0446 0x34015808d0d46)) (q (w 0x3645a88a7054a 0xa942b08f2d029d 0x1004015c00d0036 0x279c1b48496811b) (w 0x180c36987810c0a 0x14f430287d681d7 0x3ac197864b105a 0xd2440382d881d7)))) (q (q (q (w 0xc442578475058e 0x206a084c76d0446 0xb2c41b8f9d098a 0x12bc23a845d08b6) (w 0x1db4111872d0622 0x16ec0fc410f8c0e 0x229c45488b11172 0x22d4009800d0d8e)) (q (w 0x7e625c8826829f 0x212418b83d106c5 0x13f419886db1156 0xe6c45c8375076a) (w 0x6ac45983590ada 0x4c453801b1152 0x34152814f0b36 0x1e7c071414f916a))) (q (q (w 0x2340a7425f91ea 0x4162888104811b 0x53c01586390b29 0x3ac45542d98036) (w 0x23fa16fc8a9116a 0x340a782d904be 0x3ac20b425f8026 0x125c20d804c81d7)) (q (w 0x2c9c71286051252 0x3ac49d8fdf121e 0xb6412f84a70fee 0x162400688a70026) (w 0x2340a7802b0b2a 0x19ac016402b8036 0x229c23a87791152 0x1692016c0130056))))) (q (q (q (q (w 0x190c4988169073a 0x15240dd80c11816 0x1c411381170702 0x4e43f382350e2e) (w 0xb2c16383370c32 0x13623a87790bea 0x3c6a046c02b1175 0x190c3f08931054e)) (q (w 0x45c68783810332 0x1f9c11a8717009a 0xb1c19b86190272 0x22d423a87790bea) (w 0xb435180c5011a 0x13600d800d114e 0x145c31c81e31f59 0x15242a1854d0c8a))) (q (q (w 0x1c408b8d0f0702 0x12a43d586190d46 0xcdc0bd82c7116a 0x234006802d009a) (w 0x13600d88a7018a 0x1cdc4a089071271 0x8d43a888b50446 0x134062802b114e)) (q (w 0x231428b40718036 0x27cc2f880451f76 0xa9c456858f0956 0x4143c5873302c6) (w 0x544383870f0406 0x250481a89bf122a 0x74c19883330596 0x60434787510fee)))) (q (q (q (w 0x129c25783110e6e 0x229c0068475046a 0x6c01686a30056 0x31411180710b36) (w 0x22ca006c8b5009a 0xae45d88b50702 0xc22016ca8b0019 0x214444481bf0282)) (q (w 0xe6c0628aa10e0a 0x1de445388b9054a 0x116009802d08ea 0x2a1a026c4f7037d) (w 0x35cc12e82a700fe 0x8d43a881210c52 0x313c2e44071858e 0x6b410c89b080ff))) (q (q (w 0x306208810c811b 0x34075c05b0175 0x16c4af4045808a 0x240c49a8126820b) (w 0xd1410e89c0821b 0x37bc36d82a9055a 0x8d43b284750ef2 0x11602288ba822f)) (q (w 0x18bc45980711155 0x17d419b800d005a 0x6c23a8779008a 0x229a006c0c5114e) (w 0x4c45a88a906ca 0xb600e81b68037 0x1edc4448141131d 0x88c18886dd03ba)))))))) (q (q (q (q (q (q (w 0x22e445388a91162 0x18bc6c78013116a 0x3445240458c72 0x18147d9888880e3) (w 0xcbc45387b3066a 0x4c50b84af0fee 0x31445a8d8f0c6a 0x3f66c780c501fa)) (q (w 0x57c40b83f104c5 0x285c388828b0666 0x6cc36d81210cd2 0x294c45788b30446) (w 0x31445388b51162 0x11435180130d8e 0x49e07e8d8f0c6a 0x6e09380fd0035))) (q (q (w 0xe7a07ec4cb19e9 0x3f413c8009007e 0x22d439b88bb0ac2 0x165400d88a71152) (w 0x11403880190026 0x6631c8d8f0c6a 0x6e6c08c010ecd 0x28a00cc62f0031)) (q (w 0x183c4c94045866e 0x3f611182328147 0x31445a88ab08aa 0x5fa093c01917f2) (w 0x154456414f8b9a 0x6445c84530fba 0x141c266879080ab 0x294c62684230786)))) (q (q (q (w 0x1a8c45988b51162 0x13c423a8779099e 0x1fdc40b87dd0966 0x285c37d85850466) (w 0x6445584550026 0x3144538055116a 0x3b920afc12700e2 0x366417b853f02b6)) (q (w 0x3ffc3ee886f1162 0x22b437d84f109f2 0x22cc45a88ab02be 0x1c4093801900aa) (w 0x3240f3808680ab 0x8ac45d84550df6 0xcdc72b8747116a 0x229c02a88bb0f0e))) (q (q (w 0x22d445584551166 0x3f400c8127018a 0x31445588b508aa 0x2e2c45740558032) (w 0x39fc61a876f072a 0x1eac27885050612 0x22e422a84a90df6 0x22e448e88ad010f)) (q (w 0x49c459805500e2 0x22d400c88ab08aa 0x1154071802a80e3 0x22ac03886a3116a) (w 0x49c00988a71152 0xa4a015c0550032 0x1561118311162a 0x864198845103f1))))) (q (q (q (q (w 0x172c24684a50d56 0x2a2c45c86db02f6 0x22ac453802b1162 0xc2445487b70032) (w 0xac31681410026 0x316545802a80e3 0xb5c16e83330b39 0x1ac413981210b96)) (q (w 0x22ac22b82211172 0x229c00c88511746 0x1c406280131152 0x326316802a80e3) (w 0xc424684511e09 0x8643878b5f0a96 0x4844f382d705ba 0xcd445c895702f6))) (q (q (w 0x4c45588a71152 0x31403888890032 0x1dc03582c080e3 0x1a1a035c2f70a22) (w 0xc3c1f48629050a 0x6cc04588d30be2 0x7544598a530f66 0x190436380bb0c56)) (q (w 0x22a445386a30056 0x285c3fb88b11156 0x6424389970026 0x21bc73f806a80ef) (w 0x17d410c82d480d7 0x1dc060408b8c32 0x279c3bc808b1176 0x229c4ab847502ce)))) (q (q (q (w 0x6445580131152 0x3445280c500d6 0x21ba035c02b00e2 0xb1416a812b0362) (w 0x18642fa8219043a 0x22a445380771176 0x4c23a87cf0ef2 0x1ea40628df110a2)) (q (w 0x644558071090e 0x1de03588ad1162 0x11bc3158a13006d 0x7cc31085790a7a) (w 0x1c401580190176 0x5bc2d24037914e 0x17d41de81fb09e6 0x22ec30c804504aa))) (q (q (w 0x37c44288077006e 0xac320800d018a 0x22c445588a9114e 0x1f3c3bc88ad1b32) (w 0x4c50b87c508ea 0x1ac24389970f52 0xef41df400d8032 0x36064800c8027)) (q (w 0x35da00cc2d703bd 0x1b6448a402b8f1e 0x6c37540379122 0x1ae186800c808b) (w 0x12c17681cf1b79 0x3682038c00d06ae 0x170c6c580778dfa 0x341ab80710306)))))) (q (q (q (q (q (w 0x157455c85aa8117 0x31600683610b66 0x1c4420983430d0d 0x5843ce81ed068e) (w 0x251444d893b056a 0x11d43bc88db1266 0xeca064c487132e 0xc9c29e832f170e)) (q (w 0x4043028253093a 0x11d43e7858b0f3a 0xf045c340fd801a 0xe240f68b5f024f) (w 0x235c49b88971216 0x1f3c3bc84e301fa 0x25d451f40fd88ea 0x14f42ac803918ea))) (q (q (w 0xf9423c849d156a 0x1e74388865d0c0a 0x6a409c8a690b16 0x19d434c82a11162) (w 0xbb46d085ab0012 0x32407e831f023a 0x3436381a9018a 0x3260d588ac818b)) (q (w 0x1b1c13e88a9018a 0x5b42fd8d04818b 0xd8451d85b30aba 0xe2207ec00d0236) (w 0x363c0624127824e 0x5dc0258bf90116 0xb5c0b540c5801a 0x4840bd81ed0456)))) (q (q (q (w 0x182c4498685065e 0x3423a87790c0a 0x8ac26a81f08257 0x4ac2158c81117a) (w 0x1efc5cb8187002e 0x265c23a88070b76 0x5e2c584870ff6 0x225c485812703d9)) (q (w 0x22e41ba801711ae 0x36ec23a87cf0ef2 0x13f40ce4017801a 0x5845af81bf068e) (w 0x226c1ec82b503da 0x236c4878933128a 0x11d43e78779002e 0x9f44548487132e))) (q (q (w 0x363c0068dbb0d8e 0x5e5fc808b018a 0x17bc29e83e51cb1 0x24dc49c86070dde) (w 0x94c34d81010b16 0x121c3fd811b0276 0x316006813914d2 0x40649b82ab1299)) (q (w 0x250414b8a890f2d 0x11d441488d9127e 0x4ae15588ba824f 0x4ee49c818f1215) (w 0x25120a0c8b50256 0x504444415f8202 0x363c0d488b3018a 0x23ec1288f9c818b))))) (q (q (q (q (w 0xaac62c828911ae 0x20dc3bc83751176 0x165c2aa416388ea 0x102423c8163056a) (w 0x57c0a088890236 0x363c062800d024e 0x31600681a902ee 0x298a0b1cd7b0019)) (q (w 0x4ec23a88070b76 0x2a7c27e80a28277 0x2d7c2ed816104ae 0xad434d8597077a) (w 0x236c4878933128e 0x11d441b87cf0276 0x4e45348487132e 0x25148038b868147))) (q (q (w 0x58c44480a31226 0x11d43e788b31b1e 0x4ee5fc8017018a 0x42e144810b0499) (w 0x46c4448a291151 0x1de4085832f0652 0x3409380c508ea 0x5c09d88b51172)) (q (w 0xd5c0c9401797f2 0x1022062c00d032a 0x35e419682110172 0x39c00b413b801a) (w 0x4ac458416380d6 0x9ac0064169916a 0x5b6138800c82d7 0x320b7c3510019)))) (w 0x714006417f86b6 0x303 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,995415378846400626),(5,963884132261617799),(6,186),(7,517972787932028935),(8,2821200816280423372432259080343209993952444462),(9,1837662170402906137),(11,74962256289210712449769518),(12,307045703770550168085833588783),(13,76473745551076383328977010),(14,14161666199),(15,842273745229897842),(16,1581239),(17,113648325319807451179917368),(18,1117024661869609007),(19,896319142465953906),(21,25390246441301327309316143),(22,5132066196407472388682942389018738),(23,11437233557519047376915),(24,8120926288),(25,75264487744113822135902359),(26,126456119214201),(27,1135020366264729678),(28,1117024662808887388),(29,109412029908202684592807978),(30,139102583791803),(31,14698537099),(32,9335169477575625416760),(33,990912328974418034),(34,76473745587107379572523122),(37,102815948431406),(38,1139477232017219640),(39,1121499123834839191),(40,6825804271210400849968),(41,1135012669683376192),(42,9187451388354644942895),(43,102816619053134),(44,16913219664),(45,139104395567159),(46,8338914727844826472562),(48,16912711760),(49,69520835506133846121111594),(50,11807051219843796574255),(51,8338910223695779127410),(52,7261870225915882372859095769604143),(53,59),(54,8707705471039519727662),(55,9187577556224219463794),(56,626472622134709629915526750254),(59,5132043911671826842771677682745459),(60,1058467423098429554),(61,136355549659224),(63,36271907132028932963270696),(64,12618608887587232473170),(65,941321049181347888),(66,79724190687278),(67,74961333740280115494740047),(68,1117024664419754118),(69,626472622134709629916264947758),(70,91277847448042775972798509),(71,76473192036149335736811567),(72,7342801794834034060705374474338346),(73,846779546632380530),(74,93696215596118192817561625),(75,544997682688041007),(78,139104395862189),(79,9187564028380088311922),(81,343045836792533033898763588147290380787741),(82,15533194368767754649647),(84,75263233198863280224198671),(85,626470506292979724547169083439),(86,134704738541683),(87,1121516718168154259),(89,37783359595007339110342716),(91,76169078846690581281251389),(92,950359589014364275),(93,139104932995244),(94,111834272426527463511351346),(95,9335169523759611019379),(96,9335174030109829611634),(97,68723839049754),(98,9335174029558597124142),(99,76171477238713925323776114),(100,1117024663346086070),(103,15090877872899011051560),(106,193519885615129),(107,8486470661086244921458),(111,8486470661088258187378),(113,9335173960283995111503),(114,1135043455740411933),(115,136902150144046),(116,1657386792527913033),(117,139104932995127),(118,14315236417676849348655),(119,128657490829387),(120,9150666042132076609590),(121,193522167373904),(122,9335174026259458310258),(123,1121499123834781831),(125,193530690732124),(126,9335169514414970069149),(127,47834259308566),(128,623996741686690534649171370026),(130,139104395132983),(131,7505115550092805134704699698167858),(132,37783101313562659279790127),(133,435603305209026176933056928494870317588540),(134,623996741834759925529190072370),(135,37783138229571553614815279),(136,626472622282310626644432740504),(137,23623073872),(138,623992510040907897224212086940),(139,2535583470432600512978176665026598),(140,138554572505232),(144,4362567728),(145,869298094323687600),(146,1585335796432035869),(147,5111781310923889784488783468453994),(148,986391134677852206),(149,9297676989236350083114),(150,129205167022126),(151,846779546564911218),(152,1139547609016713330),(153,9335110950026084720754),(154,842273747042017394),(155,6383339152709354840110),(156,420),(157,579422134675060176569446064174),(159,626472924402940925382088851629),(160,623994323835438614958372634653),(166,100616522227758),(167,9187519004480523280431),(168,222104838832168),(174,5111783787106052186673450977951859),(175,623996742056120814831286444074),(176,13208413748962376736809),(177,72544035665546090357088302),(179,35737282355225),(180,9298240003511738523690),(181,12282405043),(182,12148170899),(183,12953559221),(184,1053936882281431087),(185,765704855117422638),(186,1135043459901522009),(187,102815813951534),(188,11476787246),(189,4362567736),(191,16980091061),(192,15772000427),(193,9334894774494520754291),(196,61484056442545548688442607980019204146),(197,623996742055949712130306867288),(199,68727060684829),(202,9335174029558597247157),(203,9335169526510470668403),(205,9298276030114096889970),(209,15053083660431359811636),(210,21542699088),(215,4237642504136466491769222900821201007961079848),(219,626472924366146531821647741042),(222,9150666037733089796160),(224,138555109884056),(225,307043890308155370335036063782),(227,1080992568866095151),(228,11476983854),(229,13577348635934797389903),(230,463918595677175822),(232,12766200854579914702939),(240,1035946124077359225),(246,1441218405574606903),(250,34155954825249060334985233),(251,9335043359741347110937),(257,11142342363015744405542),(261,309521584033727994707084697642),(262,8486326530504804843567),(263,869293696008552600),(264,6899902023371278147630),(265,824256598612434990),(266,792727004046802990),(269,968374537145081902),(276,623996742056138868812214173756),(278,131954281414712),(279,1121502422705184814),(280,136343267500057),(281,508950743660109872),(282,432),(283,130304208887976),(284,63140865398124028405534711678618968136),(285,311),(286,60152678570769512973758263831053623360),(287,9150553435095270170681),(290,76473745627646373356224626),(291,132503232192657),(293,1121523864993988632),(295,8486331036855090610223),(296,1441214007528054825),(298,4612199477169258881094),(300,1020098864315165356647541768236),(301,8486470650642897723439),(307,7896026202250874249295),(308,34456636623030742931537938),(310,100617461899411),(311,8855364959031532199984),(313,5302231054),(314,6936818037214422122542),(315,102816619585650),(317,102816350888050),(318,74962256307231159883890794),(319,819754100241612915),(320,14020088508102268690461),(326,14315155337492139024463),(327,8633918497493259206703),(328,4464621029226359414840),(330,9334894775041994407982),(333,6899911046514189877294),(334,117660697419921),(335,409870998612090894),(337,7600927852064342925327),(344,9334894775044209459368),(345,36271944012010681358884912),(346,8855491124144945102947),(347,12322933991431280402446),(348,824256599686324359),(349,33798608172834084827045338062267115496124772057094),(350,1098996516981465202),(351,968390482211733654),(362,871547569503648999651615768601),(365,343044507442832884516120419868255384502322),(367,76473745650151175809286191),(368,842273745968218226),(369,1017933926738837618),(370,2535600813684069037527286506037300),(371,1053963273782313099),(373,7121285479051029528691),(375,76473745551076932749303922),(376,9150454358104304099480),(380,106115288629401),(382,968390482010407065),(383,1139531116141191322),(386,1558295504352788506),(387,1139514067938369561),(388,16644243545),(389,120410953375858),(392,62126769504303),(393,465521978768795551508016021619),(396,136352328237116),(401,9335174024612539981938),(412,1121520566727778418),(413,136352328294582),(414,8633923006042299793455),(415,1139531664957284466),(416,8634062628076712517679),(421,1810520),(423,37478951172067865624117276),(426,896306371543924375888534757391),(430,1121499123901980838),(435,1017931725836279922),(437,1053939631060500527),(440,1080990368231374936),(442,8121098313),(444,842271545871089778),(445,15705333875),(446,842267148361449518),(447,175926222979120),(450,1022603459960624828984276213807),(451,6936818029516498550830),(452,66524816007216),(454,131955220938840),(455,136352126910529),(456,138554572914844),(459,47834058006550),(460,102816619323506),(461,136352328237113),(464,76473745627640326176055410),(467,212949263467218823329530314758),(468,4206335084793312657414),(469,626472923406798690316500607023),(470,138554170466413),(471,1121515066619011186),(476,139104664330354),(478,193522435743821),(479,15054128499940607492121),(482,34760565381073707878440974),(486,8634067138824708964486),(489,9150553451042148909206),(490,579425459663894030720105799722),(492,9150666030035837517881),(493,1693419988130136120),(496,9150666050928169386086),(499,869297544567668850),(502,8634067138824709456076),(505,1693419988130267192),(506,117659959230487),(508,106394143082208534408863823),(510,68723839205421),(515,8670960626972531286130),(516,8634062630277010899082),(517,106393552768345844042571855),(519,1630361895557537869),(522,76473745605122327905419378),(524,120410684416114),(530,134704335839346),(532,1657386792527724592),(533,1657386792527921232),(541,1135024764311765072),(542,68723839205405),(544,4464621029225755238425),(548,8486470663288824971398),(556,138554573013198),(562,9187451427393482580082),(563,871610737132287133914820698191),(568,13577366650333239771216),(569,131955422773392),(570,413),(573,30790016974870),(575,4169450606598894059600),(579,424),(580,396364601333694486),(582,753752),(586,1017928977057505394),(588,842273746773524594),(591,1139534964968824946),(595,416),(596,428),(599,62126769537071),(605,1117024662808625240),(608,124259646742642),(609,124259109585010),(610,7707625170669437038695704552898632),(618,9150512907648506642489),(629,1017933926738862194),(637,9335174021861613166706),(645,968391028141899890),(649,563013732679901276),(651,720976),(652,1121520564580032626),(659,8154429267762761384050),(661,69291121041790809157195973726378098714),(671,517972787932479526),(675,1121499123834757255),(681,37480131907821365445066780),(682,63779392733266),(688,1139547610090455154),(691,70730241089731879131857010),(695,106394770402106484743864407),(697,986407080079450226),(698,12765628834750780792858),(703,1099002568590942322),(706,753744),(707,37783101309053563637989424),(713,9335169526508390031475),(715,9298239943588489093232),(716,842274297670066290),(719,1099002566443196530),(724,846779546565165170),(725,626472622134709627167352127603),(726,114852565094406983399596061),(728,626472622134709627167352168563),(730,132503701987442),(731,9298280536463375671411),(736,131954281414705),(737,1139516821147631786),(739,36271648864101102147436584),(746,1121511768487010418),(755,986406527370879090),(764,8670816494190054449266),(768,111225787599529898595065903),(769,1441214007528095791),(776,102814740209692),(777,193521630543889),(778,8486322008206566809616),(779,986406526230118514),(787,409871001766641678),(804,1121520564311597170),(805,1139547609687883890),(808,544999334170386520),(810,1974350),(813,623997044287575753677247668339),(819,6107562013),(820,26391433527334),(822,968374537346556018),(824,463901001410535438),(834,6936818044912748806259),(841,1139543209829310579),(843,106394770402113085169139856),(845,7505115550093174195750185911320626),(857,1017933924591100018),(859,8634062628076712550547),(861,193521630511183),(863,463901001343385614),(868,990912328974811250),(870,1121514516997619865),(871,851280397144834163),(874,842273747041992818),(875,579422134970316159343226077299),(877,4362534960),(878,544997684231667760),(879,130872972157190267312922638),(880,8634112159971267207218),(885,1139547610090717298),(890,9335174029561080242357),(893,7584022607),(894,1103481976277581939),(895,9187464955233519591538),(901,222652312666118),(903,224853617901608),(904,58830449360938),(910,981904029939548275),(911,216057524879400),(912,6125438744705404038538038238920710),(914,108202698242195238399959087),(916,1139547605325471858),(917,7969961829223347151000),(925,9335174016363585175666),(928,3186987),(932,132505379938449),(933,1914056233065988110),(934,105565331071033),(936,3547439),(937,14020088509751939129436),(938,3186995),(939,1139547609419292786),(945,255041945181199821217651351566),(946,3547447),(947,1139547609688113266),(948,8670956105778502656114),(950,544997681681326127),(951,986407080079573106),(952,8855473096552094556231),(953,228706002632783),(954,108202661326189092844003375),(958,986406525491798130),(961,108208011521560239842902054),(963,131957099831405),(964,35738154885145),(966,100616656707630),(967,222656742391880),(969,70730241089747271422132338),(973,8389353560),(974,517973337956999210),(975,1080977173152145472),(977,17531121683048928624328710),(981,3514703),(982,69521277926230652866912298),(986,1139544862318100653),(989,9150553435097082110009),(990,3514711),(991,108203325485551235583762470),(994,3416411),(995,3514715),(997,131954281414716),(1001,868398),(1005,136354006147224),(1006,1892398),(1010,1504264403250921486),(1011,3449191),(1018,3383659),(1019,3416427),(1021,3481963),(1022,8389353552),(1046,1139547610761625714),(1048,164380478373928),(1052,12322906976431257542670),(1053,886401642377635721902182555727),(1056,124258908258418),(1060,16107814993),(1062,891425033308082321392344514600),(1063,981870490338172944),(1080,59487983428382150590640564383324520527),(1084,8080516178031825715357),(1097,1139540460647653546),(1129,1612345298024603689),(1166,8120885328),(1194,14832836817),(1196,3383655),(1197,2941249),(1199,139104395559032),(1203,103366643605651),(1204,3547457),(1205,1139513521673158810),(1210,119311441690777),(1214,13872496542763753201752),(1217,139104932995253),(1222,1080990364070625361),(1227,3481959),(1230,6825804264613263974447),(1238,1585335795895197775),(1240,11142297321521979711530),(1242,1441214007528063023),(1246,1085473625619234989),(1252,11437526296992653131814),(1254,1135043461982617785),(1266,121510397894811),(1267,3514721),(1268,8670960626971792859293),(1272,3449143),(1273,224306345467980),(1274,707150362641645626),(1278,102814874558598),(1280,3481903),(1282,8389263389),(1289,139103053766856),(1291,3408064),(1293,3416445),(1296,1121496924475826326),(1297,869297544769192109),(1298,1139516821147631770),(1299,103366643826827),(1306,3383631),(1315,100615582834826),(1319,13208413754460270542886),(1321,128650578813027),(1327,3481969),(1328,13651396827605965365330),(1329,13577938677313427849320),(1332,3449203),(1338,102816753819802),(1342,1918659564040838266886),(1343,32340684347767820887670790),(1345,1693419988129865753),(1346,138555109056627),(1349,1974318),(1354,83571004350519),(1357,13208332681418425950255),(1358,1892430),(1368,9187460452737296728210),(1370,1139531116342493384),(1386,131955220938833),(1389,1139544860908855483),(1397,13577366650333239574576),(1404,118211594494102),(1405,120410617782426),(1407,1135043461982617789),(1408,134704738697353),(1415,8634112159971199967296),(1428,100616656593031),(1443,68725584314442),(1444,1441220604597829661),(1446,13356005721448725102666),(1455,193522167308361),(1462,102816485187731),(1466,1085473625149415596),(1467,132504104632497),(1471,118761685926023),(1475,193521630543951),(1481,79170139185167),(1489,113259361722383),(1498,1058466873409683661),(1502,986403780672577675),(1515,1842040971433844776),(1523,1139540462862344379),(1525,1139531665762771132),(1530,1040449725516660871),(1532,1925166),(1550,9335151508261589835914),(1576,106114953125934),(1584,1139516821147566234),(1594,118207768879242),(1600,13577348635934797389872),(1616,136903762043084),(1618,136903761952921),(1627,1139539913106481325),(1628,1139547609687875765),(1632,819738705199775883),(1636,138553096110173),(1650,1441220608355999797),(1665,13651153627726985224245),(1693,9335174003719671251113),(1701,139104932995265),(1705,106115490054193),(1721,1747432393037717551),(1723,1819489987075645487),(1724,102816485294234),(1733,103366643761299),(1735,1695790),(1740,126457662332999),(1744,9335151511563211866284),(1748,7969961829223346929810),(1757,1139531114798727325),(1758,1139516821147680944),(1760,6174736449),(1766,136353804386393),(1783,175926223011896),(1792,13208386729564038815782),(1800,9298194954321929101383),(1802,101167351849095),(1811,819740354534367366),(1818,968375087236792473),(1824,842273747646120104),(1835,4612194984015327518780),(1836,990912328102273181),(1837,1058466323049701515),(1850,842273747645841542),(1857,131951059410991),(1866,12953559227),(1877,8486430115490425069607),(1879,1139544861982597307),(1886,824242854582960266),(1898,222659493994568),(1902,747805852612901954708832616486),(1908,139100906021032),(1927,13872496542763753201720),(1931,891425031574052344718489354278),(1946,7261399777570449922909246547361830),(1949,16913219677),(1950,1135043460169924701),(1963,9298239962828331688015),(1973,101717107900569),(1975,1139543211641364653),(1985,139104933027954),(1998,4612104892779514535976),(2014,936862535504150543),(2018,108203104088588605979025455),(2026,9335151511563211907253),(2028,15975961310911032246286),(2052,1135020366264770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573160 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32096c12d0019 0x47c006418786f2 0x47608e800c823f 0x3208dc11b0019) (w 0xc7400641938642 0x676192800c8333 0x320d5c3290019 0xc9c00641b18656)) (q (w 0x6ee196800c8367 0x6e20dfc06b04c9 0x9dc00641b980d6 0x12e025800c838b) (w 0x320bbc1770019 0xd4c00641cf86ae 0x75613d800c83a7 0x320eec31b0019))) (q (q (w 0xc7c00641df86be 0x79e03589f483c7 0x320f8ca230019 0x125400641f394ea) (w 0x886513800c83f3 0x32113c4990019 0x32e4006422b996e 0x97627d800c849b)) (q (w 0x3212fcd8b0019 0x2ef4006426397ce 0x9ae28c800c84cb 0x32138c2eb0019) (w 0x318400642118422 0x9e603587a284ef 0x3213dcdbd0019 0x36ec00642859a76)))) (q (q (q (w 0xa4e720800c8513 0x3214bce5b0019 0x167c00642a192ce 0xaae2d4800c854f) (w 0x3216cc06b1db9 0x175400642dd9d5e 0xbb674a800c85d7 0x32186c5f90019)) (q (w 0x2db4006430f8b86 0xc5e035834e862b 0x3218dc9bd0019 0x1844006425b84b6) (w 0x446088800c863b 0x3218fc9fd0019 0x9d4006412f825e 0xa3e147800c84eb))) (q (q (w 0x32190ce590019 0xa6c00643258daa 0xc9e342800c8537 0x32194cadb0019) (w 0x21e4006432b8d6e 0xcc6449800c865b 0x32199c33d0019 0x16d400643358682)) (q (w 0x15e02b800c866f 0x32094c1290019 0xbc4006433d9dd2 0xd062a3800c85e3) (w 0x321a3c35d0019 0xb84006404f809e 0x7e00f800c85c3 0x32013c0270019))))) (q (q (q (q (w 0xd9c00641838306 0xd461f3800c869f 0x321a9ca250019 0x3dbc00643578ed2) (w 0x19e033800c86b3 0x32005c00b0019 0x2ac006403d807a 0xd6e6bc800c8157)) (q (w 0x320cac1950019 0xa5400641338266 0xd762cc800c852b 0x32047c08f0019) (w 0xe1c006435f86fa 0xd8e4f4800c86c3 0x39a036c06d0019 0x39d400640e780d6))) (q (q (w 0x3de07b800c86cb 0x3209ac1350019 0xac4006436792d6 0xda61cc800c8563) (w 0x32049c0930019 0x1ac134400d8626 0x46035801084d3 0x14da035c06b022d)) (q (w 0x18141f286e703c6 0x162c3ce853d0e22 0x1f3c45588b1170e 0x1f4c6c781a908ea) (w 0x6a43e98169116a 0x10a4090879e822f 0x201c30581d703b2 0x5cc3e5416988ea)))) (q (q (q (w 0x9341938159065e 0x22ac0048b870a7a 0x4ec08f811d116a 0x11d43e781831b1e) (w 0x22640c7890c83af 0x11c13c418f9282 0x9e608d8390849b 0x45c0eb8d8f0276)) (q (w 0x5e5fc801702c6 0x45e17181930f25 0x363c08b803d0191 0x2fe42ca801702ee) (w 0x22ec10588b28277 0x6a428e88ab1172 0x16540bb8117115a 0x2fe400b8d8f0276))) (q (q (w 0x15840ee8da08277 0x11c470841639f06 0xa7407f8ad50ee2 0x69c1dd80290196) (w 0x13c436285b90bae 0x11e420c80810012 0x5e40e481dd1082 0x22b44598301045e)) (q (w 0x12c0b1826b02b2 0x12a43de8475100e 0xa62ca8177022e 0x2cc5c385bd1f39) (w 0x22ec4598a631152 0x1f3c45a88ab1162 0x1a8c0148475100e 0x58c1358159030a)))))) (q (q (q (q (q (w 0x363c09d85950096 0x22014c01717f2 0x31e185805d018e 0xb1426a8c5104f5) (w 0x3fe48589131e1e 0x11d43e788290816 0x15fc27584150cea 0x1762ca88b500ba)) (q (w 0x1d9c39d89e506cd 0x1ef423c808109e2 0x324254826b0dd6 0x165402e88ad007a) (w 0xa46c7801717f2 0x20a435d80fe80bb 0x2fac55a40818f9e 0x32657c82bf1426))) (q (q (w 0x22e41cd84f70521 0x3fe45a88ab1162 0x4ee0cc852d0c95 0x31c35084c105cd) (w 0x58e275857f0616 0x10c57d813d0229 0xda021c30b0356 0x15cc27880378df6)) (q (w 0x10c08d811f030e 0x22d417181630672 0xa400b8bf90b2a 0x6f208ac05d1b1e) (w 0x6ac19781ed05da 0x9e423a87791172 0x22a2078c8ad01e2 0x22d445d88b30166)))) (q (q (q (w 0x1a8c0d5832f01ce 0x17408a80f104f2 0x5c5fc80291b1e 0xbcc2c583e0802f) (w 0xb0412982930cc6 0x102410d80e108f2 0x140bb804b0dae 0x4e45348089029a)) (q (w 0x3646e6807a8053 0xa40c9821b0586 0x2240a686c704fa 0x9f4530893e80bb) (w 0x1024014821b08f2 0x22400281770dae 0x402014c13914d2 0xdc0c781750b5a))) (q (q (w 0x64c08d821b1112 0x11d441b805d0052 0xa604481a9116a 0x11541098dcd0a2d) (w 0x15c0e2811700bb 0x22d42ca80890052 0x5c5fc8d8f02ee 0x5cc6e6838c8053)) (q (w 0x1ee044821b0572 0x5d2059c1df0561 0x222401b818f0502 0x46c03d80b30452) (w 0x6740dd821b065e 0x11d441b88b50042 0x5ec587407b8112 0x11e41608663058a))))) (q (q (q (q (w 0x1b5c204832f03c2 0x29a401088b90356 0x16c410a40f18272 0x216042822c8203) (w 0x40410b837f0219 0x11d43bc8085042a 0x38421e8174822b 0x85c4448037021a)) (q (w 0x385410a81010582 0x46c0cc8115058a 0x1ec129816b01e2 0x2240018005029a) (w 0x222001c8b50042 0x71417188b500ba 0xa46c7800300ae 0xe5fc80170b2a))) (q (q (w 0xa617a878d068d 0x56418a826d0295 0x8402580f706be 0xde00b80030052) (w 0x2cc09b8ad50875 0x3dc0a6821b0426 0x4a408e80290012 0xa4196819d0376)) (q (w 0x5c00180371b1e 0xb1432d834680bb 0xd9c19782db02f6 0x94c6c780210356) (w 0x14a03dc0290526 0x85c0f7837f0dce 0x2142c282150a7a 0x53409b82c515aa)))) (q (q (q (w 0x47c0cc83650536 0x8423a877900f6 0xdc6c7832d17f2 0xa402e8293009e) (w 0x852027c0170006 0x240f5814d003e 0xaac324812906e6 0x13c0e2825d0d66)) (q (w 0xc0148037065a 0x5c0108bf90b2a 0x5b42d540039516 0x24200bc04b06be) (w 0x1fec363827d071e 0x5c0d9401f890e 0x2fe404581a9003e 0x307200bc0031b1e))) (q (q (w 0x6cc00b80050dfa 0x2fe404581a9003e 0x5e0018d8f0422 0x22c00b833b0355) (w 0x7b446d401797f2 0x103c172401f8216 0x1ff412b83f309fa 0x1a6c0c582b5128e)) (q (w 0x24a446d859707b2 0x1fec23a88291266 0x7c09c8a69090e 0xde11a8969024e) (w 0x181c2a9803b1271 0xdd43d684fd083a 0x1a6c08386fb170e 0x121c3fd84750f9e))))))) (q (q (q (q (q (q (w 0x13e0af813914d2 0x22240a181450d2d 0x11d43e7814100bb 0xc5a03dcbf91166) (w 0x181c30588df04a2 0x7c01b804f050e 0x8f411a89690282 0xf540af84870ff6)) (q (w 0x363c03d8037824e 0xc00b8bf90352 0x1f3c051805c809f 0x22e45fc805d88ea) (w 0x1ee6c78bf91166 0x25a400f832f0355 0x1fec11e88b9046a 0x1ec5fc8127090e))) (q (q (w 0xc00b804f1b1e 0x2042788b7e802f 0x22d423a8675084a 0xd4401e83611b42) (w 0x12c09681cf06a6 0x13dc5bf88ac803f 0x19d4212808109e2 0x9d40d98155183a)) (q (w 0x4b40bb833b06c2 0x5c45a8475003e 0xcea00bc8b91b1e 0x116400b81ab04ee) (w 0x116200bcd8f0006 0x4b46c7800300e2 0x235401d88d0803f 0x14f4374404f91ae)))) (q (q (q (w 0x19141f980310cea 0x181423a88290c86 0x24a401d890e8063 0xb3c01840719266) (w 0xec49640318712 0x1c401889371226 0x9f41ea8091009e 0x78c00f80370d8e)) (q (w 0x1fec00b81a9025a 0x5e6c78003090e 0x25144898f3d170d 0x1f3c459808b00ba) (w 0xc6c78bf908ea 0x22941c488a8803f 0x97c03b819c806f 0x5c0c1833b009f))) (q (q (w 0xc22c801f17f2 0x72c45840179b1e 0x11d440388b51156 0xf400082630c0a) (w 0x22e46c780170006 0xc42dd842a802f 0x22a445288b11092 0x22d423a88070676)) (q (w 0x11646c780171172 0x31200bcd8f0006 0x6e200fc2770096 0x1d0441c804702d2) (w 0xa343d587fb0076 0x1614254848701c6 0x212445988af0a2e 0x7c45a88ab1162))))) (q (q (q (q (w 0xc00b8d8f17f2 0x29c305824c803f 0x17ac3888011001e 0x22bc52987e5060a) (w 0x22c407388b31152 0x1fec45a88ab01de 0x12a424387ab0f8e 0xc60818d8f17f2)) (q (w 0x66400d80010c95 0xc42b086eb0e52 0x363c5fc8595003e 0x116200bc0170006) (w 0x2a2c00180171b1e 0x13c41298188802f 0x162c2dd81e10436 0x24b449288710df6))) (q (q (w 0x29a424389971212 0x6e04488b50272 0x784276871d09dd 0x22b4129821a803f) (w 0x294c454883b0022 0x6c45888b91156 0x265c01086c704fa 0x116445a8089090e)) (q (w 0x2fe400b80031516 0xa5457f40119b1e 0x86c06f8009025e 0x19c15384330986) (w 0x16540088057038a 0x4600b800317f2 0x6e02580f706bd 0x1704444860500d9)))) (q (q (q (w 0x8cc0ac86670bd6 0x212452988a901de 0x22bc3fd88b11156 0x2fe401084870fa6) (w 0x116401486f5116a 0x5c0088d8f0006 0x14ac3b940299516 0x4d4081832f1992)) (q (w 0x11e400d83250556 0x158403381f901be 0x7140018bf90b2a 0x2a2c45a80570866) (w 0xe00b80110052 0x22ca008c5450ae9 0x5e45a88b10256 0x6e367812304fd))) (q (q (w 0x22cc455803b115d 0xdc45c40299162 0x158409d86ea8063 0x11e54286e08077) (w 0xe0a001c7dd0005 0x3a0c031404b85f6 0x3074056827a80bb 0x13a4224863506d6)) (q (w 0x2e40588005000e 0xd4c01e81cf04fe 0x18d400b40058006 0x4022031c0050352) (w 0x51c01c80e51eae 0x51402e40399112 0xe402e40678352 0x1403180670352)))))) (q (q (q (q (q (w 0xbb41c140398006 0xc0431a805d0486 0x6a4001818102b2 0x6a400280170072) (w 0xe61768326800b 0x90c1c14005800a 0x29409c405d8602 0x2fc0f485aa80c7)) (q (w 0x1b612981b080cf 0x1c82002c0051151 0xb62006c00d0136 0x1de0ec80719062) (w 0x22940b289b104a2 0x28043bc85e11162 0x12bc188828b090e 0xc23a80050446))) (q (q (w 0x6a4007800c80f7 0x5944d8867104a2 0x1ec45888a51166 0xc44111832f0516) (w 0x1de45008005095e 0x22d40018475090e 0x367de88aa800b 0x1ee12b82c70551)) (q (w 0x9fc315800702e1 0x1e13b83530d26 0x37ba040c62b0009 0x2fc19781210032) (w 0x1e7438886050826 0x6623a87790d8e 0xaa419781a900d9 0xc6452981650032)))) (q (q (q (w 0x229445c88b30e9a 0x4e44f888a91162 0xc00280070102 0x1a8c08288a4800f) (w 0xaa2003c005000e 0x29f2036c2570592 0x1c44007860f0092 0x1952024c6bf0f3a)) (q (w 0x9840248a7f0746 0x58454d865f00da 0x22cc45d8a5302ca 0x265c4588a851172) (w 0x4e453489f1090e 0x20445280498006 0x1fa036c007000a 0x19c435f818d035a))) (q (q (w 0x11b40ae805880ff 0x22b42f586050cae 0x36641238439086e 0x1fc3178ba31156) (w 0x2a6c2dc83c91a06 0x22cc45d8a531f8a 0x265c3fd8a691162 0xc04084870272)) (q (w 0x1b435180070c82 0x74c0d94005800a 0x1600288a4800f 0x6a44588d531361) (w 0x140b7835b03e6 0x1b600184871402 0x80a040c1a906b5 0x12bc4da82cb00ee))))) (q (q (q (q (w 0x22a40b280778446 0xa0c03688b1116a 0x280423a8779000a 0x22942f08003090e) (w 0x23c14c8fd480db 0x2044d8408582ae 0x2060b7804b042e 0x98415780a10cc5)) (q (w 0x80c338800f14fe 0x22e404088a90446 0x5947e287bf0b7e 0x22c445a88b314a6) (w 0x121c4cb8a010506 0x229409c8a6913e2 0x1b6002800300da 0x121a040c1650cd1))) (q (q (w 0x18ac036408b8e96 0x26e0b7804a8123 0x2860b781f30705 0x92a051c2490135) (w 0x29636d82c5059a 0x366405188ad1152 0x14fc2dc862f1746 0x1433888b31f8a)) (q (w 0x22c40b28487132e 0x1b404880490006 0x87410c8f348147 0x85c04d8a531152) (w 0xa0c02486a30146 0x265c0368641000a 0x22c40b28091090e 0x260c1cd40498006)))) (q (q (q (w 0x9dc0d882530552 0x4e44f880810352 0x29fa051c17f02ca 0xab40e18261002a) (w 0x257c1cd853f1392 0x260c454821d1166 0x1b1c05182170142 0x55c45881650092)) (q (w 0x27c403680050506 0x229400180910272 0x19c431a80a8800b 0x1260b7804b042e) (w 0x19441e384fd035d 0x8c2dd8a4f05a2 0x59402488b9150a 0x22c445288bb116a))) (q (q (w 0x201c4148837132e 0xc3158475090e 0x2a5401140498506 0x3a0c02e81471172) (w 0x78c0c0808102b2 0x20a445a88b10352 0x124452803908ea 0x8e00280030c56)) (q (w 0x88c128834900e1 0x22d40b2807b0c06 0x178445888bb1152 0x280423a87790046) (w 0x18ac09c89f1090e 0xc3a011c8a50006 0x82410b81a90036 0x6a412f4039840e)))))))) (q (q (q (q (q (q (q (w 0x73c0b286bf0072 0x17411581588073 0x2e1c45c853d032a 0x21bc31588b5060e) (w 0x18d45d188ab028e 0x121c4f38a010072 0x73c00188b10952 0x18ac45a40238046)) (q (w 0x28044f8807b00ee 0x11d424381390ef2 0x279c23340398bc2 0xe445440498f56) (w 0xc45881650046 0x98453f4023914a 0x1fc33b81610cbe 0x4e45348d030d7e))) (q (q (w 0x3f140b2853f0792 0x44a01cc487132e 0x279c33886471daa 0x59429f83c90952) (w 0x340c00b81ad02a2 0x4e453488bb14a6 0x22cc7e288b50b7e 0x22c40118487132e)) (q (w 0x20c226404b8006 0xf94025807503fa 0x18bc45a8017169a 0x22ec52984870ff6) (w 0x8c459853f072a 0x5e00188b102ca 0x10dc0a28a051111 0xe8c32080391726)))) (q (q (q (w 0x17600181650a7e 0x17445a83550095 0x121c3fd80171156 0x22cc29f88bb14a6) (w 0xc45881650046 0x1d3400a82ac802f 0x340c4f8807f0072 0x14fc1e4813914d2)) (q (w 0x121c4cb8fc502ca 0x7f405280308073 0x366421c88ad0be2 0x190401c862f1156) (w 0x16e445d8a530ff6 0x14fc24389971f8a 0x22a445881651166 0x10e4227800c8063))) (q (q (w 0x2d34300867107ca 0x22a401888b50446 0x59429f8395002e 0x22c44598a531176) (w 0x121c3fd8475100e 0xcc2006c0030046 0x64c13f801b0ca6 0x14fa00bc0ab016a)) (q (w 0x64415d40318386 0x3c0fe83890db6 0x4e43f38fc514d2 0x59403d8031035a) (w 0x1c2a01cc2350eca 0x27241568261002a 0x88c6bb807f059e 0x1d4403d8039040e))))) (q (q (q (q (w 0xc40da82350eca 0x4e43f38fc50792 0x13a00ac1650a7e 0x22a400b81cf0306) (w 0x59401881a9002a 0x1b1c45888b314a6 0x8c0018005001a 0x6b412c4005914a)) (q (w 0xc111876d040a 0x8dc5098262801b 0x85c41c8285115e 0x19c0458455029e) (w 0x73c04283270352 0x166c00688a9007a 0x1d4423a837b000a 0x22cc25487ab046a))) (q (q (w 0x1454e88b50006 0x563168004801b 0x88c137400d801a 0x22ac00188b51152) (w 0x14f411b8262802f 0xa8c0338b87050a 0x5c0e78085064e 0xc23a87cf1156)) (q (w 0x18e400a88b5001a 0x1431988a5000a 0x5642480f2801b 0x56200bc6330009) (w 0x85c04d801b000e 0xcd413881a90116 0x6e07787e4800f 0x1eac00d8279000d)))) (q (q (q (w 0xc45588b50952 0x1e002800d0b6e 0x1f9403083e50641 0x12a43d5801b1092) (w 0x144c29e88ab116a 0x4244548007150a 0x142cd88b50f0e 0x22ec00b88b30006)) (q (w 0x1e002862d001a 0x22a4424814500c1 0x166c45a87870212 0x3445d8017000a) (w 0x18b400180071746 0x22940028639000a 0x1e07e8288800b 0x37ba006cbd7077d))) (q (q (w 0x22e200bc2d70686 0x1bec36e84f100aa 0x88c31988b11156 0x1401088a9116a) (w 0xaca011c8490006 0x88c4558849012e 0x22d400280211152 0x8c0e3859b0006)) (q (w 0xe631680238006 0xef416a800d02f5 0x33a006c4a913ce 0x4c10c821d05aa) (w 0x2132009c7790f9e 0x234c38f83470fde 0x1b6c1a48345058a 0x4e43f386a30242)))))) (q (q (q (q (q (w 0x13e31580228097 0xae33d86790055 0xc60fe81ff0061 0x21441278241027d) (w 0x1614370845704a6 0x77c3da853d0cea 0x2ec0a9809d06b2 0x6ea02ac62b0042)) (q (w 0x176204853b00be 0xd045a482c5049d 0x47c08d80091112 0x84454833500ba) (w 0x22bc79d83c480bf 0x1554129847900be 0x8d44b488b30dc2 0x22c452980551176))) (q (q (w 0x8c31588ab0072 0x19e00280210006 0x1e7416286cb02f5 0x3c5c0ad81fb068e) (w 0x1a8c33f871f0fde 0x87410c81390fce 0x17c014406d8096 0x19c129847903fa)) (q (w 0x12c03686e10aaa 0x25a43fb80551176 0x22cc5298235094e 0x22a401186410c56) (w 0xc45580050042 0x1b7a014c0391162 0x1d5407d8d73148e 0xfb40df811f0a7a)))) (q (q (q (w 0x94c23c80a700ba 0x294c15286e10aaa 0x5c45884a913ce 0x8d44b480071112) (w 0x5e01088a91172 0x22a45af82730055 0x12a44f388b90042 0x8c0cb80171156)) (q (w 0x1401c8029009e 0xd2c372402b8006 0x48436d832f0d52 0x65c00b86750056) (w 0xc00280211152 0x13c01488b90072 0x96c00f40178046 0x189c0e68395115a))) (q (q (w 0x1400b88af01de 0x22ac02780291172 0x5e01c88b10006 0x6435382011c01) (w 0xccc129816b0dc2 0x48436d832f0b26 0x8c45d80170062 0x22e400280211152)) (q (w 0x1f9c52988b30052 0x22c4001804f0272 0x1d5407640178072 0x11c2aa80a7037e) (w 0x5c363867719ca 0x13c11a8a5312d2 0xe445880291172 0x8415280031152))))) (q (q (q (q (w 0x6631a8017800a 0xa3a00fc639002d 0x8e001803f06ca 0xd9400482a10419) (w 0x47400440298006 0xe9a011c03f0046 0x81c2de81ad001e 0x88c2d185a70406)) (q (w 0xd1c11f82c0801f 0x22a4267800f02b6 0x3e46982c50042 0x2f412982210051) (w 0x3c456800b0046 0xc44257828b065e 0x844548433116a 0x1f9c11a875114a6))) (q (q (w 0x7c458813914d2 0x5c00180191166 0x1600b862f000a 0x1222005c2f7068d) (w 0x4446c400f89f2 0x46468888b11aa 0x1aa00bc2c506b9 0x4d200cc6db0432)) (q (w 0x1f41d4401f8352 0xa600283228047 0x185c3c9832b1981 0xc602088b88057) (w 0x1400180c105bd 0x9a406682ac8073 0x18b4458806302ca 0x1e243b288b50432)))) (q (q (q (w 0x8d40b383110db6 0x21bc1668003000a 0xc2020c8a9114a 0x140e280390f76) (w 0x257a018c0411152 0x212429e835903ee 0x22b427c80d51b82 0x22a443789e70062)) (q (w 0xff400640318952 0x59c01888bb0026 0xc23a886f1152 0x36020800500ae) (w 0x4e2f781fd15d5 0xafa018c2cd0621 0x94c212847b0196 0x1b9c37283330c3e))) (q (q (w 0x14001805b093e 0x229401888b48073 0x10cc02b88a910de 0xc60018005001a) (w 0xfdc22689550d91 0x61c65083b70efa 0xc2c1a782e31b52 0xfc002843300ae)) (q (w 0x3431780308083 0xc611d8094801b 0xf416e85f30afd 0x12e118886e808f) (w 0x5941e980cb055a 0x229402388b10772 0x8d43b280030616 0x84319803d048a))))))) (q (q (q (q (q (q (w 0x12ea023c00d000a 0x1cac278837112fa 0x17dc33a830f084a 0x11c00082630652) (w 0x22d412284751052 0xf4010862b0c66 0x2023c00d000a 0xa6002864b0052)) (q (w 0x20a445c8a8310dd 0x44433a88a508ea 0x73c010862d0052 0xa6023800d007a) (w 0x2c04039877d0131 0x91c0c387490fb6 0x47c0a48da900b6 0xc2c452857f05c6))) (q (q (w 0xd3c010802b000e 0xcdc6a5803d093e 0x2372003c005001a 0xb14278806307b6) (w 0x9ec12984250e56 0x20a43298675011e 0x11d4131832906b2 0x16546a580070002)) (q (w 0x840018029038e 0x11c0068005007a 0x149c2fe834e800f 0x15cc2038da91c4e) (w 0xc2c00680210ede 0x83c1c14029800a 0xe142c4806e808f 0x1f3c02382c50d72)))) (q (q (q (w 0x8445582ed07f2 0x18ac45a88b105d6 0x2ed42ad80030c66 0xc2c00680291942) (w 0x18ac0038459000a 0xa60068021114a 0x22ac45884411171 0x18ac45a863310de)) (q (w 0x3401088a50052 0x3664424800e8053 0xfd4456862b10de 0x18cc00680210052) (w 0x1c3c0d18752801f 0xd3410f8a1b0b8e 0x395c2c387d103b6 0x13c42a886bb08fe))) (q (q (w 0xc2c08d8da91112 0x3401083350056 0x22cc00286a30006 0x115400780071176) (w 0x4c00d40299156 0x1f5451a87f514be 0x22bc07789ad0f9e 0x22ec45980030052)) (q (w 0x22ac22a800f000e 0x22b427c86fa8027 0x22d4455886f0026 0x166c0078007075a) (w 0x2dd41c140138c5a 0x3cec0e8401b8636 0xfd417181b3115e 0xb1403182ad04a6))))) (q (q (q (q (w 0x165400282ed0706 0x1f1409c89f102ca 0x8445288b1094e 0xcdc5bb8003001a) (w 0x340028013038e 0x4e001800f000e 0x11d43e783090d75 0x4c31688ab116a)) (q (w 0x99c0b181c08053 0x165445588b11172 0x1c00780130052 0x1e0068021000a) (w 0x2ac40db400f8c72 0x104375842d003a 0x18bc0e7864b105a 0xf431a8595069e))) (q (q (w 0x23a009c005001a 0x76006800305e2 0x94c001804b00c5 0x18d40078013003a) (w 0x194446e4029800e 0x36a4278802911ae 0x44433a801d084a 0x22d42ca834f0026)) (q (w 0x1401e86350c5e 0x3c003800d0042 0xb140f883328027 0xc15782ad04a6) (w 0x16411c848c803b 0x741fa80411e76 0xbb40b2878701d2 0x27c445888bb116a)))) (q (q (q (w 0x11d409c8807106e 0x1a8c00980210006 0x1431a85950c5e 0x2294007800d000e) (w 0x22d2009c00d0042 0x1f9c456862f00d2 0x4e401882d313e2 0xc43788b11172)) (q (w 0x22940078013000e 0x9ea003c00d0042 0x98c01c8653058a 0x1874416400d839e) (w 0xebc3ab873b067a 0x141d08007000a 0xa5c63a400f800e 0x1c288830b0ede))) (q (q (w 0x256c54d4013800a 0x15440d2401d80ca 0x22ec44480651092 0xa60078003116a) (w 0x2672015c0490fd5 0x16e43ef86c51daa 0xac3ba87250b22 0x22ec45888ab072e)) (q (w 0x1428e85e11152 0x3c00988ad0006 0x8c3ba400f8c66 0x2124111802b0ec6) (w 0x34406988a91156 0x1784002800f1162 0x22b431980030a3a 0x156c1b1400f8026)))))) (q (q (q (q (q (w 0x329400788b48047 0x229400380290046 0xda475e400f8c6a 0x1c0e28a2106ae) (w 0x18ac0074029800a 0x31d43b7400f8052 0x141858297000e 0x13bc1ca801c8053)) (q (w 0x31c004858901b6 0x143c1fd8023156a 0xa5c458802912ea 0x1418588b501ae) (w 0x18cc001800f000e 0x7407f88ac803b 0x76452800f0c66 0x28043bc82c700ed))) (q (q (w 0x18ac31a801c8047 0x23fc0298b86803b 0xc63bc87cf1bde 0x25643c1830b09dd) (w 0x4cc186832f0062 0xb840ac815b0236 0x2ca416282e9044e 0x24013835d01b2)) (q (w 0xd5c1b4862b0c6a 0x18cc007801d00ae 0x2ed2007c007000a 0xc2c01489750ab2) (w 0x8a00ec007000a 0x11d4243831102ca 0x22a445288b1116a 0x8e2f080030c66)))) (q (q (q (w 0x1b3431980330261 0x140e280071442 0x3dac1ae8034804f 0xa60038005128a) (w 0x2242dd805106b9 0x22c445c88490446 0x9c31980291152 0x15c219800f0266)) (q (w 0x116400180050046 0x1401180570866 0x9a44e4400f801e 0x18ac007402382ca) (w 0x994210856a801f 0x2bc1718187079a 0xce400386ff0616 0x179c0214027800a))) (q (q (w 0x9c0f38187007e 0x147400386ff05c6 0x9e00285950672 0x114288802d05dd) (w 0x142b086eb03aa 0x18e416f4029800e 0x22ea016c0050006 0x22d40168031821e)) (q (w 0x229445480050006 0xb6316800f1166 0x15fc01d82ff0755 0x22a47c182df0052) (w 0xc002800f0b2a 0xc45a8031116a 0x3c45988a9000a 0x366412a88aa8063))))) (q (q (q (q (w 0x9c456862f13e6 0x229407588bb000a 0x178c2568b46804f 0x1e6c1e584c50f1e) (w 0x9c4578f3b00b2 0x1c3c20687f31e2e 0xb1c046809f02a2 0x1f9c50082c50596)) (q (w 0x4e424380191436 0x190407588bb142e 0xb445881650062 0x1a8c45488a51166) (w 0x3c00380050006 0x1401180028033 0xbc4e4402393e2 0x18b445881650046))) (q (q (w 0x4e410c821d13e2 0x22e401280370632 0x6445488a50736 0xbdc07a40198006) (w 0x8e00281c5000e 0x1c06e8567044d 0x22012c005038a 0xc7c15e8def016e)) (q (w 0xb144e6859502fa 0x66c11382e10a16 0x1c33680dd1c6a 0x1192013c005038a) (w 0x1c00281e501f2 0x40c061831c805b 0x24c45d802d064a 0xbdc0058023148e)))) (q (q (q (w 0x3c0e280071442 0xd2005c8a9000a 0x5e316804d002e 0x494105801f1111) (w 0x21243e780171176 0x94456891d08ea 0x1402b84330a3a 0x56200fc8b91166)) (q (w 0x21c17988b506b2 0x1c3368e350002 0x1402b8433038a 0x22b400b80148047) (w 0x10cc23a87cf0046 0x5645c800500ae 0x1de427b80271159 0x22bc45c84750f36))) (q (q (w 0x22cc00f80151176 0x3c00c88a90016 0x47c2f382768017 0x3e005803d000a) (w 0x3c00480db17e9 0x1c00183350616 0x2c01e80050c66 0x8944278584802b)) (q (w 0x5e2438a5f0852 0x413186050286 0x18b456a88b5002a 0x1400381470006) (w 0x185200ac00b007a 0x3f6451a8eab056e 0x10a41ca8813100e 0x6840cf821707c6))))))))) (q (q (q (q (w 0x5644ba839304f6 0xee4302861b05f2 0xca4131822b067e 0x11cc45a801d00f2) (w 0x14010862b15aa 0x51c0018ba3007a 0x6600a80070016 0xb8c06480db030d)) (q (w 0x73c003830b001e 0x2c01e8005093e 0x50c14f8010801f 0x1f14468885511aa) (w 0x3c00084a7001a 0x5400c8595038e 0x51c01080031746 0x2c002803d000e))) (q (q (w 0x85c640898c8003 0x188c00b82f904f6 0x297c24f82fd0c0a 0x22d40a188b9090e) (w 0x3c3178029007a 0x431a86390b2a 0x1c0058147000a 0x184c428400d8006)) (q (w 0x51c00682630a7a 0x11d43e788b5000e 0x600580010c5e 0x360058147000d) (w 0x50c56a800100c1 0x2c316800d000e 0x16ec01585a4801f 0x22e445a8d9902ca)))) (q (q (q (w 0x147445288ab1162 0x2c010800f0006 0x22c40fa88b48023 0x22b445288511156) (w 0x2c010862b0026 0x4e001800d001e 0xe547ec87ed1535 0x5942c480db09de)) (q (w 0xa5c45880c70012 0x14452830b01ae 0x345d18001000e 0x8400780130006) (w 0x178400840098016 0x2600488ad0026 0x460058143000d 0x6a004c62b0011))) (q (q (w 0x9ac0e3800b05da 0xc00380050606 0x2c004800f0b2a 0x1f3c008856e8007) (w 0x58c456800d08ea 0x1400785950006 0x2c01080010012 0x22ac22b80588007)) (q (w 0x34000800310a2 0x3400081188007 0x18bc003800b0286 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h79 h80 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573160 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3813,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1141,Z1892,(R u119 Z2742 119)⟩,⟨⟨Z329,Z3936,Z329,Z329⟩,(R Z1286 u81 81),Z2070,Z2977⟩,⟨⟨Z615,Z4076,Z615,Z615⟩,Z1438,(R u48 Z2240 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R Z965 u81 81),(R u80 Z1649 80),(R u48 (R Z2458 u16 16) 48),Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R u98 Z1936 98),Z2794⟩,⟨⟨(R u1 Z421 1),Z3960,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),(R Z2111 u97 97),(R Z3017 u114 114)⟩,⟨⟨(R Z665 u79 79),Z4122,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1490,Z2285,Z3417⟩,⟨(R u82 Z1009 82),Z1764,(R (R Z2615 u55 55) u59 59),Z3670⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3881,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1224,(R Z1984 u55 55),Z2859⟩,⟨⟨Z472,Z4022,Z472,Z472⟩,(R (R Z1392 u95 95) u123 123),(R u98 Z2152 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u80 Z814 80),Z4161,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1510,(R u48 Z2331 48),Z3517⟩,⟨Z1052,(R Z1796 u97 97),Z2655,Z3726⟩⟩,⟨⟨⟨Z244,Z3912,Z244,Z244⟩,Z1251,Z2034,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,Z1414,Z2200,(R (R Z3224 u125 125) u128 128)⟩,⟨Z926,Z1536,Z2375,Z3577⟩,⟨(R u18 Z1094 18),(R u98 Z1841 98),Z2700,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3827,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1155 u31 31) u55 55),(R Z1901 u97 97),Z2756⟩,⟨⟨Z336,(R (R Z3940 u15 15) u79 79),Z336,Z336⟩,(R u18 Z1297 18),Z2080,(R Z2991 u50 50)⟩,⟨⟨Z626,Z4104,Z626,Z626⟩,Z1444,Z2252,Z3324⟩,⟨(R u18 Z972 18),(R u34 Z1723 34),Z2488,Z3633⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,Z1199,(R u98 Z1943 98),(R Z2805 u114 114)⟩,⟨⟨Z429,(R (R Z3966 u15 15) u79 79),Z429,Z429⟩,(R (R Z1363 u31 31) u59 59),(R Z2116 u97 97),Z3087⟩,⟨⟨(R Z670 u79 79),Z4129,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1497 u95 95) u125 125),(R Z2302 u61 61),Z3456⟩,⟨Z1023,(R Z1769 u33 33),(R u119 Z2621 119),Z3684⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1228,(R u119 Z1994 119),(R Z2880 u55 55)⟩,⟨⟨(R Z510 u66 66),Z4030,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1398,(R u98 Z2160 98),Z3194⟩,⟨⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z4165,(R (R u80 (R Z825 u79 79) 80) u112 112),(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,Z1515,(R u48 Z2341 48),Z3538⟩,⟨Z1064,(R u34 Z1802 34),(R Z2673 u50 50),Z3741⟩⟩,⟨⟨⟨Z277,Z3916,Z277,Z277⟩,(R Z1260 u17 17),Z2044,Z2948⟩,⟨⟨(R Z563 u79 79),Z4059,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1423,(R (R Z2219 u111 111) u123 123),(R Z3228 u125 125)⟩,⟨Z937,Z1541,(R Z2379 u112 112),Z3585⟩,⟨(R u82 Z1109 82),Z1855,Z2719,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3831,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u119 Z1168 119),(R u34 Z1910 34),Z2767⟩,⟨⟨(R Z348 u79 79),Z3949,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u18 Z1306 18),(R Z2089 u33 33),Z2997⟩,⟨⟨(R Z639 u15 15),Z4111,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1455,Z2259,Z3333⟩,⟨(R u18 Z985 18),(R u98 Z1739 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3641⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,Z1210,Z1955,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z3975 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1369,(R u34 Z2125 34),(R Z3094 u59 59)⟩,⟨⟨(R u80 Z698 80),Z4153,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1501,Z2320,Z3491⟩,⟨Z1037,Z1780,(R u119 Z2632 119),Z3697⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3897 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1233,(R u48 Z2013 48),(R u119 Z2888 119)⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1403,Z2172,(R Z3198 u61 61)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1527,(R u48 Z2345 48),Z3543⟩,⟨(R Z1074 u81 81),(R u98 Z1826 98),Z2690,Z3759⟩⟩,⟨⟨⟨Z289,Z3923,Z289,Z289⟩,Z1267,(R Z2058 u112 112),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z585,Z4063,Z585,Z585⟩,Z1427,Z2223,(R u63 Z3266 63)⟩,⟨Z948,Z1551,(R u63 (R u48 Z2390 48) 63),Z3595⟩,⟨(R u82 Z1119 82),Z1872,(R (R Z2726 u55 55) u61 61),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1184,(R u34 Z1917 34),Z2781⟩,⟨⟨Z402,Z3956,Z402,Z402⟩,(R u82 Z1323 82),Z2102,Z3010⟩,⟨⟨Z653,Z4118,Z653,Z653⟩,(R (R Z1473 u31 31) u61 61),(R Z2271 u112 112),Z3341⟩,⟨(R u82 Z999 82),Z1752,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3661⟩⟩,⟨⟨⟨Z186,Z3874,Z186,Z186⟩,Z1216,Z1971,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z3979 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1388 u95 95),(R u34 Z2134 34),Z3113⟩,⟨⟨Z707,Z4157,Z707,Z707⟩,Z1506,(R Z2327 u125 125),Z3498⟩,⟨(R Z1044 u17 17),Z1792,Z2647,Z3719⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3903,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1242,Z2021,Z2912⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,Z1410,(R Z2193 u59 59),Z3220⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1532,Z2363,Z3561⟩,⟨(R u18 Z1081 18),(R u98 Z1836 98),(R Z2694 u114 114),Z3763⟩⟩,⟨⟨⟨Z307,Z3929,Z307,Z307⟩,Z1277,Z2064,Z2968⟩,⟨⟨(R u80 Z598 80),Z4069,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1432,(R u48 Z2230 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z960,(R Z1628 u31 31),(R u48 Z2440 48),Z3614⟩,⟨Z1129,Z1882,Z2733,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),Z1893,(R Z2751 u125 125)⟩,⟨⟨Z330,Z3937,Z330,Z330⟩,Z1288,Z2074,Z2978⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1439,(R u48 Z2241 48),Z3317⟩,⟨(R Z966 u81 81),(R (R Z1654 u95 95) u128 128),(R u48 (R Z2459 u16 16) 48),Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u98 Z1937 98),Z2799⟩,⟨⟨(R u1 Z423 1),(R (R Z3963 u15 15) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,(R Z2112 u97 97),Z3071⟩,⟨⟨(R Z666 u79 79),Z4123,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1494 u95 95),(R Z2297 u61 61),Z3439⟩,⟨(R u82 Z1010 82),Z1765,(R (R Z2616 u55 55) u59 59),Z3680⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,Z1225,Z1985,Z2872⟩,⟨⟨(R Z483 u2 2),Z4023,(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2154 98),(R Z3121 u123 123)⟩,⟨⟨(R u80 Z815 80),Z4162,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1512,(R u48 Z2332 48),Z3521⟩,⟨Z1057,Z1799,Z2656,Z3733⟩⟩,⟨⟨⟨Z247,Z3913,Z247,Z247⟩,Z1254,Z2040,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z559 u79 79),Z4053,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1415,Z2205,(R (R Z3225 u125 125) u128 128)⟩,⟨Z934,Z1538,(R Z2376 u112 112),Z3578⟩,⟨(R u82 Z1103 82),Z1850,Z2706,Z3784⟩⟩⟩,⟨⟨⟨⟨Z88,Z3828,Z88,Z88⟩,Z1156,(R Z1903 u97 97),Z2757⟩,⟨⟨Z342,Z3944,Z342,Z342⟩,(R u18 Z1299 18),Z2083,Z2992⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,Z1446,Z2253,Z3325⟩,⟨(R u18 Z981 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2499,Z3635⟩⟩,⟨⟨⟨Z146,Z3860,Z146,Z146⟩,Z1200,(R u98 Z1944 98),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z3969 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u31 31) u59 59),Z2117,Z3091⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,(R Z1498 u125 125),Z2307,Z3458⟩,⟨Z1025,(R Z1770 u33 33),Z2623,Z3686⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3886,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1229,(R u119 Z1996 119),(R Z2881 u55 55)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,Z1399,(R u98 Z2161 98),Z3195⟩,⟨⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z4166,(R (R u80 (R Z826 u79 79) 80) u112 112),(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,Z1516,(R u48 Z2342 48),Z3539⟩,⟨Z1069,(R u34 Z1810 34),Z2678,Z3745⟩⟩,⟨⟨⟨Z281,Z3917,Z281,Z281⟩,Z1262,Z2047,Z2958⟩,⟨⟨(R Z564 u79 79),Z4060,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1424,(R Z2220 u123 123),(R u63 Z3235 63)⟩,⟨(R Z938 u17 17),Z1542,(R Z2381 u112 112),Z3589⟩,⟨(R u82 Z1113 82),Z1866,(R (R Z2721 u55 55) u61 61),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u119 Z1171 119),(R u34 Z1911 34),Z2768⟩,⟨⟨(R Z377 u16 16),Z3950,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1316 82),Z2091,Z2998⟩,⟨⟨Z650,Z4112,Z650,Z650⟩,(R (R Z1469 u31 31) u61 61),Z2265,Z3335⟩,⟨(R u18 Z986 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2525,Z3642⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,Z1211,Z1958,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z3976 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,(R u34 Z2128 34),(R Z3096 u59 59)⟩,⟨⟨(R u80 Z699 80),Z4154,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1502,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z1038,Z1781,(R u119 Z2633 119),Z3704⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3900,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,(R u48 Z2016 48),(R u119 Z2889 119)⟩,⟨⟨Z532,Z4039,Z532,Z532⟩,Z1404,Z2179,(R Z3199 u61 61)⟩,⟨(R u82 Z906 82),Z1528,Z2354,Z3550⟩,⟨(R Z1075 u81 81),(R u98 Z1827 98),Z2691,Z3760⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3924,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1268,(R Z2061 u112 112),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z588 u16 16),Z4064,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1428,(R u48 Z2224 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z949,Z1552,(R u63 Z2394 63),Z3596⟩,⟨(R u82 Z1120 82),(R Z1874 u33 33),(R u119 Z2727 119),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3839,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1186,(R u34 Z1918 34),Z2787⟩,⟨⟨Z406,Z3957,Z406,Z406⟩,(R u82 Z1325 82),Z2103,(R Z3013 u114 114)⟩,⟨⟨Z654,Z4119,Z654,Z654⟩,Z1478,(R Z2275 u112 112),Z3397⟩,⟨(R u82 Z1000 82),Z1754,Z2594,Z3663⟩⟩,⟨⟨⟨Z187,Z3875,Z187,Z187⟩,Z1217,(R Z1979 u55 55),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z460,(R (R Z3980 u15 15) u79 79),Z460,Z460⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2145 98),Z3117⟩,⟨⟨(R u80 Z710 80),Z4158,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1507,(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R Z1046 u17 17),(R Z1793 u97 97),Z2652,Z3721⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3906,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1245,(R u48 Z2025 48),Z2932⟩,⟨⟨Z547,Z4046,Z547,Z547⟩,Z1411,(R Z2195 u59 59),Z3221⟩,⟨Z917,Z1533,Z2364,Z3572⟩,⟨(R u18 Z1087 18),(R u98 Z1837 98),(R Z2695 u114 114),Z3764⟩⟩,⟨⟨⟨Z310,Z3930,Z310,Z310⟩,Z1280,Z2065,Z2969⟩,⟨⟨(R u80 Z604 80),Z4073,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1433,Z2233,(R u63 Z3271 63)⟩,⟨Z961,(R (R Z1629 u16 16) u31 31),(R u48 Z2446 48),Z3615⟩,⟨Z1130,Z1886,Z2736,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),Z1894,Z2753⟩,⟨⟨Z332,Z3938,Z332,Z332⟩,(R u18 Z1290 18),Z2076,(R Z2989 u50 50)⟩,⟨⟨Z624,Z4078,Z624,Z624⟩,Z1440,(R u48 Z2242 48),Z3318⟩,⟨Z970,(R u34 Z1719 34),(R u48 (R Z2460 u16 16) 48),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,(R u98 Z1938 98),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z424 1),(R (R Z3964 u15 15) u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R Z2114 u97 97),Z3085⟩,⟨⟨(R Z667 u79 79),Z4127,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1495 u95 95) u125 125),(R Z2299 u61 61),Z3445⟩,⟨(R u82 Z1011 82),Z1766,(R (R Z2619 u55 55) u59 59),Z3682⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3883,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1226,(R u119 Z1987 119),Z2875⟩,⟨⟨(R Z507 u66 66),Z4024,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1394,(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z817 80),Z4163,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1513,(R u48 Z2333 48),Z3524⟩,⟨Z1058,(R u34 Z1800 34),Z2665,Z3735⟩⟩,⟨⟨⟨Z275,Z3914,Z275,Z275⟩,(R Z1256 u17 17),Z2041,Z2946⟩,⟨⟨(R Z560 u79 79),Z4054,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1418,Z2211,(R (R Z3226 u125 125) u128 128)⟩,⟨Z935,Z1539,(R Z2377 u112 112),Z3579⟩,⟨(R u82 Z1107 82),Z1852,Z2707,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1159 119),Z1905,Z2761⟩,⟨⟨Z345,Z3945,Z345,Z345⟩,(R u18 Z1302 18),(R Z2086 u33 33),Z2994⟩,⟨⟨Z637,Z4109,Z637,Z637⟩,Z1447,Z2257,Z3327⟩,⟨(R u18 Z983 18),(R u98 Z1735 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3637⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,Z1202,(R u98 Z1948 98),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z3970 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1366 u31 31) u59 59),(R u34 Z2119 34),(R Z3092 u59 59)⟩,⟨⟨(R Z694 u16 16),Z4131,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1499 u95 95) u125 125),Z2309,Z3488⟩,⟨Z1027,Z1777,(R u119 Z2626 119),Z3688⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3895,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1231,(R Z2006 u111 111),(R Z2883 u55 55)⟩,⟨⟨Z515,Z4034,Z515,Z515⟩,Z1400,(R u98 Z2163 98),Z3196⟩,⟨⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z4167,(R (R u80 (R Z827 u79 79) 80) u112 112),(R (R u80 (R Z827 u79 79) 80) u112 112)⟩,Z1519,(R u48 Z2343 48),Z3540⟩,⟨(R Z1071 u81 81),(R u34 Z1811 34),Z2681,Z3756⟩⟩,⟨⟨⟨Z287,Z3918,Z287,Z287⟩,Z1264,Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z565,Z4061,Z565,Z565⟩,Z1425,(R (R Z2221 u111 111) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z940 u17 17),Z1546,(R u63 (R u48 Z2385 48) 63),Z3591⟩,⟨(R u82 Z1114 82),Z1867,(R (R Z2722 u55 55) u61 61),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u34 Z1912 34),(R Z2778 u50 50)⟩,⟨⟨(R Z378 u16 16),Z3951,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1319 82),Z2093,Z3003⟩,⟨⟨Z651,Z4113,Z651,Z651⟩,(R (R Z1470 u31 31) u61 61),Z2269,Z3337⟩,⟨(R u82 Z997 82),Z1746,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3644⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z1213,Z1959,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z3977 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1375,(R u34 Z2131 34),Z3111⟩,⟨⟨(R u80 Z700 80),Z4155,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1503,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨Z1039,Z1789,Z2636,Z3706⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3901,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1236,(R u48 Z2019 48),Z2898⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,Z1406,Z2185,(R Z3200 u61 61)⟩,⟨(R u82 Z907 82),Z1529,Z2361,Z3553⟩,⟨Z1076,(R u98 Z1828 98),Z2692,Z3761⟩⟩,⟨⟨⟨Z300,Z3925,Z300,Z300⟩,Z1273,(R Z2062 u112 112),Z2965⟩,⟨⟨(R Z590 u16 16),Z4067,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1429,(R u48 Z2228 48),(R u63 Z3268 63)⟩,⟨Z951,Z1606,(R u63 Z2396 63),Z3602⟩,⟨(R u82 Z1121 82),(R Z1877 u33 33),(R u119 Z2729 119),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3840,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,(R u34 Z1922 34),Z2788⟩,⟨⟨(R u1 Z415 1),Z3958,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1329 82),Z2106,(R Z3015 u114 114)⟩,⟨⟨Z663,Z4120,Z663,Z663⟩,Z1479,Z2276,Z3399⟩,⟨(R u82 Z1007 82),Z1756,Z2597,Z3665⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3877,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1222,(R Z1982 u55 55),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z466,Z4017,Z466,Z466⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u80 Z713 80),Z4159,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1508,Z2329,Z3505⟩,⟨(R Z1048 u17 17),(R Z1794 u97 97),Z2653,Z3722⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3907,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,(R u48 Z2028 48),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z548,Z4048,Z548,Z548⟩,Z1412,(R Z2196 u59 59),Z3222⟩,⟨Z922,Z1534,Z2365,Z3574⟩,⟨(R u18 Z1088 18),(R u98 Z1839 98),(R Z2696 u114 114),Z3765⟩⟩,⟨⟨⟨Z316,Z3934,Z316,Z316⟩,(R Z1282 u81 81),Z2067,Z2971⟩,⟨⟨(R u80 Z610 80),Z4074,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1436,(R u48 Z2235 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z963,(R (R Z1630 u16 16) u31 31),(R u48 Z2456 48),Z3616⟩,⟨Z1132,Z1887,(R u119 Z2738 119),Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z1898,Z2755⟩,⟨⟨Z333,Z3939,Z333,Z333⟩,(R u18 Z1293 18),Z2077,(R Z2990 u50 50)⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,Z1441,Z2247,Z3321⟩,⟨(R u18 Z971 18),(R u34 Z1720 34),(R u48 (R Z2461 u16 16) 48),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u98 Z1942 98),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z426 1),(R (R Z3965 u15 15) u79 79),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R Z2115 u97 97),Z3086⟩,⟨⟨(R Z668 u79 79),Z4128,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1496 u95 95) u125 125),(R Z2300 u61 61),Z3452⟩,⟨(R u82 Z1012 82),(R Z1768 u33 33),(R (R Z2620 u55 55) u59 59),Z3683⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1227,(R u119 Z1990 119),Z2878⟩,⟨⟨(R Z509 u66 66),Z4028,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1395,(R u98 Z2158 98),Z3177⟩,⟨⟨(R u80 Z820 80),Z4164,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1514,Z2339,Z3536⟩,⟨Z1063,(R u34 Z1801 34),(R Z2671 u50 50),Z3739⟩⟩,⟨⟨⟨Z276,Z3915,Z276,Z276⟩,(R Z1259 u17 17),Z2043,Z2947⟩,⟨⟨(R Z561 u79 79),Z4055,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1421,(R (R Z2217 u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨Z936,Z1540,(R Z2378 u112 112),Z3582⟩,⟨(R u82 Z1108 82),Z1854,Z2710,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1162 119),(R u34 Z1906 34),Z2762⟩,⟨⟨(R Z347 u79 79),Z3946,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1303 18),(R Z2088 u33 33),Z2995⟩,⟨⟨Z638,Z4110,Z638,Z638⟩,Z1452,Z2258,Z3328⟩,⟨(R u18 Z984 18),(R u98 Z1736 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3639⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,Z1203,(R u98 Z1949 98),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u65 Z443 65),(R (R Z3971 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1367 u31 31) u59 59),(R u34 Z2122 34),(R Z3093 u59 59)⟩,⟨⟨(R Z695 u16 16),Z4132,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1500,Z2311,Z3489⟩,⟨Z1032,Z1779,(R u119 Z2627 119),Z3690⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3896,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1232,Z2011,(R Z2884 u55 55)⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,Z1401,Z2170,Z3197⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1525,(R u48 Z2344 48),Z3542⟩,⟨(R Z1072 u81 81),(R u34 Z1813 34),Z2682,Z3758⟩⟩,⟨⟨⟨Z288,(R (R Z3919 u15 15) u79 79),Z288,Z288⟩,Z1265,Z2056,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z581,Z4062,Z581,Z581⟩,Z1426,(R (R Z2222 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨(R Z941 u17 17),Z1547,(R u63 (R u48 Z2388 48) 63),Z3594⟩,⟨(R u82 Z1115 82),Z1868,(R (R Z2724 u55 55) u61 61),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R u34 Z1916 34),(R Z2779 u50 50)⟩,⟨⟨(R Z379 u16 16),Z3955,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1322 82),Z2096,Z3004⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,(R (R Z1471 u31 31) u61 61),(R Z2270 u112 112),Z3339⟩,⟨(R u82 Z998 82),Z1751,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3651⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,Z1214,Z1965,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z3978 u15 15) u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,(R u34 Z2132 34),Z3112⟩,⟨⟨(R u80 Z701 80),Z4156,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1504,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨Z1043,Z1790,(R Z2644 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,(R u48 Z2020 48),(R Z2911 u128 128)⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,Z1407,(R Z2191 u59 59),(R Z3201 u61 61)⟩,⟨(R u82 Z910 82),Z1530,Z2362,Z3559⟩,⟨(R u18 Z1077 18),(R u98 Z1829 98),Z2693,Z3762⟩⟩,⟨⟨⟨Z306,Z3928,Z306,Z306⟩,Z1274,(R Z2063 u112 112),Z2966⟩,⟨⟨(R u80 Z597 80),Z4068,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1430,(R u48 Z2229 48),(R u63 Z3269 63)⟩,⟨Z952,Z1617,(R u63 Z2399 63),Z3613⟩,⟨Z1126,Z1880,(R u119 Z2730 119),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u98 Z1932 98),Z2793⟩,⟨⟨(R u1 Z420 1),Z3959,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2109,(R Z3016 u114 114)⟩,⟨⟨Z664,Z4121,Z664,Z664⟩,Z1481,Z2281,Z3408⟩,⟨(R u82 Z1008 82),Z1763,Z2598,Z3668⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3880,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1223,(R Z1983 u55 55),(R u119 Z2855 119)⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,(R Z1391 u123 123),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,Z1509,(R u48 Z2330 48),Z3506⟩,⟨Z1051,(R Z1795 u97 97),Z2654,Z3724⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3908,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R u48 Z2031 48),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1413,Z2198,Z3223⟩,⟨Z924,Z1535,Z2374,Z3575⟩,⟨(R u18 Z1089 18),(R u98 Z1840 98),(R Z2697 u114 114),Z3773⟩⟩,⟨⟨⟨Z319,Z3935,Z319,Z319⟩,(R Z1285 u81 81),Z2068,Z2972⟩,⟨⟨Z611,Z4075,Z611,Z611⟩,Z1437,(R u48 Z2236 48),(R u63 Z3273 63)⟩,⟨(R Z964 u81 81),(R (R Z1631 u16 16) u31 31),(R u48 (R Z2457 u16 16) 48),Z3617⟩,⟨Z1135,Z1888,(R u119 Z2739 119),Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
