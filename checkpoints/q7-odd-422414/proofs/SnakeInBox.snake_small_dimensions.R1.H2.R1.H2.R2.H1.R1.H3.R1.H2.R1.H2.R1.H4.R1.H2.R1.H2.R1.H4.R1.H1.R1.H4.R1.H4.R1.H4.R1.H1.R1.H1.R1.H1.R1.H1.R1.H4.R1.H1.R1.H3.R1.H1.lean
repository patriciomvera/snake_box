import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12482723875) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 7583965261) (lf 7852679221)) (node (node (lf 25840603750411) (lf 15033172035) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 972895731106496662) (lf 3440927)) (node (lf 100615985488019) (lf 33539064422427) (lf 139103322218701) (lf 3539287)) (node (lf 10671546511) (lf 1630279) (lf 130307900137643) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 123709085524113) (lf 206715971502168)) (node (node (lf 10035389090457605750796) (lf 123159664394326) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3440943)) (node (lf 32437539397643) (lf 4094124085) (lf 778271) (lf 3211625)) (node (lf 319523) (lf 14027399367) (lf 139104396091627) (lf 10201096216))) (node (node (node (lf 9740205152083657170950) (lf 131953073193006) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12685025453) (lf 133605361361107) (lf 139104597278908)) (node (node (lf 14161207443) (lf 15033213024) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 120960977617098) (lf 3506491)) (node (lf 120407060603027) (lf 139100906021021) (lf 1876069) (lf 3391859)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 1657386792527921200) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 12482797626) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 16443416787) (lf 3547567)) (node (node (lf 30238650343447) (lf 16913309820) (lf 30238650343447) (lf 30238650343447)) (lf 170427993604118) (lf 68725987057741) (lf 3162439)) (node (lf 51129237069845) (lf 811075) (lf 7584161833) (lf 3383707)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 63228563054643) (lf 102265185058846)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 90067113590792198824411146) (lf 5436416017) (lf 1135041812513980628)) (node (node (lf 3154370575) (lf 1876163) (lf 3154370575) (lf 3154370575)) (lf 132503030849681) (lf 6510288983) (lf 3178789)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 139103053652125) (lf 3244381)) (node (lf 15100797085) (lf 12027664485213765386246) (lf 129758144315562) (lf 15369109520))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 8633913991695749628042) (lf 1008921229187940496) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 128657222615126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213615283) (lf 977398781112287384) (lf 3211569)) (node (lf 50029859659795) (lf 68723570860085) (lf 1585320401457348696) (lf 3391851)) (node (lf 1368227) (lf 14564335817) (lf 139104127639725) (lf 123155503644696))) (node (node (node (lf 900812294115631238) (lf 12214362166) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709976289488486540) (lf 133605361344659) (lf 3129438)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 1810525) (lf 3375425)) (node (lf 102815008776339) (lf 1135011022429913244) (lf 958565) (lf 3252619)) (node (lf 1368103) (lf 1053954476615417994) (lf 132507057856689) (lf 123155772080156))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 16443482325) (lf 3375377)) (node (node (lf 30238650327059) (lf 16913318012) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 68725718491165) (lf 3359055)) (node (lf 14832345237) (lf 1859779) (lf 132506789159081) (lf 3506559)) (node (lf 3288670247) (lf 15906480269) (lf 1666395090623021106) (lf 119857371365406)))) (node (node (node (node (lf 1597579) (lf 15033172003) (lf 1597579) (lf 1597579)) (lf 96218878664843) (lf 62128917192781) (lf 1990887)) (node (node (lf 96216999387271) (lf 15705071722) (lf 96216999387271) (lf 96216999387271)) (lf 1080961228892078224) (lf 6510288981) (lf 3309861)) (node (lf 1261056275853262868) (lf 103916399583387) (lf 6510338135) (lf 3440993)) (node (lf 10537345169) (lf 1035937878814244998) (lf 62129722712141) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 13087653934) (lf 11208351879) (lf 11208351879)) (lf 3020251149) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 5570224147) (lf 123159932829786) (lf 5570224147) (lf 5570224147)) (lf 8929061901273753084066) (lf 51133398212635) (lf 3391797)) (node (lf 50031738707987) (lf 4094009373) (lf 15101305041) (lf 3309933)) (node (lf 368681) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 26941189316623) (lf 1744981) (lf 3227907)) (node (node (lf 86321931657363) (lf 1884389) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 53332555816989) (lf 3506497)) (node (lf 120409073901723) (lf 21475328048) (lf 2007269) (lf 3449251)) (node (lf 10846928731713944436742) (lf 6241755211) (lf 132506990739632) (lf 128653330300956))) (node (node (node (lf 918828892453707914) (lf 128655343566906) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719377) (lf 47834326425623) (lf 3162391)) (node (node (lf 47832447049751) (lf 133057014022256) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 123709890977997) (lf 3539279)) (node (lf 1302559) (lf 1745091) (lf 59930565173323) (lf 86871082516496)) (node (lf 15637749927) (lf 5033746447) (lf 16309313747) (lf 15436333086)))) (node (node (node (node (lf 1105927) (lf 1884323) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 132506252353741) (lf 1892535)) (node (node (lf 711647915559436422) (lf 16241942642) (lf 711647915559436422) (lf 711647915559436422)) (lf 32439284424723) (lf 53332287234073) (lf 3162411)) (node (lf 17044376608779) (lf 103366643826842) (lf 778331) (lf 3162467)) (node (lf 86871888822416) (lf 5973352521) (lf 68727060930605) (lf 10939990040))) (node (node (node (lf 13356032135) (lf 11677769774) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 102157552558725185994768402) (lf 139104664395965)) (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 12765570287405265141786) (lf 3506487)) (node (lf 87421711769747) (lf 103916399665309) (lf 13060808269526108487714) (lf 3408241)) (node (lf 1482915) (lf 7181393995) (lf 62129722695761) (lf 10940022812))) (node (node (node (lf 5033517067) (lf 128655075131446) (lf 5033517067) (lf 5033517067)) (lf 1360112928808026126) (lf 6241853525) (lf 3350935)) (node (node (lf 1237015) (lf 16108003440) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 51133398229021) (lf 3227973)) (node (lf 8043492070650799079562) (lf 21475328048) (lf 15504007335) (lf 3391869)) (node (lf 127004935774343) (lf 14027432139) (lf 1990771) (lf 10603487262))) (node (node (node (lf 1140973575) (lf 14362001475) (lf 1140973575) (lf 1140973575)) (lf 3288670225) (lf 12617996332616565440534) (lf 3244315)) (node (lf 118207768879251) (lf 101717040857240) (lf 139103053766861) (lf 3359063)) (node (lf 1288081172555055118) (lf 1745101) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 15637749897) (lf 1504253957957533710) (lf 1099011914909499570) (lf 138549069316126))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 5436448785) (lf 139104664576213)) (node (node (lf 2080497675) (lf 15033983072) (lf 2080497675) (lf 2080497675)) (lf 132503030849709) (lf 1777753) (lf 3473695)) (node (lf 118208171532435) (lf 32439015923739) (lf 123709890863261) (lf 3359067)) (node (lf 87421510402190) (lf 5839069255) (lf 129207851638955) (lf 119856431841296))) (node (node (node (lf 2617434119) (lf 16241279011) (lf 2617434119) (lf 2617434119)) (lf 8633913991695816810658) (lf 132505178546321) (lf 25233883240)) (node (node (lf 10035389090457605750792) (lf 14362124374) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 102816619602099) (lf 123709622493337) (lf 3457327)) (node (lf 50029725442059) (lf 4094124077) (lf 1843297) (lf 3309929)) (node (lf 352291) (lf 14564270279) (lf 132507057873101) (lf 13087473688))) (node (node (node (lf 92918464454791) (lf 133052584837166) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 120410819158163) (lf 139104060407996)) (node (node (lf 12013756563) (lf 15369764960) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 120960977617050) (lf 3522875)) (node (lf 102814874558603) (lf 139100905971869) (lf 827491) (lf 3424627)) (node (lf 1876141) (lf 129207314784459) (lf 1657386792527724592) (lf 13087506460))) (node (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 14295916693) (lf 3383707)) (node (node (lf 47830836387863) (lf 15705358442) (lf 47830836387863) (lf 47830836387863)) (lf 1396146124410372118) (lf 53332555702301) (lf 3211591)) (node (lf 51129237069837) (lf 1630403) (lf 13282160193960214593576) (lf 3408255)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1666395641519816786) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 7584096337) (lf 1135041812513980596)) (node (node (lf 87420906365067) (lf 1884227) (lf 87420906365067) (lf 87420906365067)) (lf 132503030833297) (lf 53332287348761) (lf 3195173)) (node (lf 7896026202252887867526) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3318163)) (node (lf 10671562897) (lf 118210990497927) (lf 129207784521898) (lf 15436218384))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 1080978823225868432) (lf 68727329235005)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 1794139) (lf 3162419)) (node (lf 32437673615371) (lf 68723570860061) (lf 1585320401457348688) (lf 3457387)) (node (lf 1400995) (lf 15638077641) (lf 139104396091597) (lf 15369175064))) (node (node (node (lf 1138699) (lf 13087719478) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 29139004497941) (lf 133055940280416) (lf 29139004497941) (lf 29139004497941)) (lf 12416622741) (lf 53332555817045) (lf 3408193)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 1876195) (lf 3375481)) (node (lf 30239724216359) (lf 1053962173196812426) (lf 132507057660081) (lf 10469810204))) (node (node (node (lf 9887797121270329483274) (lf 12483076154) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1450033) (lf 14832803989) (lf 3457297)) (node (node (lf 47830836371475) (lf 131957099724906) (lf 47830836371475) (lf 47830836371475)) (lf 12282388647) (lf 105180088500219139439820828) (lf 3408207)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 3539327)) (node (lf 7046832169) (lf 5436432455) (lf 16443662547) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 53331750395921) (lf 1990871)) (node (node (lf 96217938927759) (lf 16107044931) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 53332287332377) (lf 3326245)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 794719) (lf 3490145)) (node (lf 15100780697) (lf 1646665) (lf 62129722712109) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 117659421818926) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 63228026216531) (lf 1711436585662906428)) (node (node (lf 3422773267) (lf 14630559834) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 12765570287955625001034) (lf 3359031)) (node (lf 50031738707979) (lf 8389107757) (lf 123709823844560) (lf 3342701)) (node (lf 10773348927599370633250) (lf 1663051) (lf 9298226494919463764140) (lf 138548666662936))) (node (node (node (lf 5033287691) (lf 12214640694) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417126) (lf 5973385299) (lf 3285391)) (node (node (lf 117110136316053) (lf 15704342629) (lf 117110136316053) (lf 117110136316053)) (lf 16443154581) (lf 68725718605909) (lf 3522881)) (node (lf 120409073868947) (lf 2621500) (lf 15638257891) (lf 3187075)) (node (lf 100617059377319) (lf 6241787981) (lf 132506990543024) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 7583703087) (lf 12617996333166656897094) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 138554572243056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107974297) (lf 139103322218715) (lf 3162451)) (node (lf 17044242358287) (lf 1679561) (lf 59930565173291) (lf 9663963152)) (node (lf 12416589993) (lf 1504253957957566534) (lf 16309313715) (lf 128653464518686)))) (node (node (node (node (lf 2617319431) (lf 15704342563) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 123709085556881) (lf 1761463)) (node (node (lf 783705509597364358) (lf 16912449603) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225878470707) (lf 6510288921) (lf 3244331)) (node (lf 32437673631771) (lf 103366643761306) (lf 6376087583) (lf 3309923)) (node (lf 123155906789528) (lf 7047094345) (lf 110016382146554406048989228) (lf 95667712540696))) (node (node (node (lf 7305658333200028598407) (lf 15369355310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 102158438020455122562727954) (lf 139104127525053)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 121510733439131) (lf 3522871)) (node (lf 102815008792731) (lf 139100906021045) (lf 8634112179769926238370) (lf 3457393)) (node (lf 1417385) (lf 6107521035) (lf 62129722695729) (lf 95667980976156))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (lf 97318524510375) (lf 7852466261) (lf 3449251)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 1396146124410372118) (lf 68725718605853) (lf 3260741)) (node (lf 8043618171440365453450) (lf 581699) (lf 1044962122311188646) (lf 3416479)) (node (lf 100617059360903) (lf 14832738507) (lf 64329148555347) (lf 10940039198))) (node (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 7583703081) (lf 14564384979) (lf 3490077)) (node (lf 100615985504407) (lf 101717040758936) (lf 139103053766813) (lf 3408215)) (node (lf 1288081172555022350) (lf 1876173) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 8560118009301034123400) (lf 1504253957554880526) (lf 2007157) (lf 11677319203))))) (node (node (node (node (node (lf 1138823) (lf 1597475) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 6510223433) (lf 139104664576181)) (node (node (lf 25840603750407) (lf 1876035) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 53332287348821) (lf 3490079)) (node (lf 100615985488007) (lf 1414163272303001642) (lf 139103322218653) (lf 3391835)) (node (lf 10671595673) (lf 4899528711) (lf 129758144512202) (lf 123154966773776))) (node (node (node (lf 4764917767) (lf 16241680498) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 132506252353681) (lf 25233883224)) (node (node (lf 11879456911) (lf 15369683030) (lf 11879456911) (lf 11879456911)) (lf 100617462112403) (lf 123709622395033) (lf 3506479)) (node (lf 50031738724379) (lf 4094124061) (lf 53332555800657) (lf 3342697)) (node (lf 417827) (lf 15638012103) (lf 132507057873069) (lf 117657945423896))) (node (node (node (lf 110511187370119) (lf 138550143057966) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 133605361377491) (lf 1139544861982818492)) (node (node (lf 14161240211) (lf 15436873824) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 120960977551514) (lf 3277117)) (node (lf 120407060603019) (lf 139100905906333) (lf 860261) (lf 3506547)) (node (lf 1876149) (lf 129207314768011) (lf 1657386792259289136) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 14832836821) (lf 3293449)) (node (node (lf 30238247673863) (lf 16108011632) (lf 30238247673863) (lf 30238247673863)) (lf 12416639155) (lf 68725987057693) (lf 3342663)) (node (lf 10478164998020038557708) (lf 1663171) (lf 132506789404873) (lf 3441023)) (node (lf 8486322021408760414342) (lf 14027432077) (lf 1666395641519816754) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 6510223377) (lf 1103514964915290292)) (node (node (lf 96216999387275) (lf 1884355) (lf 96216999387275) (lf 96216999387275)) (lf 132503030800529) (lf 5973401673) (lf 3227941)) (node (lf 7896026205551422750854) (lf 103916399648939) (lf 9298167940976408625308) (lf 3375457)) (node (lf 15100797081) (lf 127007083520135) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 1728595) (lf 68726792364093)) (node (node (lf 1812127763) (lf 133055269191766) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 52233044189267) (lf 3277107)) (node (lf 50029859659787) (lf 4094074909) (lf 1585320401457315920) (lf 3178861)) (node (lf 1466531) (lf 15638143177) (lf 139104396091565) (lf 15436283928))) (node (node (node (lf 1812045835) (lf 117659958689846) (lf 1812045835) (lf 1812045835)) (lf 26941189349415) (lf 8929188018558074372242) (lf 3187075)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 16443187381) (lf 53332555817037) (lf 3440961)) (node (lf 102815008776331) (lf 1135011022027194524) (lf 1908965) (lf 3408249)) (node (lf 30239724199943) (lf 1679437) (lf 132506789224625) (lf 15369207836))) (node (node (node (lf 918820095555379338) (lf 15369453626) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288719405) (lf 16443416725) (lf 3522833)) (node (node (lf 30238650327047) (lf 133056611369066) (lf 30238650327047) (lf 30238650327047)) (lf 12282388631) (lf 105181121517887267174711324) (lf 3457359)) (node (lf 121508719730837) (lf 1646787) (lf 1080992018976014504) (lf 83572547584016)) (node (lf 11879653543) (lf 5436432399) (lf 16443662515) (lf 10604027934)))) (node (node (node (node (lf 1597587) (lf 1876003) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 62128917192777) (lf 1990839)) (node (node (lf 96217938911371) (lf 16107724912) (lf 96217938911371) (lf 96217938911371)) (lf 32439284441139) (lf 5973385241) (lf 3162407)) (node (lf 1269787) (lf 846779546229620890) (lf 6510338079) (lf 3514795)) (node (lf 15100780689) (lf 5436416071) (lf 68726792478765) (lf 85772107743256))) (node (node (node (lf 11208417415) (lf 119858445107246) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 50033618214931) (lf 1711436585126035516)) (node (node (lf 5570256915) (lf 15369715802) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 12765570287955625000986) (lf 3408183)) (node (lf 85231410240267290920763402) (lf 8389107741) (lf 1859683) (lf 3285391)) (node (lf 1384611) (lf 6107537483) (lf 9298240007367613317292) (lf 86871887822876))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417102) (lf 6241820755) (lf 3293443)) (node (node (lf 117110136348821) (lf 15705350250) (lf 117110136348821) (lf 117110136348821)) (lf 9002857885867424759956) (lf 51133398294557) (lf 3547567)) (node (lf 120409073868939) (lf 21475328048) (lf 128108608643239) (lf 3219847)) (node (lf 96218610196615) (lf 7315529805) (lf 132506722107568) (lf 133051376877596))) (node (node (node (lf 17043571204107) (lf 133053390143546) (lf 17043571204107) (lf 17043571204107)) (lf 3288702993) (lf 12617996333166656897046) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 138554706460786) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107875993) (lf 123709890977949) (lf 3277139)) (node (lf 10551960965571011592206) (lf 1745097) (lf 58830516477995) (lf 10939924496)) (node (lf 15637815465) (lf 12322848423588385046542) (lf 16309182643) (lf 131951999451166)))) (node (node (node (node (lf 1543626759) (lf 15704809578) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 132505178579089) (lf 133056343752886)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 5973286937) (lf 3309867)) (node (lf 50029859676187) (lf 102816283967642) (lf 778327) (lf 3342691)) (node (lf 123155906789520) (lf 7047159881) (lf 110016824868412175078228012) (lf 100065759117336))) (node (node (node (lf 13745036271623) (lf 15436464174) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 120410953392339) (lf 139104597410012)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 121510733373595) (lf 3359035)) (node (lf 120407194837147) (lf 103916399599773) (lf 8929260084949279064226) (lf 3482023)) (node (lf 1482921) (lf 7181262859) (lf 62129722499121) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 97318524510351) (lf 14564368595) (lf 3482023)) (node (node (lf 30238247673875) (lf 16242221170) (lf 30238247673875) (lf 30238247673875)) (lf 170427993702438) (lf 68725987057749) (lf 3293509)) (node (lf 8043618172539877081226) (lf 614467) (lf 1908841) (lf 3539325)) (node (lf 127005875364007) (lf 15906480331) (lf 64329148555315) (lf 95668115193886))) (node (node (node (lf 2080514063) (lf 14630469699) (lf 2080514063) (lf 2080514063)) (lf 7583703057) (lf 14430134423) (lf 3359007)) (node (lf 118208171548823) (lf 1531963) (lf 139103322218709) (lf 3424599)) (node (lf 10671579287) (lf 1876181) (lf 1630361895557480490) (lf 9664225296)) (node (lf 1400875) (lf 1712209) (lf 8389566579) (lf 12214255651))))) (node (node (node (node (node (lf 1204359) (lf 1597603) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 7583965257) (lf 139104664330421)) (node (node (lf 2080497671) (lf 1597541) (lf 2080497671) (lf 2080497671)) (lf 132503030849705) (lf 53332287348809) (lf 3522847)) (node (lf 118208171532423) (lf 1414163272303001626) (lf 139103053717661) (lf 3490139)) (node (lf 10671595665) (lf 5839052807) (lf 129758144512170) (lf 9664503824))) (node (node (node (lf 9597689991) (lf 16912449571) (lf 9597689991) (lf 9597689991)) (lf 8633913990596238000266) (lf 1080987069898653896) (lf 25233784920)) (node (node (lf 14026940559) (lf 15436791894) (lf 14026940559) (lf 14026940559)) (lf 102816485367955) (lf 1008925627905638600) (lf 3522863)) (node (lf 32437673615379) (lf 8389107771) (lf 12986944728738600517712) (lf 3359083)) (node (lf 811043) (lf 13490512009) (lf 139104127639757) (lf 119856968712216))) (node (node (node (lf 110512261243017) (lf 102266795671606) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 120410953375891) (lf 1139544861982818492)) (node (node (lf 14161436819) (lf 128657893703776) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 120410617757850) (lf 3350935)) (node (lf 120409073885339) (lf 851282596235411612) (lf 893029) (lf 3539315)) (node (lf 1026919682631073954) (lf 981896882577490058) (lf 132507057856721) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 16443449557) (lf 3178765)) (node (node (lf 47832447000599) (lf 16242229362) (lf 47832447000599) (lf 47832447000599)) (lf 12416639143) (lf 68725718556701) (lf 3293515)) (node (lf 12684861595) (lf 1728707) (lf 132506789404841) (lf 3473791)) (node (lf 1384489) (lf 15906611405) (lf 1666395641519685682) (lf 117658348077086)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 7583965201) (lf 1135041811574325428)) (node (node (lf 87420906365063) (lf 15704342595) (lf 87420906365063) (lf 87420906365063)) (lf 797232803100295312) (lf 5973401625) (lf 3260709)) (node (lf 1253401) (lf 103916399648923) (lf 6510338139) (lf 3408225)) (node (lf 15100797073) (lf 963880284776317062) (lf 68727060930667) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 11677491246) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 50033618231379) (lf 1711436585663037532)) (node (node (lf 3422740499) (lf 138552827412566) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 51133398278171) (lf 3309875)) (node (lf 50031738740763) (lf 8389107765) (lf 15101305049) (lf 3244397)) (node (lf 1859747) (lf 15638012041) (lf 139104127393965) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 119858981978166) (lf 1812062219) (lf 1812062219)) (lf 26941189349391) (lf 8929206032956583854226) (lf 3195139)) (node (node (lf 10182981059645284720658) (lf 1884261) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685058197) (lf 68725987057755) (lf 3473729)) (node (lf 120407194820747) (lf 21475328048) (lf 1941733) (lf 3424633)) (node (lf 10846892702916925472774) (lf 5436448843) (lf 132506990739664) (lf 15436316700))) (node (node (node (lf 918828891648401546) (lf 15436562490) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719401) (lf 1761367) (lf 3277077)) (node (node (lf 47830836371463) (lf 138554169589866) (lf 47830836371463) (lf 47830836371463)) (lf 12282290327) (lf 123709890978005) (lf 3490127)) (node (lf 8117414155484147122316) (lf 1679555) (lf 1925227) (lf 85771570872336)) (node (lf 12416524455) (lf 5436399631) (lf 134706483585203) (lf 15369224222)))) (node (node (node (node (lf 873787397950750854) (lf 1884195) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 62128917192721) (lf 1892567)) (node (node (lf 96217938911367) (lf 16241279043) (lf 96217938911367) (lf 96217938911367)) (lf 63225610018867) (lf 6510288969) (lf 3309863)) (node (lf 17044376608787) (lf 103366643826858) (lf 6376087639) (lf 3539297)) (node (lf 15100747921) (lf 5973286983) (lf 68727060930637) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 123156980039726) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 63228026183699) (lf 139104664527069)) (node (node (lf 5570453523) (lf 15436824666) (lf 5570453523) (lf 5570453523)) (lf 8929061901273685835922) (lf 12765570287955624935450) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 95509714816837451367415836) (lf 13060772240729089523746) (lf 3375473)) (node (lf 1417379) (lf 7181279307) (lf 1974385) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 15436529718) (lf 5033385995) (lf 5033385995)) (lf 1360113478899384334) (lf 7852433491) (lf 3326211)) (node (node (lf 954862087519248530) (lf 16107044965) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 68725718605901) (lf 3178821)) (node (lf 6862900449933387776138) (lf 2621488) (lf 15638257831) (lf 3375485)) (node (lf 127005338443943) (lf 7315628109) (lf 1085497268139327664) (lf 138548935098396))) (node (node (node (lf 17043571204103) (lf 138550948364346) (lf 17043571204103) (lf 17043571204103)) (lf 7583703085) (lf 12617996333166656798742) (lf 3522841)) (node (lf 87421443301523) (lf 101717040857256) (lf 139103053766869) (lf 3293523)) (node (lf 1288081172555055126) (lf 1876169) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 15637881001) (lf 1504253957957566478) (lf 133605898215603) (lf 133051511095326)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 132506252353737) (lf 7852597337)) (node (node (lf 10035389073414974177288) (lf 119861129461846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 92484965266054652776169490) (lf 123709622509781) (lf 3359023)) (node (lf 32437539397651) (lf 1548349) (lf 6376054815) (lf 3178857)) (node (lf 123155772539024) (lf 5973286921) (lf 110016824881924623227781164) (lf 102264782405656))) (node (node (node (lf 40133852274697) (lf 128654538260526) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 118211795902611) (lf 139104597409980)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 11363716799950764785684) (lf 120410684874907) (lf 3391803)) (node (lf 102814874558611) (lf 139100906021037) (lf 8929278099347788546210) (lf 3359091)) (node (lf 1876137) (lf 58829979607051) (lf 1657386792527921232) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 138550679928886) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 14832804051) (lf 3514795)) (node (node (lf 17044108140551) (lf 16912449637) (lf 17044108140551) (lf 17044108140551)) (lf 170427993702422) (lf 53332555767837) (lf 3342661)) (node (lf 1286173) (lf 680003) (lf 7584161865) (lf 3359103)) (node (lf 127005338427527) (lf 13758980237) (lf 64329148424243) (lf 100066161770526))) (node (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (lf 91882494582086001678942224) (lf 14430036119) (lf 3408159)) (node (lf 100615582834823) (lf 33539064487963) (lf 123709890928797) (lf 3490135)) (node (lf 10671579279) (lf 1026937276964864194) (lf 130307900334283) (lf 13087408144)) (node (lf 32438747504683) (lf 6510223437) (lf 7852679253) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de13e82730eed 0x23e6205851307e5 0x19f247dc3a906fd 0x23f6364867d8ec2) (w 0x1b22350c7510d41 0x126c3d748ff8ec2 0x4bc0bb49019192 0x1b4e33086d29207)) (q (w 0x197c368490586ae 0xc62483c68506ae 0x1d443a74909822a 0x188c486c6cd1217) (w 0x9f41ab490f86ae 0x244e09788689223 0x1c4248ac7610d3d 0x1d3e3a787118ea2))) (q (q (w 0x1c3248bc6250a5a 0x1d7c32449198cfa 0x1d8438646638cc6 0x24763b0875e9237) (w 0x14b448fc6490e1a 0x1af63b086bc9243 0x192448ec91d0e95 0x24963a586229247)) (q (w 0xd5c34fc8ff0d3d 0x1a1e3308686924f 0x167436c87490e5d 0x86c134459d86d6) (w 0x24ae13983569253 0x24b645d84d10fa5 0x197c497c7690c91 0x19843b549318d0a)))) (q (q (q (w 0xc943e949338c92 0xd4c19287c6926b 0xd941b48584926f 0x24ee09781789273) (w 0x5a49ec6c906ad 0x1aaa49fc1ad055e 0x4240c146ab8ea6 0x250619383508213)) (q (w 0x16224a1c3a10721 0xa0c2d2826500c6 0xc7c48449458426 0x8f411f863e9213) (w 0x252635e86c8928f 0xc9c4a5c353060a 0x253e2d085ce929b 0xdac38487490db1))) (q (q (w 0x16842c244eb89d6 0xd5447e817a92a3 0x1d643ad870e92a7 0x21ec40580168e1f) (w 0x211404a801692ab 0x1c4a4abc829113a 0x256636887138e2a 0x1cf4376495b8a56)) (q (w 0x1bbe38a86ee92bb 0x196c35b46a58d4a 0x258648c852a92bf 0x258e3ac875b0d95) (w 0x145c3f4496586aa 0x5040a2801692cf 0x25ae3b0870292d3 0x1afa4b6c65f0d81))))) (q (q (q (q (w 0x25c633f896f8eb6 0x219a4b6c96d0e0d 0x25a6431880312d2 0x203e43f880f002d) (w 0x25a40a3813f0286 0x25ce4b5875692d3 0x5a4adc95b06a9 0x5a4bac829113a)) (q (w 0x5a409c8131106 0x1b7a401c8631006 0x25de349836b0cb2 0x1aea3b2c7650c91) (w 0x13f41bf49339266 0x25641aa49798a02 0x146428e889e92f7 0x1a8e32e86a292fb))) (q (q (w 0x25fe289851d1141 0x2606008801502ad 0x260e290851d0fcd 0x26161b283670981) (w 0x1892359c7610d65 0x1acc3644987921a 0x153c2a8863c9313 0x26363a886fc9317)) (q (w 0x1d8437c498f8d02 0x1a024c8c74b0df3 0x1ffc00b499392be 0x198435347ff9096) (w 0x265627c837e8d4f 0x265e42884891099 0x1d624ccc6f90e19 0x197c342499b8eb6)))) (q (q (q (w 0xa8432986ac8cbf 0x202c0e346538d1e 0x1b5c1b54685914a 0x153c2a8863e8d5b) (w 0x238441481c69017 0x6cc32c86929053 0x1a4e06084c28cb3 0x203a4cec1510305)) (q (w 0x267e0a8814d0292 0x60a4d0c21b04c5 0x26960a689a3812a 0x1ad24d3c21b0b11) (w 0x1d8437449a992de 0x1c124d5c70d0dd3 0x26be37d89ad8eb6 0x1ada4d8c95d0d05))) (q (q (w 0x5b406b46a18d42 0x1f7206bc2cf08d6 0x259c3f3416d8a42 0x147c28d889e859f) (w 0x77413442cf859e 0x239c21988b688d7 0xc9c19287d692cf 0xd5447f875e9367)) (q (w 0x26d619a88ff8c92 0x21bc4dbc3250f9d 0x1f5419288749373 0x1eec19a88449377) (w 0x1f4419a88ee937b 0x2706483817a937f 0x270e3e4811d1161 0x17524e2c21904c9)))))) (q (q (q (q (q (w 0x6a40f149439286 0x17441d5856a83c7 0x46c3e749c78ba6 0x1da24e4c86f0fe2) (w 0x24c40bd47698e2a 0xea41d685d49397 0x273e32e873a939b 0x4403385890a7d)) (q (w 0x274e244883293a3 0x1f2446684db1161 0x1c9e3b0872693ab 0xbe617d81bd05f1) (w 0x18c217dc27106ad 0x1d443a145738ae6 0x1cfe3b0873e8e87 0x17542e883e30b65))) (q (q (w 0xbda3a8c1bf03ee 0x120217bc1bb0382 0xd4a4ebc36306ce 0x258c31949d992c6) (w 0x1d043ad86b493b7 0x277e3a5862693bb 0x16ca4f0c5d311e1 0x184c47349e38a9e)) (q (w 0x184445649e58c2e 0x27a64f289e7914e 0x27ae16082c90631 0xc1a3a6c99b0e99) (w 0x27be1a989ed9292 0x192a350c6a104b1 0xc34489f18ea6 0x80410389f38366)))) (q (q (q (w 0x27de2ae862293eb 0x1d024fcc5ff0c49 0x185c4bf47418eb6 0x22ba4bfc513118a) (w 0x27f64f489fb8bfa 0x1fe24ffc20504b1 0x1a7c1aa4a018bfa 0x192c0014a0384aa)) (q (w 0x266c39c464b8c9a 0x52c34981828c9b 0x1ce62fe85e68d27 0x9a4133823b044d) (w 0x6a40d58268940b 0xc22502ca05140f 0xc9c4a4c3531292 0x282e0a884c29413))) (q (q (w 0x1b0a506c29b0615 0x152c29e46618cc2 0x19c2c546c3835e 0x9ac1ab4a0f80ca) (w 0x174c1d584289423 0x18c2c54a138ba2 0x16842c34a1580c2 0x197632e86ce942f)) (q (w 0xa6c50cc32513dd 0x287610d82649437 0xd5c32ec65d0e75 0xc7c320473b8b86) (w 0x168431e4a1f8bf6 0x288e14d85e89443 0x289630a86190a79 0x131a4cac4f71329))))) (q (q (q (q (w 0x18344a34a27888e 0x119c3064a298382 0xd4c4c482de9457 0x28a65148224945b) (w 0x1324517c5fb0c81 0x28ce0a984c29463 0x1caa4d4c9a90609 0xb4431e472b8e7a)) (q (w 0x90c1324a358c86 0x9041324a37847e 0x28dc3218a39847a 0x28ee0f68264946f) (w 0x9a40f6803503c9 0xa6c1834a3d84ca 0x1ca63ad8728947f 0x29060c1847d098d))) (q (q (w 0x190a521c4610899 0x15942e74a458b1a 0x196c35b82dc948f 0x1ade0a8831c8cb7) (w 0x131a524c4690c85 0x1bca525c36506ce 0x10e436b86f38ea6 0x15742ad4a4d86d6)) (q (w 0x2104138878e949f 0x294e247862694a3 0x2956125827314a1 0x18d2528c8f714a1) (w 0xd3418c4a578b1e 0x296e2c785c294b3 0x60a52ec4f106fd 0x7041484a5f8296)))) (q (q (q (w 0x174c0fa856a94c3 0x12841bf4a638b9e 0x9041a34a65893e 0x29762778a5c94cf) (w 0x15ea534c48f0c49 0x1e6400b4a6b8e56 0x146440747998f46 0x29be28c88b494db)) (q (w 0xdac00189f10dad 0xf601f803d0daf 0xfe14a829913e5 0x183e31c82d10c1d) (w 0xdfa0dac1b5002d 0x14644274639883e 0x29c628c87a693e3 0x2552539c51d1149))) (q (q (w 0xab418e4a758a3a 0x25de4bb81b294ef 0x21ea53cc4670c79 0x14744544a7b8a3a) (w 0x29fe28e878094fb 0x22aa540c51d1065 0x4943e24a838a3a 0x152c29d4a85913e)) (q (w 0x25ee4bd85288a77 0xd5a543c4f30c81 0x194c0d94a899312 0x131c1ed84c28ca7) (w 0x147c07181769517 0x2a3e3ad867e951b 0x2476324891d0c49 0x247c2944a918bfa))))))) (q (q (q (q (q (q (w 0x2a564d687629527 0x14f254bc6490966 0x1b5a29ec6130c2e 0xf221dac3b50776) (w 0xeee26184c100ce 0x2a6616f899302f5 0x183254dc33506a5 0xd4a2f7c2c70bde)) (q (w 0x6542154987930e 0x2a761bc83750a66 0xc622d9c3e70b65 0x160c18e4a9f82a2) (w 0x11dc4cc852c9543 0x240c54787049333 0x1b5a382c12f096e 0xdfa217c435085e))) (q (q (w 0x1752251c4a50946 0x189c1358a8f8aba 0x106431c4aa386ae 0xee408e84b68c73) (w 0x173c12185b2954b 0xb4418b4aa78baa 0x46c0bb4aa9858e 0x28ee51d82689557)) (q (w 0x14aa556c5a70b09 0x24cc16f4aaf8816 0x1d9e3b386489267 0xfec376c6ed0e7a) (w 0x2ace49881769563 0x5dc55ac99305bd 0x2ae603e89ca956f 0x1bf637e87110a51)))) (q (q (q (w 0x1c4623a898f02f5 0x14b255dc40b0b7d 0x13245494abd880a 0x19243b486fe957f) (w 0x1d8c324476988ee 0x2b0e2728a929583 0x1d8a562c4cf1525 0x1d6632487590eb6)) (q (w 0x34c08947638c5e 0x1b7e36f836a81a7 0x18d23b4c0f10ed1 0x246c293496392c6) (w 0x1c5437f475f8ebe 0x246e0cb842a8dff 0x2b1e0c1818d0215 0x192418586610ed5))) (q (q (w 0x2b2e0c687dc9593 0x24ca35dc6d50d75 0x1d6c5604acd81ce 0x2b460788176959f) (w 0x2b4e1f383e30a65 0x1afa36cc6d906d5 0x2b3e18486bf959e 0x130256ac9bd06a5)) (q (w 0x12da56bc3c309e2 0x1b741b54ad9825e 0x1d7e3af86488dbb 0x1f41fb89ab0a55) (w 0x1c1e38a870695b7 0xb7a56ec155098d 0x1a41e34adf81e2 0x18f2570c5870b0a))))) (q (q (q (q (w 0x14aa571c60309fa 0x2a5425a491f923e 0x26f43194a958c92 0x1c0c3b0875715cb) (w 0x1eec28c811d096a 0x1f40bc4703908a 0x2b9e03e87768ec3 0x14ea361c3690d85)) (q (w 0x6b415a453b835e 0x7860d481e0856b 0x112a304c5510c11 0x1544306444b86ce) (w 0x14fe0d7853e8c1b 0xaca1c7c363071d 0xd9c22742b3835a 0x8860d58220889f))) (q (q (w 0x89a111c1ab0445 0x6ac11242278356 0xf1e1b283c6844b 0x792226c3670899) (w 0x6b415b41e58352 0xe461b18390856f 0xac2305c5510c15 0x6ac11442b1835a)) (q (w 0x16c62a785b08453 0xf2a1e4c3650791 0x15342b643cb86ca 0x16d62a785b48adb) (w 0x290a2b5c54d0ad5 0x15445154a4386ce 0x28960d78a249457 0x183a2f7c5510bdd)))) (q (q (q (w 0x6bc29e460f88d2 0x82e0d1820a8a7b 0xe222b1c5450ac5 0xd741e0438986b6) (w 0x8360d1820c8783 0xa7a150c1a50541 0x151c2cf429f834a 0x166e2a3859a8b3f)) (q (w 0x10e221dc35f0875 0x68c104443986be 0x7460d081d08413 0x14e20e7c1a1039d) (w 0x69c29b4539834e 0x240e28d89028a6f 0x2a72503ca071479 0x6bc4e84a3d89fe))) (q (q (w 0x27d60d189f493a3 0xed24ccc5111331 0x143c56243b586ba 0x10be1af842e953b) (w 0x28a24a1c3631285 0x19540014a298356 0x195e32b80028cab 0xa327c64f0005)) (q (w 0x1a240d940038ca2 0x1a2634581b28ca3 0x6ca345c68d0365 0x1a440d9468d8d1e) (w 0xafe35882be8367 0x19221b5c6db06d5 0x1d6c15f46498ed6 0x19ae39e866a857f)))))) (q (q (q (q (q (w 0x19b233dc7150cf5 0x1b5433b466d8daa 0x1a3e3a987188cef 0x19c2348c7530dc1) (w 0x1d4c34a46718ea6 0x1a663a986988d2b 0x1a22327c7550c9d 0x1d2400146898eaa)) (q (w 0x1a2e3a4868a8007 0x1a32358c7490db1 0x1cd41b5468d8e6a 0x1996385866486d7) (w 0x1b9a33ac70b0ce9 0x1c2c37b46d58e16 0x195638586548db3 0x195a36dc70b0db9))) (q (q (w 0x6a400b46578d8e 0x6e60dc80168353 0x5a0d7c1af002d 0x6b400b41ab8356) (w 0x6de0db8016835b 0x5a363c7db002d 0x209400b46dd9032 0x1b9e41080168dc3)) (q (w 0x5a37bc7b9002d 0x1dd400b470b903a 0x2600481c6802f 0x71a007c00f038d) (w 0x201c0e340138026 0x14e61b08538838f 0x14e229bc3610a6d 0x150c29b45398a86)))) (q (q (q (w 0x14ee1b4853a8a6f 0x289229fc54b0a7d 0x11842f7471586d2 0x183e2a8860e8bdf) (w 0x6ba29ec3690a79 0x22240e341af86d2 0x1b1e3f286c6838f 0x1b8236ec88d0db9)) (q (w 0x225437346e19132 0x1bde3e186f68dcf 0x5a385c8910e15 0x147c56840178efe) (w 0x1c1628d87048e33 0x1da239ac06513a1 0x5cc1fd473d8a3e 0x26344ae84b908f2))) (q (q (w 0x2b043b28767135a 0x1d4e4d686ea8e93 0x17523aac96f060d 0x278c12181bb0ad6) (w 0x198c492475b94c6 0x3c00481ac8ed3 0x1dd628c88348ed7 0xd4a3bfc3b90971)) (q (w 0x26b456047b9864a 0x201e1dc8a968fb7 0x89240cc0650449 0x207618e8319047a) (w 0x1b22410c00d018a 0x242425a48258cc6 0x2b043ab89ad0c66 0x1b4c1aa48898cc6))))) (q (q (q (q (w 0x1abe32a86ae912b 0x2426312899108e9 0x2496299818d0951 0x298a3aac7550cfd) (w 0x26c40bc49d18b56 0x175412189e29363 0x9142d84a258b9e 0x4ec18c4a978c82)) (q (w 0x2b4647b85c2958b 0x1b5a574c3330cb1 0xfda575c3870706 0x2b9e1fe842515ce) (w 0x170a576c4db1549 0x103c39d4aef939e 0x2bc64b183548e77 0xfda579c0c10895))) (q (q (w 0x7ac32c46ed8dda 0x2bde412835695eb 0x15741ab890d0c4d 0x2be62e985cf04d6) (w 0xfda57dc40f0b85 0x1c0ad49b19362 0x1f420789b095fb 0xc9c0a3882c9363)) (q (w 0x2bfe54d83530f76 0x454580c42d0985 0x2c161ec84c09607 0x20f2583c9311519) (w 0x10dc1da4b098c22 0x26f43ac86329617 0x2c3e3698ad4961b 0x186c41580e11565)))) (q (q (q (w 0x2c4e36983529623 0x38c25a89af08e9 0x2a6a58ac433091e 0x13244de89db93b6) (w 0x21142fe84ff0f76 0xdfc584884309fa 0x242258bc8311076 0x20941a9490981ce)) (q (w 0x178c2b8862e9633 0x179a2b8c99b0966 0x2b0444487410526 0x1e6c08e8b149113) (w 0x2c560c781970fba 0xfc41da848d08e5 0x2acc0bc80eb01de 0x12e449786ff0cbe))) (q (q (w 0x1612246cac1135a 0x11843204b1b8b1a 0x2ade14d8ab6963b 0x136c19a89650c65) (w 0xcd44ed49658bfa 0x2c7e2fe84db13b7 0x20cc590c6171079 0x2c9601881a89647)) (q (w 0x1904593c31f1631 0xc7c1ac4b29908a 0xe1c1c183b49657 0x123c0718710876b) (w 0x20ac30c883c8e23 0x1eec08e848c965b 0x2cbe0c681930fba 0x1fec41c848f0f36)))))))) (q (q (q (q (q (q (q (w 0x1fec41c8b2e9663 0xd4c50f8624965f 0x1c0437c86d30e96 0x11d40738b2c943f) (w 0x1e6c5488845143e 0x2cb62198b31165e 0x1cc62cd86db0e61 0x2cb459142398472)) (q (w 0x2c244218b1708a2 0x1146418883b06fe 0x1c8634487210ac5 0x14ca594ca911651) (w 0x5442624b2d8856 0x123c48d879a965f 0x2bfe4128afe9237 0x65c3ee8b110f35))) (q (q (w 0x2c5c299842b031e 0xdfc21e84c3022a 0x2c4658b88311076 0x11d43808a1f161d) (w 0x2c1c08a84c3085a 0x65c3ee879b01c6 0xdfc2158a3d031e 0x20cc48d88311076)) (q (w 0x20d458b85331622 0x123c4c3491b88a2 0x6344de8a1f8f36 0x24c43b087dd0312) (w 0x2c1e08a86290bfa 0x1d84341895d15cd 0x287a341c4250eee 0x17ec34187dd031a)))) (q (q (q (w 0x1684321863d063e 0xecc08a8b07108a 0x20c426084c30776 0x10943bb8b091086) (w 0x1c4250fcb170a66 0x24c43b0471180fa 0x2c3e0c687dd160f 0x2c463cd848f1651)) (q (w 0x2b9a587c115161e 0x6343ee892f0dde 0x2c3c26283b31622 0x20ec1bf8a1f08c2) (w 0x1ddc58488431062 0x287e58b8533084a 0x1eec41683251631 0x1a0c3ee818902a2))) (q (q (w 0x130426183b3022a 0x14cc50f8833087a 0x20c441d837f1236 0x1a0e2288835162e) (w 0x2bfc4228b27150d 0x1a0c22e84670986 0x20ec1bf8451106a 0x1eea228cb171062)) (q (w 0x286c4154467963e 0x5443dd882d0c36 0x4540b68a810312 0x5b642187750986) (w 0x1dd40b6843d1501 0x20ec1bf8b0908a2 0xd4a0b6cb171062 0x198c3648451864e))))) (q (q (q (q (w 0x16642cb89768d07 0x246e19389868eeb 0x130a50fca970c79 0x16942e84a97822a) (w 0xd5c32e85c495cf 0x47426d84b495ff 0x23de47b8356961f 0x23da588c2d10c85)) (q (w 0x106442086490da6 0x1e6a58bc16d0836 0x6540c987770e22 0x17f426d87028e23) (w 0x12d2381c7bb0c52 0x2b0424689ad09aa 0xb44306448d823a 0x1e6e0ca88f68eef))) (q (q (w 0x2c7c32487bb0da6 0x1eec1358964963f 0x14cc1f385030ba6 0x5b458f88410832) (w 0x14ca58fcb091086 0x2c7c4228501162e 0xc6258bc83502da 0x188258fc1150526)) (q (w 0x168c2e7855d1246 0x1ddc32149238bfa 0xf6c2c247778c7a 0x15dc119859e9663) (w 0x8601083889667 0xdfa3afc40b0ebd 0x1bc2284c5070a12 0x119453c4b358da6)))) (q (q (q (w 0x18ba59bc77714f3 0x7a40d94b398b1e 0x166e397859a9677 0x242c29683fd1545) (w 0x19243b287130da6 0xeac2e8472f925e 0x841f94b3d8ba6 0x741fd402187ee)) (q (w 0xfca59fc38708ee 0x2a8a5a0c3d307a2 0x1d9448586490da6 0x2c421d4aa387fa) (w 0x2a8a21dc47308ee 0x1c4c4e9852d13a6 0xf741e44aa3925e 0x2d1620589209687))) (q (q (w 0x274e4e98aa31082 0x13b6358870909d9 0x17942f180b70871 0x168c1e18584816f) (w 0x1c2659089d28d63 0xd4a4e9c40b0a59 0x17ec3208aa3863e 0x2ce62fe8b389643)) (q (w 0x2d1e0aa83c50989 0x8925a4c2c70c19 0xc625a5c31d067e 0xff42e74b4d828e) (w 0x2d4616182b2969f 0x2d5618e8b538636 0x253a4b0c96102ed 0xc6a1d4c3a9075a)))))) (q (q (q (q (q (w 0x11321d6c21f0286 0x2b5c5abc4c5018a 0x2d661bc84f10786 0x14cc5adc4831521) (w 0x20ec418863916bb 0x2d7e1ba8709106e 0x106458b84831245 0x248e384883702da)) (q (w 0x1c460c487110fb9 0x20b641686831089 0x23fa5b0c26b06a9 0x2d644914b63864e) (w 0x1c2441b816d1086 0x175e2c685d69247 0x2d960b6841916b9 0x13c441a8433100d))) (q (q (w 0x248c41f8b650992 0x20cc384883702da 0x2d7c42149239086 0x132427a8b0c96bf) (w 0x1c2441b8b5f161b 0x211449188430bfa 0x14cc2418b2896bf 0x2d963848837083e)) (q (w 0x10cc5b284c91111 0x17f44198b5f106a 0x248c1ba86091086 0x2b92304c845105a) (w 0x1c0a444c4c909ea 0x10cc38488370e22 0x2c2430447039066 0x12a40c989bc8c13)))) (q (q (q (w 0x54c22649238a66 0x248c1ec84c1098a 0x2d6441f858f0c62 0x211442185fd09e2) (w 0x12a2491c16d06f2 0x20d458b87031596 0x20dc0b683791246 0x266c41688450e12)) (q (w 0x210c30488411582 0x266c4448b5c8953 0x1c0e42285fd1582 0x2102410c0c71041) (w 0x1b4c381842111ee 0x119a381c8430c92 0x10cc38488370e22 0x12a438188351066))) (q (q (w 0x210c3048709106e 0x6ca233cb09108a 0x85c2da44a984ee 0x1c0e3cd8ad48c13) (w 0x18262c586090b09 0x14cc20f841902d9 0x107c3818840883f 0x20dc32486d316b6)) (q (w 0x1c0e42288430e12 0x17f43848837161a 0x175a3cdc8451086 0x188c317826b0aba) (w 0x1b4c485899b06ae 0x14c432487651582 0x210c2fe8709106e 0x2b822ebc4c9108a))))) (q (q (q (q (w 0x163428186170d86 0x18cc317883f137a 0x2104560899b1672 0x1e6c38184c90bae) (w 0x211441888430bfa 0x184c384883708ce 0x1594512446788ce 0x10b42f345d786e6)) (q (w 0x1b6c30084a88e07 0x157c4fc891d06ae 0x20bc41c89df0ac2 0x1d9448586630ff6) (w 0x14cc24186490da6 0x1ddc2d583e31082 0x210c384883708ce 0x1dda1e6c3cd06f2))) (q (q (w 0xf340b644a98b56 0x2b421e6c709106e 0x10843cdc767139e 0x107c299884107fa) (w 0x20dc23387770b1a 0x20b61e683750e12 0x314422c3c90989 0x22261dd844d001a)) (q (w 0xd4c2fd831f150d 0x20dc32486d3123a 0x20b424184670e12 0x2ca42fd891c905b) (w 0x1c2441b841f0906 0x1b4c0c788f69247 0x210424686490fba 0x10cc38887bb1246)))) (q (q (q (w 0x20e4419882d106a 0x210c38488370ff6 0x1ddc2c6879a891b 0x107c42083fd06ea) (w 0x123425085330842 0x1c2441b83cd08ce 0x2b842b286c2879b 0x2c8a20fc5a1129e)) (q (w 0x20d426488070866 0x1c2441b83cd09e6 0x23da246c84308ce 0x1b4c3848837162a) (w 0x9f42e247118c92 0x1c44591479b881e 0x123441f841f1082 0x13cc29887bb106a))) (q (q (w 0x13244bc85010a0a 0x119c41d8831079a 0xf364218709106e 0x19243698b211239) (w 0xf3658483cc88cf 0x1236345869b0415 0x1c6234dc40b123d 0x23ea384c42d152e)) (q (w 0x173a388c46507c2 0x2d5c26047dd8b46 0x20b61e18aac8ff7 0x20c62d4833f0c85) (w 0xc5c18d80c30565 0x1d943a185e2906f 0x20ee11d828e9073 0x2c2a41fc639129d))))))) (q (q (q (q (q (q (w 0x18e43ee48418862 0x48c26a86d68fbb 0x23ee4ec863291ef 0x5da491c2450c81) (w 0xf7426049bd81c2 0xab418c4aad87ce 0x2b462d6863e9597 0x25da56ac23f0441)) (q (w 0x1a243544ae183d2 0x169c3bb427f84fe 0x29e425346a986fe 0x1912572c5a10752) (w 0x17f431946458bde 0x1d3e3a785289613 0x2c2e13b827b0cb1 0x5ea586c5df05bd))) (q (q (w 0x29e41bf4b1581e2 0x129a1d4c5a10752 0xc72253c37306f2 0xc3c2614a79855e) (w 0x2c8e244852c962f 0x1882594c29b1459 0xde42544b578e96 0x2d6e1bc85b08953)) (q (w 0x11ca5aec43308e9 0x17f44c34b5f8866 0x1aa64bc86a896cb 0x1ba5b3c0e11531) (w 0x49425a43df87be 0xd406081a896d3 0x2db610c831a96d7 0x2dbe19a84e512f5)))) (q (q (q (w 0xc725b8c24b0135 0x7f41324b738436 0x2dde1dc84b696eb 0x2de62af85610ee9) (w 0xc724b1c9631281 0x61c3de4b7b843e 0x296a5bec77909a2 0x126c549465d8cba)) (q (w 0x49c095865696ff 0x2e0e19783529703 0x2e16136826f0ca1 0x2e1e094812d0ca9) (w 0x13fe28184ff06fd 0xf542cf4b898a66 0x2e2e19083528b3f 0x2e36136826f0365))) (q (q (w 0xc725c7c151098d 0x1ffa5c8c31b0586 0x2e4e42a8013001e 0x1d725cac5fd0bc5) (w 0x10343bc475d920a 0x2e660a3831a972f 0x98a5c9c0091725 0xd043214b9b8aae)) (q (w 0x2e7e1a0831a973b 0x9925d0c09104cd 0x86c18d4ba38512 0x2e9e1418264974b) (w 0x2ea60a580f70305 0x98a5d5c2c30c81 0xa241334bad844e 0x119422e84c2975f))))) (q (q (q (q (w 0x2ece29788509763 0x11ca5dac3b90af9 0x1ffa4d7c4b9135e 0xf1a5dbc14d0292) (w 0x2ee62c5858707ba 0xc625c9c8551725 0x11fc0854bbb855e 0x7c40f24037806e)) (q (w 0x2ef60eb826288ff 0x2efe18d80c3062d 0x2e5a5e0c2410ba5 0x5e25cbc82b0126) (w 0x130a5e1c11d0a36 0xa6c2f24bc5932a 0x2f2616382b2978f 0x2f2e0dd8283138d))) (q (q (w 0x297a5e6c6a704a9 0xb0c1a64a5f8206 0x28b25e8c241179f 0x2fc0d64bd3864a) (w 0x2f5e10c8b5497ab 0x2f6613e865d1281 0x9a25edc1db1409 0xd525eec1ab0352)) (q (w 0xf9c2da4bdf864a 0x162c56a858497c3 0x2f8e14d85e695ab 0xb725f2c7410bcd) (w 0x1a7c1294be78536 0xd842a189f28d3f 0x1b2435982dc93e7 0x2fae12285b497d3)))) (q (q (q (w 0x60a5f6c7410bd1 0x13125f7c14b0182 0xc625f8c13d09f6 0x117c2624b4b9696) (w 0x42a5f9cadd089a 0x18c25fac005001a 0x117c226474d8e9a 0x13dc58e8bc497ef)) (q (w 0x2a3a27bca4b06ea 0xca41824a8f87fa 0x16bc3214295852a 0x2c762fe88be8653) (w 0xa6c5e94bf9917a 0x161c1ee858a97a7 0x1fc044877097f7 0x2ffe04489ca97fb))) (q (q (w 0x11d2600c40f0f09 0xcd43e44c0381e2 0x1fd408d87d2980b 0x16942c34c0790e6) (w 0x2a660788a989813 0xc6a605c40b07ed 0x2fae5fd858717d6 0x82610486550d39)) (q (w 0x237400780090dc1 0x240d58262981b 0x240d481c7001e 0x244014c0f801e) (w 0x303a608c86d001e 0x174c42d4c0f838e 0x30561fe840f1827 0x2623a9c75307ed)))))) (q (q (q (q (q (w 0x17c5924c1780be 0x3042592c26504c6 0x190c42f4c118026 0xc6a60cc4c909b6) (w 0x2efc5924c1b829a 0x303e0098c0e983b 0x113a60ecc1d0635 0x1b1a60fc4bb08be)) (q (w 0x4c3f78009001e 0x11a430647ef8fde 0x308e3218c218c7e 0x1dc23a6c74d0c45) (w 0xf8c4f14c25881e 0x60a613c5d10baa 0x6e207bc0f70292 0xc62614c095012e))) (q (q (w 0x25c0d54c2b8556 0xa0c13182670422 0x1d3e3a78624985b 0x2ee2617c0c7098d) (w 0xb2418b4c318e2a 0x7cc0f782629867 0x16a46108830986b 0xcfc41b4c21867e)) (q (w 0x112e22f844a986f 0x30e62638a8b0791 0x29243064c3b818e 0x248e491863c9493) (w 0x30f613482131409 0x2f2a61fc09b0305 0x16a42c34bcb8b5a 0x25c0c14c418426)))) (q (q (q (w 0x83c51c831a9887 0x30ce1608c329473 0x1f5a305ca490c15 0x1e52524c4cf09a2) (w 0x126c3d34c458936 0x312631c85d4988f 0x312e43484d10f7d 0x174260cc58d1831)) (q (w 0xee41f94c4d8b42 0x31461dc83f6989f 0x25c0498095002d 0x310e0838c4298a7) (w 0x14b262ac4471871 0x54418d4c57881a 0x316e159831898b3 0x316a62ecbd5187d))) (q (q (w 0x139445f4c5b93d6 0x23a262fca490f8e 0x17f44764c618bfa 0x1e4c2fe879098c7) (w 0x1bf637e8b5c98cb 0xc5a633c3e70b61 0x86c5dc4c698676 0x275662f89d498d7)) (q (w 0x1902636c58f0fe5 0xb34633c63f18ce 0x184c25d844a98df 0x7545d0444b8bf2) (w 0x2fa65f483508977 0x106e20d842106fd 0x1086017803504cd 0xf844bc89950a15))))) (q (q (q (q (w 0x3022638c4690a12 0x5142624c738426 0x6c0204c75878a 0x19940d9401b873e) (w 0x28405182310036 0x99c03082268037 0x7cc0f781bb186a 0x28e1a08b988083)) (q (w 0xdd41b686390bad 0x16845888a2083df 0x18fc638864283e7 0x14641dc86ec8463) (w 0x19e0338156873f 0x175e291897f1525 0x1bb626486658906 0x18fa588c6390a65))) (q (q (w 0x26b45bb4b998b42 0x2afc3204c719582 0x31de211837e957f 0xc2263cc1470985) (w 0x245435e8255009e 0x8142bc4c7b840a 0x31fe26787e898fb 0x190a484c48f1211)) (q (w 0x7041a54c818992 0x123c3cf43498692 0x320e247879c8697 0x1e621d5c3ab0ad9) (w 0x9144e34c85891e 0x123c3d44c878386 0x126c3d24c898912 0x126c3cb4c8b9142)))) (q (q (q (w 0xdd41bc842a991b 0x6a2648c533191f 0xe42649c14b029e 0x32246454c9586ea) (w 0x322e30d89549913 0x325e133806104c5 0x1fda64cc3e900dd 0x7c41334c9b8c22)) (q (w 0x40c0c14c9d83ea 0x328604a89c4993f 0x152c29d81d7181d 0x132452285c29947) (w 0x216a652c737148b 0x2240bd4ca78816 0x32ae303837e9953 0x190a4adc32512b5))) (q (q (w 0xda429f4cad868e 0x1c562a587148a7f 0x25f229ec54b0a79 0xd9c5b54caf88de) (w 0x307e0628c1e96d7 0x16ca02ec05d07bd 0x146c56c43df8a9e 0x1dae009876a8b67)) (q (w 0x2d7256cc51f1805 0x70c5e54b5d8a2e 0x1cd62a587349797 0x2c3a552c5191549) (w 0x14843b04b0f8a36 0x2bb628c8aec8ec3 0x2c5249dc51b1275 0x14544974b158a3e))))))))) (q (q (q (q (q (q (q (q (w 0x27ce0d389f29807 0xeea610c1c11841 0x68c1044cb1930a 0x13de1be84f68413) (w 0x26c259fc51d167d 0x151c3ba49b18a42 0x107e1b6841e8eeb 0x2de24d7c517135d)) (q (w 0x26144444b798a8a 0x1d2629087489113 0xf1a4e9c51313a5 0x32ce2c2858700d2) (w 0x2d7a3b5c1c70ed5 0x144c6054b5f8a2e 0x2abe2898aae9817 0x1d7a5ebc00d17ad))) (q (q (w 0x1464403475f8a26 0x107e1b9841e900f 0x1b0a65ac32511fd 0x2d222f9c5590be6) (w 0x21b46084b498bda 0x1400381569823 0x32de4ed887682af 0x2bf265cc4c90985)) (q (w 0x16444bb4afd800a 0x10343c94cbb8b26 0x32fe206876e997b 0x98c64b823f044d) (w 0x330e1b989e29983 0x1742177c2ef0305 0x78a662c54d0a9e 0x271a0f1c1bd0c32)))) (q (q (q (w 0x15aa663c1dd03a6 0x1945924cc39986 0x332e26887829993 0xdd41bc845f1659) (w 0x16140348220965b 0x4145ee42218b0e 0x10cc4d74ccd8202 0x333e30d87e6935f)) (q (w 0x33462c38bfb0b69 0x2282669c01317b9 0x335646588b116ba 0x98a4fdc9fb1159) (w 0x25cc3194cd78426 0x2f418c4973961e 0x336e2d6864299b3 0x2b4266ec4330bc5))) (q (q (w 0x190a568c5ad0c16 0x17f44704cdf89e6 0x17f46064ce191ba 0x24007801312ea) (w 0x86c2c34ce399c2 0x3c00981ae99cb 0x1daa673c54b0012 0x4c0d44ce98546)) (q (w 0x33b6207879099d7 0x33be47985fd11e1 0x33c63ea84db1179 0xb52346c68d0d89) (w 0x2172231c46308c2 0x28043fb46c58bfa 0x320e641884c99e7 0x30be0a98c2f0631))))) (q (q (q (q (w 0x16342c789a710b1 0x33de10d8c1c99eb 0xda41b2836f0c11 0x46408b86568c13) (w 0x33e63898aae822f 0x33ca67dc1470989 0xf1456e4cf38c2a 0x295c3268a5a99fb)) (q (w 0xc6c19e8ce88c9b 0xa8c18a4cff863a 0x2441344d018672 0x1ae03581649a07) (w 0x1b0a682c2ad062d 0x2c2c36f4d078c32 0x31be0e08c6e9a13 0x342e2f78c1f0c81))) (q (q (w 0x1832686c48f16b9 0x2d6e6338c2316b6 0x161a680c1431a01 0x1712687ccd10486) (w 0x330c61345c5984a 0x32e62168cb8984b 0x2c223acc7591611 0x2c92387c5290e1e)) (q (w 0xa6c16f4cc382a6 0x344e19d83189a23 0x6242fe89db0f29 0x34564bf86130f62) (w 0x1e9268bc53112fd 0x13cc3cb87b31a2a 0x25fc538851d0a42 0x4c3cc4d158992)))) (q (q (q (w 0x1eac00487ab001e 0x3c004870a9a33 0x2efa68dc8d50026 0x240d54d1d841e) (w 0x46c3e34d1f8026 0x348e0bc893b1a43 0x3482692c3b91161 0x7f41314d21825e)) (q (w 0x3843d24d278392 0x2dfc3cf4d2981e2 0x203a5bfc97f10d2 0x34ae37b881309a2) (w 0x3c00980091025 0xc411382649a5b 0x4bc3da4d2f800a 0x14646274d31824a))) (q (q (w 0x1dfe28c877e989f 0x2132699c11d0f7d 0x34d6694879d01c6 0x5a628cc5110b1) (w 0x230c6964d37801e 0x4c00486dc9a5b 0x303269cc8d1001e 0x1a941fb4c0d8026)) (q (w 0x3c417046a584aa 0x34f608d89bc9a77 0xc1418380550415 0x35061f485b49a7f) (w 0x350e138807b1381 0x238a5f1c43317c5 0x25ca6a2c3f70772 0x2e8a4b9c33509b6)))))) (q (q (q (q (q (w 0x34d455b4d478126 0x7541334ab7909a 0x1ee03d87e69a93 0x1b6a6a5c40b1155) (w 0xcbc5744d4d89ba 0x353e1228c1c95d3 0x354627084dd0dbd 0x2af26a9c3c50b15)) (q (w 0x13846a64abd892e 0x34fc0d881ce9a9b 0x344414d8be70046 0x73a6aac6bd0d66) (w 0x27ec5e34d578046 0x11545264bc7915a 0x1a540e744ad895a 0xf5c2ce41cf8ca2))) (q (q (w 0x293610e82648b3b 0x192a4e2c08d1389 0x1a2c2cd4d598256 0x1a2e21285d28b37) (w 0x356e14382830d09 0x2c6228ac5151631 0x10942ea4d5d9306 0x1a5c34e8d549abf)) (q (w 0x2b401180550caa 0x34445f38307060a 0xd4c36486b30d7a 0x63c3c04d558536) (w 0x358e30888a69ac3 0x9926b2c40d123d 0x1e026b3c1fd04d6 0x15cc5e34d69881a)))) (q (q (q (w 0x1af439f899b060a 0x35541a986c90d96 0xa6c193880910f2 0x92c31489fd115a) (w 0x15ce432884d1ac6 0x2dd24fec97d0cc5 0x2dd60bc830900e6 0x2dd26aac07304cd)) (q (w 0x6ca35fc9310d7e 0x18440f249319a9a 0x25fc644892096eb 0x136c44f4d6b9142) (w 0x25fc6448a929adb 0x35c61d085d49adf 0x35926b9c0ed0c95 0x2c626b2c52312fe))) (q (q (w 0x159c6264d7592fe 0x190c59e85089aef 0x9ac57b4d798b5a 0x14ac2c68c809af7) (w 0x1b444e787130b86 0x320620b83570d9e 0x72416e82ff0ec1 0x168434386bb1982)) (q (w 0x213443286430c92 0x2dd26bec573115e 0x2bcc0894b75837a 0x328c02380410bf2) (w 0x33046978b750d0a 0x273459e86370b42 0x13ec283850902d2 0x22946bc8b191afa))))) (q (q (q (q (w 0x2c9c2b988af10f6 0x6443c087e71af6 0x3202020c19312fe 0x2c9c02088ab04fa) (w 0x6444bf88a10f02 0x1062b988af0326 0x2bda023c4111a11 0x1afa0b4c26b1306)) (q (w 0x21943e2811b064a 0x1040b487e71306 0x5a659e89948083 0x35ba35fcc891239) (w 0xbfc4994af38992 0x35744c18b759566 0x1043f38d35109a 0x2dd458c404190ca))) (q (q (w 0x2da25bac84d1a6a 0x1a543284c8189a2 0x8c0f481ce9947 0xc8c14d82dd1a22) (w 0x20244518af70642 0x213445686490d76 0x260c6ae88650496 0x65c3c04d098082)) (q (w 0x191c0c88c989af3 0x2ec0e082c702de 0xadc158800d0186 0x32662f68640856f) (w 0xc7c19287c5056e 0x22bc4328d091aba 0x10445642b78ae6 0x213443282930536)))) (q (q (q (w 0x1f9c69a8a2c9a13 0x17ec3814a2d909a 0x102381ca870986 0x28b418f88af1932) (w 0x1062b98d09056e 0x10b44c18a97156d 0x227c32085fb0bce 0x1ad432f87411206)) (q (w 0x1044568d110d72 0xadc69a8a2d063e 0x15cc457884d10ca 0x1b5a020cd090fce) (w 0x14c15bc453079e 0x14a429580e901da 0x240c49d85b3096a 0x1b0432f87070e26))) (q (q (w 0xe4c450812f060e 0x13ec2848505113e 0x229445188791306 0x13243f3887b1012) (w 0x27b608d89ec8d83 0xb3e4bf84f3059d 0x1b043e289ed06a5 0xada360c7e7109a)) (q (w 0x14ac07480ed00a2 0xc2c2d984b50a52 0x25ac389817702f2 0x1b24368867d0d7a) (w 0x25b42d942b7825e 0x192c02880530616 0x5dc0bc80e901da 0x6443c0496d825e))))))) (q (q (q (q (q (q (w 0x21e44b6865104f2 0x82a4b6c8091146 0xf3c36d869d0772 0x14a4295805908a6) (w 0x1c3418585b3096a 0x19fc33e896f135a 0x4bc15b835712da 0x141444f83931142)) (q (w 0xc843e284fb0a12 0x21e43608323064a 0x21ec40488a51146 0x13243f3824b109a) (w 0x114c5704059859e 0x12d416d85290646 0xd4c5c58357079e 0x25844d6895f0e1a))) (q (q (w 0x19fc340867d056e 0x228409789030e0a 0x1424282889f0726 0x2294451887909f6) (w 0xade264887b1012 0xc9408d87551a79 0x1e9469a82b70f8a 0x342402082cf00b2)) (q (w 0x15cc457884d10ca 0x1660c280418fce 0x1b240c4897f0cc5 0x1afa15bc04106a6) (w 0x19042fd818912fe 0x2b22167c573115e 0x16416742db8266 0x16615b831f0082)))) (q (q (q (w 0x2541ee85a10791 0x60c31e84c50522 0x2a1406c897f031e 0x28fc6888649022a) (w 0x6f41688d63115a 0x15cc4578241068e 0x1af435986d30082 0xc94426834f0d92)) (q (w 0x9ac43280590f8a 0x2a14381897e856f 0xa6c51f8649022a 0x22bc15b8d63115a) (w 0x1cfc35e86d30ae6 0xc94426834f0d92 0x9ac43280590f8a 0x2f9c6938304856f))) (q (q (w 0x1af46b188ad0536 0x21341a986c90d66 0x219402c87c5064a 0x2c4c38b4059856e) (w 0x25e44bf88a10a56 0x22942e98b3d07fa 0x1b4215bc4c910f6 0x2282167c35319f2)) (q (w 0x1640c2850515e6 0x1062b988af0082 0x25fc4ad82891ad1 0x1f1445080590992) (w 0x352c13588650082 0x13244bf88a112b6 0x219402087c500b2 0x27f436442d184d6))))) (q (q (q (q (w 0xb442798bdf069f 0x1642b988af04d6 0xb4643280410f8a 0x1754697855708fd) (w 0xff42d085ad1982 0x1b44389852b056e 0x228416783531156 0x13242b988af12fe)) (q (w 0x1043e2832500b2 0xd4a15bc2d110ca 0x22bc15b84f3069e 0x1f1419280590ae6) (w 0x28fa020c8650082 0x1a6a02cc6c90d7a 0x1a1c3b042b789a2 0x247a167c52b0e2e))) (q (q (w 0x145445042d189a2 0xd3e3f388af064e 0x2d8c5ba82711af1 0xd3c41988af0fce) (w 0xd3e4c1804110ca 0x22ba2b9c29b13d1 0x1a6e432897f0d06 0x195a35fc2711ac1)) (q (w 0x734056871d0406 0x344451f8537060a 0x22b45e3829b17ce 0x1cfc6b1880910f2) (w 0x250436486b30d7a 0x15bc1a7869b0d7e 0x10441988af064e 0x2502360c865109a)))) (q (q (q (w 0xf9c1bf469f8d3e 0x31f2381c5d3139a 0x194438d85950a72 0xa6c14c864b0caa) (w 0x1c9c63d8305052a 0x1b240e681cb0d7a 0x81419389410d3e 0x21e436088a90d7e)) (q (w 0x20cc42688091146 0x104457834f0d36 0x26a416e429590ca 0xd3e0e582dc8533) (w 0x35622cac2051151 0x1a7e328869b824e 0x10e235fc0e91ae5 0x80c16d46c18db2))) (q (q (w 0x17fc05884390caa 0x2b043a085e50bd2 0x167c2bd42db8db2 0x43c02b8d6b1256) (w 0x1a6c05680f30caa 0xb6c29b82051592 0x196433a868f0e66 0xd3c0e681b30ca2)) (q (w 0x1ca436986bb17ce 0xa6c56086491266 0x228c43c8d63115a 0x104419884d1012) (w 0xc8c4bf82950c52 0xb6e4328d750642 0x6cc29b86010bc9 0x20432a434f8e36)))))) (q (q (q (q (q (w 0x180c3204085810a 0x180e2d085d28b3f 0x9c44558781084a 0x165433ac26b04e6) (w 0x1e0214ccbe90532 0x94a2cac271032a 0x15cc4264705924e 0xd3c4f4457390ca)) (q (w 0x2b410181ff0caa 0x1cfc16f8307060a 0xd4436486b30d7a 0x228c43c88a90cea) (w 0xa640e581cd1012 0x7fc102894a83ff 0x20cc14a82db0ae6 0x7fe432884d0082))) (q (q (w 0x64c101cd350fcd 0x213454482df0312 0xc943e285730b2a 0x104419886503fe) (w 0x1194381404185b6 0x17e4062844a83ff 0xa6620e8c76852b 0x2eb216dc4cf155d)) (q (w 0x112e0e9841d992e 0x15ce0208619114d 0x291a2cac07f07ed 0x108c2ea46758846) (w 0x22449d44238aca 0x1cce2b4837e8e07 0x1d563ea85fd0fad 0x1ce2493c07f04a9)))) (q (q (q (w 0x2a74427494b8866 0xa8635782a092b7 0xb7a357c14319fd 0x8f41a64961963e) (w 0x4da4b6c319063a 0x11e209bc0030cf2 0xf324d4c35b06be 0x1cc0e4825104ce)) (q (w 0x2cc15049ed84d6 0x9e41ab40b3834a 0x3c455a87188543 0xcde346833693fb) (w 0x1a360418087026d 0x2662516c21b1a05 0x121e1c18487080a 0x2c8a4ccc4890a51))) (q (q (w 0x32f45914a3f997e 0x26664cc8a3f09ca 0x12251fc4891525 0x102c3c743af875e) (w 0x10343c54a85881a 0x198c36482fa9513 0x83c1408264952f 0x2ade04487de956b)) (q (w 0x1e5a4adc95b10bd 0x2b862378d3501ce 0x99a579c0e31951 0x347a589c28503a6) (w 0x179a591c1c7001e 0x3032517c4c9145e 0x1fc5014b7591ba 0xcfc66d4bad84e2))))) (q (q (q (q (w 0x1a42c08b42978f 0x2fa61e285889687 0x30363c984cf0f05 0x23ca63bcc7f0ff1) (w 0x56263dc7d3066a 0x47445d4c7d80be 0x137c36f4c7f8fa6 0xcb432c44df89c6)) (q (w 0x326619a875889c7 0x1fc267cc12f1565 0xd1466d4c9b9936 0x15242a2862099b7) (w 0x227c078884e9a07 0x347e09486d69a13 0x8e2693c65f1785 0x8e6317863307aa))) (q (q (w 0x247c4d683cf096d 0x5621eac4cd1582 0x344a69ec005000e 0x35426a5c00f19d2) (w 0x4c69b4d5995d2 0xb1c3b54d378012 0x14003815c9abb 0x3586097884682bb)) (q (w 0x1dba339c67301e9 0x9cc57b4d63864a 0x1a8635082e29ad7 0x2d400186790269) (w 0x12dc42084b48007 0x19e62448626826b 0x1b9a6b9c3390d09 0x35d600780090026)))) (q (q (q (w 0x207c46b889312ed 0x17441228c2692ef 0x4c409986549af3 0x4ce2688aa48263) (w 0xefe09683bf0971 0x7d4552c23b1645 0x21c409987be9af7 0xee408e89b08267)) (q (w 0x32f45618cbe9363 0x24ec3fc4d7d9242 0xf140da4d7f90ee 0x244074d8186ca) (w 0x35d26c1c013001e 0x22d46c14d7591b2 0x103424d876c9b07 0x32fa6c2c5290a56))) (q (q (w 0x34da665c40d1996 0x126c3d94d378f12 0x362624d879e9b0f 0x14b429484cf1979) (w 0x363620588d89b17 0x363e6c284cf1b0d 0x36463d9848b115d 0xc6a6c7cd8f1b15)) (q (w 0x16841104d938276 0x30346238c568443 0x22fa606cd851b1e 0x4bc45f4c479afe) (w 0x8144774c5790ee 0x124c36f4d7f90ee 0x162a6c7c411082a 0x246754d95843e)))))))) (q (q (q (q (q (q (q (w 0x277a675c00f038e 0x118465849df8cc6 0x1904321860d0b5e 0x312e62588668b5f) (w 0x1fd26cbc567184d 0x4744334d998816 0x163c6314d9b8f7e 0x367620b8a5a98c7)) (q (w 0x367e55589030f8d 0x2ce26d0c58f0ec5 0x139465f4da389ca 0x122c4554da5997a) (w 0x122c3e24da78f5e 0x91c6a04da98f2a 0x2b8616b8ae0848f 0x31ba0f7c37703dd))) (q (q (w 0x143c6404c6f8592 0xefe28d83be9903 0x336228dc37b0fb9 0x144c55e47dd817e) (w 0x271e66289c68a27 0x2cb255ec1c115a1 0x151c3984ad188ba 0x147e28f8a988e63)) (q (w 0x12b22cdc5470b35 0x151c2ce44ad86be 0x2a6628e8af28b3b 0xfa28bc5171a89) (w 0x14845ff403f834a 0x143e28786fc95e7 0x2c1a37ec5191561 0x14444cc4ab18a42)))) (q (q (q (w 0x6e0d1801a8a23 0x2dda28dc36f0a35 0x33140ff49998a32 0x4d628c813483ff) (w 0x2fca583c40d07ed 0x4040d54b2d80c6 0xde44224b77820a 0x117e61c844d08be)) (q (w 0x2d7c43c4845965a 0x32aa5ffc35b112e 0x7144ca86410952 0x35062c788c699b3) (w 0xc12596c00d1659 0x1d042b84d458466 0x13cc2994571935a 0x28ac648860c9b57))) (q (q (w 0x2192648c4f3150e 0x78c1784dad8696 0x27543ac41e38586 0x22da6d7c8cb119a) (w 0x26045254db196ba 0x36d64d488789b67 0x6b26dbc24519a1 0x12244344db98556)) (q (w 0x182460e486590ca 0x123c3d646098436 0x30944e34dbb914e 0x21a456187be984b) (w 0x12244574dbd90ee 0x321c6124dbf919a 0x311662287c8990f 0x37063fc807d0f25))))) (q (q (q (q (w 0xc1a036c3e500d9 0x370e19583e58236 0xafa6e2c1fd0609 0x1c0c3f540cb8196) (w 0x1c0e0468a4c857f 0x94a526c1ab19a1 0x1b4c495425384e6 0x371e30d857299a3)) (q (w 0xcfc6a54dc98912 0x35c0894dcb8636 0x372c10a8d4a81af 0x1845cf819e842b) (w 0x280a5cfc1830116 0xc7418c81fd063e 0xc6415581aa9a97 0x4ec37b4dcb8636))) (q (q (w 0x2c9c18d4dcd8292 0x37466b583cc9b9f 0x23926e9c7b90fa5 0x8646e74dd19ba2) (w 0x37566e48b449b9f 0x8746a94dcf9b9e 0x373e6e78dd09aa7 0x5543e782b7116d)) (q (w 0xade6e78dd50286 0x373e43d8aa31b95 0x1b7400a8b271b95 0xc726e8c2b71baa) (w 0x3d26ebc21b0556 0x2acc356801d0ce2 0x1f143f383d51786 0x24bc32f889f1146)))) (q (q (q (w 0x186c51f88a681eb 0x4fc45b87cf09a2 0x374415b86dd02a6 0x13ec26142b79baa) (w 0x37461a08dca947f 0x42215bc2b711c9 0x62c6b44dd5812a 0x247c54984891912)) (q (w 0x13443e74d698a46 0x1e0c0c58b9e9bb3 0x1bfc6d8840d01b2 0x22f4244892f1242) (w 0x35a462f8dd9113e 0x5ba5cfc5230c2a 0xb1c306805b08da 0xd04320831b0632))) (q (q (w 0x1c345498d8b0992 0x61464481870cc6 0x16e2918615173e 0x28ec68082831b05) (w 0x328610c80951942 0x1e0c6508a971069 0xadc5cf818700b6 0x17a202dc61b0fe2)) (q (w 0x1b5a41ac1a5034e 0x2d7c07780eb072a 0x1bfc40b88e716ba 0x1d944858d031242) (w 0x1c4c29484cd0996 0x1bfc5ff88a7125e 0x12244534b9f925e 0x18540258b9f17ff)))))) (q (q (q (q (q (w 0x2e8a02dc8b700b6 0x186c02d408d811a 0x1f1c4ea8c9880b7 0x27ac0f14b9f917e) (w 0x2ffc54e88e883c7 0x162c1b281ac97ff 0x32666eb821b063a 0x2afa650cdd91525)) (q (w 0xd041b883191692 0x16c5ff8ca11ba2 0x12244128dce957f 0x16e30d805b157e) (w 0x1cbc244861b113d 0x1cba02dc05b056e 0xadc02d85730912 0x27441bf405b8c36))) (q (q (w 0x285c11e8abc904b 0x1cbc15b49d18442 0xf1a397c5730912 0x74c13143db87b6) (w 0x8f41104abf850e 0x345f94b49942e 0x31646e58ca180d2 0x2db46e54d019496)) (q (w 0x35a61e28bf296db 0xc6a666c1811999 0x32865258dcb1942 0x32826b4c00d1ad1) (w 0x16e30d805b164e 0x119a593c1ad1695 0x5a2549ca930992 0x328666281698c76)))) (q (q (q (w 0x23a4548868310e9 0x1a0e02d8dc900b6 0x1a0a5d5c2c71755 0x16e02d8dc91526) (w 0xe8e1d183a70225 0x35f202dc61500b5 0x25a45cf408d811a 0xbf42918bff117a)) (q (w 0x1cbc341c05b0c36 0x13943ac4b9f8c36 0x1bdc3708975066a 0x1d660a3815302aa) (w 0x8146bf8ac30fa1 0x148c6de89b3159e 0x2b3c04683cc959f 0x23608a8065028a))) (q (q (w 0x36f436489b306a5 0x1b740a085230cc6 0x37243ac808d159f 0x16c15b8b9f0eb2) (w 0x1394244870e811b 0x1b844ba8955066a 0x51c0a986f70c36 0x1b0c02d8a0f0d06)) (q (w 0x283c5674683811a 0x1a0c5cf8dc90d86 0x2a4c046c05b011a 0x1c1c05884b48d07) (w 0x24bc07a84d11566 0x227c43c87c50fce 0x5340a180f58c36 0x16c08a82d71916))))) (q (q (q (q (w 0x125c248849b0912 0x4fc07a470f8d06 0x45416b870f0292 0x124424d848900b6) (w 0x2a4a07ac683092e 0x54c0aa8c8b0912 0x1cbc046805b01ea 0x42202dc6150c36)) (q (w 0x2366808c5900c2 0x113207ac51d0ae5 0x1474453410995a2 0xb2417846838c32) (w 0x1cbe1a38c908e1f 0x1a0a290c5210fe1 0x146445b46838c36 0x2a4e28c88ba8eb3))) (q (q (w 0x1efa567c51917f1 0x26cc47d4b9f996e 0x25e42994bf9973e 0x358c3bd4bff92fe) (w 0x2d2a645c3531222 0x5545f94cb78556 0x9142d74bf3801a 0x10f43bb85b10382)) (q (w 0x16be4bf84f30776 0x34061bc83dd0ff5 0x2d92084c10912fd 0x35f647488e71372) (w 0x1d6e512854d0eb5 0x6ac18e85fd17f1 0x28960d689750dc2 0x35fe2a6854f0b9d)))) (q (q (q (w 0xc726c5c335130d 0xe941c842ed85da 0x36f628c8866874b 0x28ca6e4c519117d) (w 0x14643e34dcf888e 0x29941f18b369ba3 0x27664ec863087c7 0x16ba582cb050775)) (q (w 0x16be4bf877715a6 0x299459b847b1559 0x18e42d74aad92fe 0x375e02c83528b5f) (w 0x185c2904dd9864e 0x2b8410145219306 0x33bc63d89868407 0x260e4bf85210312))) (q (q (w 0x14840c481511af9 0x1a0c42b4ddb92fe 0x1f4c50d88729bbb 0x25fc290818911e2) (w 0x1f3c50d886e9bbf 0x25fc290818911ce 0x37245678d8a9bc3 0x4400a8a6c9b17)) (q (w 0x9f45774a6d8016 0xd4c63286cf081e 0x111456b4aef930e 0x127c4c586a914ca) (w 0xdec5568dda893f 0x185c30984831962 0x1aa623d84c3130a 0x14840c484831af9))))))) (q (q (q (q (q (q (w 0x544354849f12fe 0x185c30989850986 0x1d644bf852108f6 0x127e4bf852f0c2e) (w 0xcd44c38c6315dd 0x1aa64bf8521031e 0x27e42e186011975 0x273c2b0855f0c4a)) (q (w 0x1b343678aff1216 0x1e4c13e8911081e 0x23bc413889b11be 0x63c4c186a911ea) (w 0x23b2556c97f0a42 0x1bcc2c78537016e 0x187c35689d90d1e 0x33b42df4ad78a8a))) (q (q (w 0x16fe3118c630bfa 0xb7256bc88f15ad 0x103c32e4c63852e 0x1dbc3e8827d1222) (w 0x25fa32ec7d30fae 0x319265dc49f0a66 0x2bbc4ec861f0f36 0x1e6e4bf8521031e)) (q (w 0x23843e68ce113b5 0x1ffc06c8bd295df 0x292c4cf88030dee 0x4400a89d71132) (w 0x1a0c577837f0016 0x13d430984ab0a42 0x32ec26484f109de 0x25fa4ebc49f12fe)))) (q (q (q (w 0x127c4eb8aef9b56 0x1dd414b80ca93af 0x158443e880d117a 0x188c24a849d09b6) (w 0xcd45678d8b0c66 0x1b3448586cb1336 0x372434189f11536 0x23ec3098ace8eeb)) (q (w 0x25fc5c48dd1066a 0x127c5368bff1b92 0x32ec26489d714de 0x29744928520893f) (w 0x127c539897d14f6 0x147402049d792fe 0x29be0a880f494db 0x14844eb84410986))) (q (q (w 0x25fc5398a7b14ba 0x32c2220c49f12fa 0x14cc4eb837908ba 0x29cc4be8a7b14ba) (w 0x29b24ebc97f093e 0x14cc22e84c302a2 0x25f4290868312fe 0x11044eb8b5906fe)) (q (w 0x29cc4be8a7b14ba 0x2932220c97f093e 0x2fd40c1449f836e 0x146628c88bc93af) (w 0x1d664be86170eb1 0x18ca526c27d0c99 0x29ce4798c7b19de 0x29ee4788bd310e5))))) (q (q (q (q (w 0x193620783350c99 0xcd45acc5fd11f5 0x1f3c4f288e91713 0x25404b8a2497ff) (w 0x25fc29084c90312 0x6245778bfe944b 0x14cc30b84c90a42 0x11043ac897f0942)) (q (w 0x18bc19a875497ff 0x6bc24f47558c6a 0xf7c6dd8af8893f 0x634220836d185a) (w 0x27a21efc52112fe 0x294e366890b14a6 0x2dac1ef8a8105f6 0x2fd40be8c390892))) (q (q (w 0x1764341818f14fe 0x14840c68d150c22 0x2a9c2ae875917fe 0xf7e220837712fe) (w 0x29b2537ca6f0a41 0x2a041388aa79a96 0x11242fa8a75012e 0x1cc29086831872)) (q (w 0x9c42fa8aa694eb 0x268c0318a81098e 0x29bc0c1807314ea 0x1a0c0c78a7f07be) (w 0x25fc3ac8bff0a42 0x9f432688ae87bf 0x624541851d0cba 0x25fc290818f14fe)))) (q (q (q (w 0xf7c30e464d94fa 0x1a0c220864d03de 0x7be4bf84c917fe 0x2a021efca5306ad) (w 0xf7c135827104ce 0xd401483b10aba 0xf7e341810b006e 0x19362ec851d13d1)) (q (w 0x1d524d1c51d115d 0x17542c6826b0eba 0xec23aac565148e 0xf7c01485fd13ee) (w 0xa6341810b006e 0xc7c01bcbad1501 0xc7418c81fd0436 0x60405f80288763))) (q (q (w 0x14840c78a7f031a 0x7f462c402992fe 0xacc54082c304aa 0x3d40a88683144a) (w 0x268205fc0730a42 0x2fac18d855917a2 0x2fc0038c5d0436 0x242c1d88029133a)) (q (w 0x244436486cd122a 0x18743aa8a8304fa 0x193407a81511ad2 0x13242978d1503de) (w 0x29fc0c4844106da 0x25fc290818d031e 0x2ffc4d187590d06 0x2fe28e87c48053)))))) (q (q (q (q (q (w 0x6060638b730135 0x130c226800717de 0x3d444483c502a2 0xdd41b9864d0ff6) (w 0x25fc290818f0882 0xa6014875917fe 0x1684541827d0e75 0x193459b88890b1a)) (q (w 0x63c53f837506e6 0x2bbc4bf84f30a42 0x2ffc3ac84410052 0x7be28e88ac8053) (w 0x295a1d8c27d15f5 0xcd44ec43df866a 0x14762c7857a8883 0x22a445583df115d))) (q (q (w 0x345c01443df8f8a 0x10f431c88e48e77 0x25fc2988985160a 0x234430b87590052) (w 0x2f6443a47558c2e 0x2b5a3aec79111da 0x157c2cb858f09ce 0x16fc354879b1612)) (q (w 0x197419a87590956 0x25fc290818f0312 0xa41fe875d0b6e 0x1b2c4cd86c90e7e) (w 0x1b3c4e786cd1216 0x63c0c4865d1536 0x16fe2db897f0a42 0x197662c8b510639)))) (q (q (q (w 0xf6422383c900d2 0x16fc0a884c50986 0x1484341897f0a62 0x1d5423787590052) (w 0xa5c19680ca8b7f 0x164c2c886df0cb2 0x273c2b0861f0b86 0x125436586cf15fe)) (q (w 0x2ab4488849d04fa 0x63c3eb87b30f26 0x14844bf8189031a 0x23bc2db802907fa) (w 0x23d446f889b104e 0x16fa065c68310be 0x32c3aa45918c26 0x16ba065c5910c26))) (q (q (w 0x2c14222843d07c6 0x32c27989851316 0x32e3ac802912fe 0x60a2c8c3351499) (w 0x32c536459380c6 0x2fd42c945af8d06 0x14c426283d90792 0x32c014868312fe)) (q (w 0x16bc3ac852102a2 0x32e4bf8521031a 0x29b22c9c61312f9 0x1ce22d7c6830c26) (w 0x151c274873f095a 0x2fe436480dd093a 0x2a6c5e98d8b0882 0x2b3c6e48caf1ba2))))) (q (q (q (q (w 0x1a0c4f885190536 0x14844bf81891b7a 0x1b5a256ca710b26 0x139c274849d01ca) (w 0x1f4c53d80ad0242 0x235c6ef8a731306 0x14840c4881f1126 0xd4c365899b12fe)) (q (w 0xa6c6e244e7864e 0x1e6c2c689e50b0e 0x1b2435e80cb09ce 0xc9c1a986cf139e) (w 0x3d430b8ddd0a7a 0x378436244e78b5e 0x7f42c3858d13b2 0x10f426181151412))) (q (q (w 0x185c29e84e70c72 0x12b40658985064e 0x1a0c2d780f50e76 0x2da273c97f0052) (w 0x1a3c37984e98a6e 0x127439f83d70d5a 0x1b245cf89d9092a 0xcd454d85fd16ca)) (q (w 0x21ac43087bf10ea 0x12ac065856f09ce 0x16bc07a846f095a 0x139e4bf85210312) (w 0x10b438e85370bd1 0x1b2426186570e7e 0x37407281150242 0xa6c5948a1b06a6)))) (q (q (q (w 0x1f5c43b88f5064a 0x139c42f88271136 0x15bc290897f0312 0x16bc39d84ad0196) (w 0x48432b44e78d06 0x3740728a190dbe 0x1f3424a849d07ae 0x246c47d89d91652)) (q (w 0x1504290897f0312 0xa6c1938885102a 0x21b446e868310aa 0x16bc27388e119c2) (w 0x454580873881bb 0x1e543648a190e7e 0x25fc193818906a6 0x1a0c3ce829b0a42))) (q (q (w 0x3743d9879f0f62 0x37639d84ad0b5e 0x1bd46598535016d 0x21f41b5873f0832) (w 0x136c1eb86c91526 0x12742c685470eea 0x11044ed8a9b092a 0x25fc0c48dd11b16)) (q (w 0x32bc06580290a42 0x29c456785191b92 0x95441e44418c9a 0x29441ab86c9122a) (w 0x26740fe821b00e6 0x185c29e847d17d6 0x54452580290c72 0x10f4065897f0a42)))))))))) (q (q (q (q (q (q (w 0x70c1598a58895b 0x6240c784ad038a 0x25fc29081510d06 0x14840a884c3088e) (w 0x7f410d8036895b 0x1cfc39c8293063a 0x29fc19a8a9b0d92 0x25fc0c4818f017e)) (q (w 0x268c0f780cb0a42 0x1cec261842d095a 0x1484326844102a2 0x25fc290818d01ba) (w 0x2fe2d08cb2806f 0x14840be847d0985 0x37601b897f09e6 0x27443058bcb068d))) (q (q (w 0xdc51081f30b42 0x28343bd417d8196 0x170c0fe827d11ce 0x12fc35e89cf0b16) (w 0x377c64586c90d9e 0x32c01483fd022a 0x14840c4817d031e 0x7be01b897f09e6)) (q (w 0x11064bf872f006d 0x1b3c4e785c311c9 0x11046148a5106ae 0x12040f784470306) (w 0x1ddc1d0858d0b52 0x5f46478ddd0856 0x62401483e307fa 0x14f44168617031e)))) (q (q (q (w 0x262c4c280dd0a42 0x25fc01b80cb09e6 0x1972014c7590c9a 0x10f422387770b02) (w 0xa40a884c50986 0x13cc06585210d06 0x193401b897f0eb2 0x290c51081088053)) (q (w 0x25fc3ac84f30196 0x60434940dd806e 0x2d1c26180dd000e 0x14840c780f502a2) (w 0x25fc3ac84f30196 0xa63268029006e 0x266445f40378cc6 0xa458c40cb91de))) (q (q (w 0x1fa440387f281bb 0x4260148b6281eb 0x1e4a0bec0290fb5 0x6060148cbd0b2a) (w 0x7be014840d059d 0xb3e0148c71118d 0x247a1f1cc6d0fe9 0x3504464442b8052)) (q (w 0x12b603f80168883 0x22c2273c40b1175 0x168459e42bf857e 0x148669883068a33) (w 0x14a2250c4a112f1 0xa447f45298052 0x164620785908a83 0x164e154820f0ed5))))) (q (q (q (q (w 0x365a2cac40d15b5 0x1e400145a98376 0xfdc2598999009e 0x14ac38686e912d6) (w 0xe01483b9081a 0xc6203cc0290b29 0x2e822c9c31b0b26 0xa34608459583be)) (q (w 0xa1c6a4428b8516 0x16fe64e856c8b5f 0x170e0a1813f035d 0x310a220c4411199) (w 0x8640d5460b8276 0x9ac18f8c1c8c9b 0xaf419b465d86a6 0x1a0e01487648cc7))) (q (q (w 0xa403e827d1381 0x1b160148af68d53 0x1c3232ec65d06ad 0xa454a472f806e) (w 0x1e61dc80788e77 0xa41dc87530965 0x2b2c0328d048ea7 0x1d3e014874e80cb)) (q (w 0x5ea0bbc02902ed 0xa4239417b8052 0x14b6014852c88e7 0x5d20bcc02902f1) (w 0xa425b41758052 0x12d601484b4896f 0x14aa259c0290965 0xa4293452b8052)))) (q (q (q (w 0x11de01484768a4f 0x11d223cc02908f1 0xa425c44758052 0xfde01483f68973) (w 0xfd21fcc02907f1 0xa41f943f58052 0xfee01483fa87e7 0x272a3aac02912a5)) (q (w 0xa44e047598052 0x1d9601489b48ebb 0x2a423bac02912f5 0xa4555479b8052) (w 0x205601489328fb7 0x247241ec0291599 0xa43b4487d8052 0x192601486488ed3))) (q (q (w 0x24ba442c0291581 0xa43b348e18052 0x8601480208ecf 0x2b2247fc0291211) (w 0xa421d49098052 0x24560148ab28877 0xf3248dc0291681 0xa449043cd8052)) (q (w 0x247e0148b6e923b 0x20e2490c02916d1 0xa448b48398052 0x24be0148cb4922f) (w 0x3142499c0291379 0xa435249538052 0x1d8e01487628d4b 0xb424bdc0291a45)))))) (q (q (q (q (w 0xa44f642d18052 0xf5601483d492fb 0x350a4bfc0291351 0xa455c49838052) (w 0x26a60148d849347 0x2d9a4dac0291ad5 0xa46d049bd8052 0x272e0148dae9383)) (q (w 0x367a4f6c029160d 0xa460649f18052 0x277e01489de93ef 0x36d2506c0291585) (w 0xa42b84a198052 0x16e014805a8ae3 0xada512c029152d 0xa45a242b78052))) (q (q (w 0x294e0148cf8949b 0x119a52bc0291951 0x349c47040298052 0x29660be8aec88cf) (w 0x1fc536c2650799 0x2c543fb4a6f80e6 0x11de37f847694e3 0x80e69a82030fbd)) (q (w 0x724539c2670799 0x263e4c7847894eb 0x229c3f8851f10ad 0x99401881e494f7) (w 0x19fc4d684b494fb 0xee428b88a894ff 0x5dc4818d328a2f 0x1ee03d87809503)))) (q (w 0x14aa541c07d02f5 0x126436f4a919232 0x25642964a938926 0x2f7c47e8178952b) (w 0x2241fc4a978236 0xffc266852a954f 0x1557 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17780392065163276738257190911547244561),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,3033037474736217297269997036726999103628779534),(16,12323893262000872570952),(20,16980344920),(27,413),(30,16617053857904989653505839888341221385),(31,2028404386284037923462673126735878),(32,117660227911766),(35,18777373921608059924081185396179214370),(44,11843327642267988451354),(45,126456119214177),(46,111611974123661),(50,1094478076094898315),(51,7490215850328657715346),(53,47193029763942231168648880212066566154),(54,941338093692231818),(60,3948040131521341022225),(61,7895918111459421577231),(66,122406174417886809864421391),(70,4908885398647324667572932530233478),(81,1139531114798727325),(89,282270278373146871828672757766),(91,916177787583101432530488442964),(95,9335137998015014060236),(101,104581381609640741120475162),(105,65289853400927223210492040),(107,547234786332095277797200773256),(110,60),(122,8634058098082430205982),(123,842260551761551502),(132,8389091376),(139,123615100178952994481725446),(152,122407096840672632358789126),(153,856725236208822016331158601759),(154,7017998479299053705291418459914246),(155,1825580289944514897476308764278790),(171,837756402579759239),(174,981886983952621703),(180,626470506071744914045481230512),(182,1013422079767593006),(186,1288046537603203086),(187,157232243359766),(188,157232243359758),(189,157232243326990),(190,347),(192,100954603745421208274419759),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(227,107214464712872),(231,247603725590029680316829155334),(232,1324087979945549830),(240,819750800968704134),(241,467997858884264306003884032134),(242,1035927981128999046),(247,436899743470403601),(249,1139543212648267957),(255,8892326058356624605360),(257,963870386419859479),(260,163425616307353245215308726278),(261,10994736874783114616842),(262,10994736881380184383498),(266,76472970648196653763477643),(272,76473450479738993033724076),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(280,76473265980763713637466300),(284,517249969260297448407461202620828797698114),(291,138554573168781),(297,1360149213027319846),(319,2271877479334687806636249575604240),(325,8892168412026620747834),(330,9003105606939358675099),(332,8892357580805304238225),(335,11289668611578937106450),(336,21475172369),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(347,1080990366688133217),(351,86446461225662594498912303),(359,8634085085595334041626),(360,53332421509149),(365,1585335795895246939),(374,842273747041992855),(375,824250551701291150),(379,12416630957),(380,12416630936),(381,21475221521),(404,1139531665762648237),(411,2515266397298923014271456770277404),(420,138551150198940),(421,837753099548024890),(423,8195009590264874506729783550083106),(437,14794739153262386675778),(452,1468220762355195910),(455,117661167575174),(456,126457260597382),(463,58829979648014),(465,7416487435122425118868),(466,128108541304966),(468,76473450479740094625972418),(469,131957033410728),(470,1058449279075721355),(471,1049431081818857606),(472,202317723697169),(474,247615514129584100224161562642),(477,8634067138824709439682),(479,12765628834200420605963),(480,12175328519691929477130),(483,119860459298954),(484,128656552321162),(485,128657491845258),(486,1425454),(490,53332421484570),(493,121510666264714),(495,940910601039015845912944279638),(497,8855491084563197567006),(498,11584825526706189361181),(505,183623811153990),(506,1504246260973486094),(507,183623811153934),(508,183623811121166),(509,183623408467982),(525,8412728724089973784721),(526,8633913992795529773222),(527,76473487400253688167137481),(528,96768768532615),(529,1085494517279621265),(533,6510313552),(535,2028466291749516060052333485178886),(540,12470404365078758055954),(541,846853145309220565352855535686),(544,9298240005718076661856),(549,70729023460506727251017897),(550,1089988771796639890),(551,1089990970819895442),(552,21475860539),(559,73148646149317537614151818),(561,7859263338288086687922),(563,50029859676174),(565,1040432130981970062),(569,1540279456911474758),(570,1540279456911474710),(571,1932092624492609558),(572,1540278906820018198),(575,1049465169229701254),(579,53332153016342),(582,2150183021712667094620374800023562),(591,76171182131329593450250374),(592,76472970819354333613318338),(593,8412728726838417309849),(595,123159866687693),(596,1139543762806735053),(598,5387097863744825712655),(601,1558296054712647754),(602,1558296054712647706),(603,1558296054712582170),(604,1558295504352788506),(605,792729753027223687),(623,123314123386407213708361757),(625,123616354679154344234074141),(627,1080983763846643793),(628,7505368117057444026128614738804820),(629,2028478672963555933725056765018140),(630,2515266406971510306941989988876316),(635,1139531116543705242),(639,8412728729037172129949),(644,9335079443521531822237),(647,34760196396652087829258262),(648,12987642820769193140311),(649,23623114825),(650,6510051359),(651,827014676889547573699134709774),(652,1139543212648112304),(653,8892389116998885998797),(654,13356005721448724906026),(655,391843407506694158),(656,94906506713487256108621874),(659,1585320401323098192),(660,193520556802136),(661,193520556802128),(662,193520556769360),(667,23757406307),(668,23757471843),(669,15705358563),(670,1859799),(671,16242262243),(672,491568),(689,1621357445551554600),(693,128108541313192),(694,131957033337000),(696,1032479775976032704315389599826),(697,14362820694),(712,4612194984015327109137),(713,73450656103665879947215002),(714,1040428282691068039),(717,277331515939561726010775109666),(718,307042076882487431396084695084),(719,1139544311153205436),(724,9298244509318174343337),(727,1085463728806281351),(728,1080994218401956012),(729,12765561280205473407007),(730,1135039063399170220),(735,1080992017096761486),(737,1022419930287661190),(738,111227005224253652019314718),(747,6510313560),(759,16443400371),(761,15235178663),(769,1139543212648169648),(772,76171182131326297667141807),(773,7932942221043364503687),(774,134706416484532),(775,16443482301),(796,8892357587952331268290),(802,9335115471769533120691),(804,432),(805,14351864145614343323654),(806,7158178969948368552070),(807,14499438098204019736582),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,231450889044006),(814,1441258545937244330),(815,3514655),(816,3547451),(817,2515308499047396165929477815418908),(818,14563418204),(821,3481873),(822,3547409),(824,3186967),(825,118477903405421912725274630),(826,1085497268072161425),(827,3547417),(828,206715166138455),(829,3514653),(830,3383583),(833,420),(834,963869287847886934),(835,3547423),(836,14499591230488700059682),(837,1085497267669303441),(838,1825580289944514910987658006249487),(839,3187043),(840,3187015),(841,990912325216264334),(842,3186983),(844,3186987),(845,117570471193471488694116358),(847,16616688732437931716369072554770653190),(848,16624574905800796888285198),(849,3481903),(850,2951812344557387202574),(851,3547439),(852,62124487524369),(853,3186995),(854,14315123807345938333762),(855,68915671624569631903293579),(856,1085496717980950733),(857,3383607),(859,986391134678106271),(861,3547447),(862,3383611),(863,117570471175457090184601610),(864,14942268070955837972498),(865,16242229475),(866,48),(867,711649014735487006),(873,3547457),(874,3318091),(875,2028448957264014187361744988487686),(876,3318099),(877,14942313105852063088706),(878,126453636219014),(879,15052993570294320398402),(880,1089951383434608754),(883,1080944184179867760),(884,3383631),(886,14832836705),(887,3514703),(889,3187027),(891,702641815480746012),(892,3383639),(894,50032745693198),(895,3514711),(897,1058442681200550027),(898,26391433527334),(899,3514715),(900,86446313656174570914635807),(901,1053922586415644778),(903,6973693518111768363158),(904,1026942225639678146),(905,3514721),(906,1859767),(908,1288077325875011610),(912,277330306792363168098576302114),(915,3383659),(916,3416427),(917,3481963),(919,353),(920,277331515939597768003812868140),(921,72846377841457033391915177),(922,1090000867430719627),(924,1666400589322010674),(925,50583642456090),(926,396364600662482975),(927,3383667),(928,3416435),(929,3449203),(932,3357699279667662995487),(934,563013732344332348),(935,63778184724568),(936,76171219020309195453202601),(937,3948017612972844777486),(938,270242368001851406),(940,2080555022),(941,76171219020333936612573384),(942,26390359621646),(943,62128917282904),(944,157232243359761),(945,68727262249052),(946,8389001245),(947,424),(948,950376),(949,1026919683100868776),(954,436899747295887408),(955,1139543762471190740),(959,1558304301049856026),(972,684627416971264024),(973,8389550168),(988,21475319837),(1005,1288061931101593622),(1006,103366643605651),(1015,810742502202261534),(1021,8929215044004330766538),(1023,819735405792378934),(1025,837749804301860922),(1027,58830046847058),(1029,16980418748),(1031,981864992377716826),(1033,1008886590141939808),(1034,3691397142),(1036,1053937981860438171),(1038,8633918497494601515146),(1040,1053958323832209555),(1042,626470506145563411690359947458),(1044,1135006073687965820),(1046,1139539913509396685),(1048,1139539913106481325),(1050,203417369329699),(1051,8929070911221921120426),(1052,63779392733266),(1053,797232803033186448),(1054,47832447205401),(1055,626470506330048875623198916802),(1056,284756435538809090376894529542),(1058,599233709255209286277610487951),(1074,1008923976758140986),(1086,950360),(1090,416),(1092,73148646153823890047664332),(1098,29058629680),(1136,428),(1147,136128400889713847613745612530154444308486),(1148,1504264404458881094),(1149,68727262117948),(1150,2629919),(1151,522465391034163225),(1152,1080987066072694873),(1153,1288079525166702614),(1154,3547184),(1155,2351152),(1156,32438948806682),(1157,3449209),(1158,3088705),(1159,7785480240),(1160,21475762193),(1161,8264979067335235330075),(1162,2080587798),(1163,63778184691792),(1164,2892063),(1165,183624683593798),(1166,6510280784),(1167,563003285641232413),(1168,12765561280206010277917),(1169,139104597278893),(1170,68010194884602205730046111),(1171,1360113478899417105),(1172,1058448728514674830),(1173,21475762223),(1174,8855419025868775497821),(1175,3959816221),(1176,20771215915288153484462606280588328994),(1177,1288059732078313497),(1178,1080949679992578107),(1179,1441271737995706427),(1180,15839617219),(1181,1288079525166702606),(1182,3375152),(1183,8965991420966902775942),(1184,175930249535536),(1185,8892375605098747134086),(1186,1085496714558021771),(1187,139104596893867),(1188,32989308600346),(1189,13651153627726515724338),(1190,68723436568618),(1191,1139543212648366288),(1192,1139543212648317130),(1193,100953939833753197487767566),(1194,963850593868234838),(1195,76168193357941247314985006),(1196,2892097),(1197,9298140897930449190966),(1198,3481935),(1199,3449143),(1200,11437828105237896060950),(1201,4612172457768705810480),(1202,563013181447208989),(1203,1089997568291299411),(1204,707150362641645626),(1205,3383643),(1206,9298001285247925452954),(1207,3416379),(1208,2580767),(1209,4612208486017445126173),(1210,1134987379708313724),(1211,594245071879327059109264850984),(1212,9335079445721964413122),(1213,10552519480646496935950),(1214,3288653839),(1215,188022327369750),(1216,878304192523108507),(1217,25840603807761),(1218,14765744323),(1219,7785349180),(1220,2629943),(1221,16980418780),(1222,3449175),(1223,1292580927314640918),(1224,3088727),(1225,2547999),(1226,9335079443522806939842),(1227,1008923976489705526),(1228,1558304301117038618),(1229,3416445),(1230,986391133402873998),(1231,842260551895662682),(1232,1058448728581857446),(1233,2080555025),(1234,842269348257251467),(1235,1062978718233223343),(1236,1585350641382596700),(1237,2892111),(1238,3416411),(1239,34759975017706604842237978),(1240,4169446095848346984465),(1241,138548934582331),(1242,925743),(1243,126454306676795),(1244,126456320720957),(1245,1089973374874959933),(1246,247725469376651278),(1247,1135035759427665981),(1248,563013732679901276),(1249,8265123215508995563547),(1250,842269899086766219),(1251,1085497268004847784),(1252,1035930179481075739),(1253,76171255868779487197659196),(1254,132505715417264),(1255,3481969),(1256,76473487400253688703828142),(1257,193521630584920),(1258,1135030266030686301),(1259,64684246680382504472526987),(1260,68727262249020),(1261,68727262117917),(1262,3039543),(1263,852056),(1264,8929287095548503801968),(1265,1135037413930401964),(1266,1761394),(1267,14362230870),(1268,933974),(1269,102816753819802),(1270,1504255606821888014),(1271,32989308665882),(1272,10552519480646496935958),(1273,29922832695026112912244742),(1274,2170465435547780508135207559380998),(1275,12987642854854590857313),(1276,206715904262229),(1277,1135040161366581334),(1278,391843407506694170),(1279,11142315338119445266446),(1280,1134993975368638494),(1281,270242369075757070),(1282,8633913992245169733770),(1283,8486322025257252348046),(1284,68723436503066),(1285,990912328639144095),(1286,68725987016733),(1287,129207784136843),(1288,2621617),(1289,8892393616199057277072),(1290,129207784038539),(1291,1139543212648317098),(1292,188030850195478),(1293,517946396431851546),(1294,1058448728581857422),(1295,9335151511563212128460),(1296,1139544862318485724),(1297,13651108582383788974135),(1298,385041),(1299,986406529451376787),(1300,626470808524592267935048097930),(1301,134706416525492),(1302,8670811983992216232071),(1303,111834973213594453799485490),(1304,139100838338653),(1305,990912328639144083),(1306,139104060407989),(1307,1139531663749259406),(1308,842269349196808334),(1309,96218677321870),(1310,1080987620124303517),(1311,1139531116342124698),(1312,8080642289266014240910),(1313,1103514963975757970),(1314,111230510303786039700488240),(1315,1085497268072218825),(1316,1134992874514653275),(1317,14698438810),(1318,7584096344),(1319,1040455772025438313),(1320,131953073455153),(1321,50031738740758),(1322,131951059410991),(1323,157233317142550),(1324,563008783400558621),(1325,13577366650333239574576),(1326,8412728729038447247554),(1327,986406526565638286),(1328,1080963428250878096),(1329,8892393619499203035336),(1330,8412728726839155589314),(1331,851282596235452572),(1332,206715971362841),(1333,1914089222441615402),(1334,96768432914478),(1335,96768431890447),(1336,86447125038209080540717070),(1337,96768164479022),(1338,96766553079847),(1339,1094477526070542490),(1340,1094477525197996179),(1341,8486466144292812767246),(1342,69519950035413760916914343),(1343,1292583676697788442),(1344,10552375365460568563734),(1345,157232243326993),(1346,131951059804241),(1347,1139544861244612796),(1348,126453501665361),(1349,120410617782426),(1350,1288077324264357913),(1351,132502963167313),(1352,157786428899408),(1353,123314123386405014953541657),(1354,176478126538832),(1355,265738768374538254),(1356,1288077325338140697),(1357,21475860509),(1358,68725987041368),(1359,986391685037965471),(1360,8670992143371883397274),(1361,2621629),(1362,1026919682966642856),(1363,1504246260704862239),(1364,134702725243050),(1365,193520556793933),(1367,193521630584924),(1368,2080587793),(1370,842269349196734606),(1371,819741997224288271),(1373,1657386792527921249),(1374,1139543762806472877),(1375,1085468127255675049),(1378,846779546229530781),(1379,557137701925101506208675774598),(1384,1080987619922960528),(1385,130307229155533),(1386,8670987639222433071242),(1388,12617969311018801094687),(1390,986403780672577675),(1391,1396163716932059167),(1392,711652309847171095),(1393,1139544312227045589),(1394,9335137998014879834326),(1395,1085496718383251629),(1396,15089999657227509891106),(1397,2028456387322249135360833805762570),(1398,12765709907790410276893),(1400,563009333223718960),(1401,3154370582),(1402,123616539322239865447612450),(1404,132506990542936),(1406,981886983818403975),(1407,62129386946608),(1409,120960976576539),(1412,1711436585595797564),(1413,15089945614031377539106),(1414,11437508310083813433366),(1415,12765709898993713274909),(1416,72846193360509896266252482),(1417,824254950418817166),(1418,1288077325875011598),(1419,8117553796212002873523),(1421,129207784521837),(1422,1135026960717471834),(1423,103366642786331),(1424,175938840789109),(1425,1026919682631098536),(1426,7158129430352400441490),(1427,5132029044302060292531397067882630),(1429,21476384816),(1430,73148092724462484783751307),(1431,990912328102273183),(1432,1062978719844114637),(1433,7383693401798483610300883088785451),(1434,2744641),(1435,1139543762471190745),(1436,14020088509202183315548),(1437,122105197364106410166902818),(1438,132506990485680),(1439,12619077197077225750535),(1441,15906463915),(1444,76473450479738993235148974),(1445,76473192009122789901680778),(1446,986391685037965469),(1447,132506990739537),(1448,1089975025887764626),(1449,73146911988722182323912850),(1450,8929066404872709161106),(1451,226507180802136),(1452,68727195009084),(1453,76473487395749536770457772),(1454,12618090910408166268950),(1455,12618090910408166268998),(1456,21476286524),(1458,68727194976316),(1462,58639839069354977142194310),(1464,648596970684858415),(1465,1058448728716075162),(1466,1089970077414260850),(1467,7158160953350030549130),(1468,309519165997612314212440637474),(1469,1058448728715903115),(1470,55011991293981364339523600),(1471,1008908581313675322),(1472,123615100291544634567647238),(1473,21475860533),(1474,14315123789751940145186),(1475,122407096840658888262115334),(1476,68727195009053),(1477,21475319861),(1478,14905419600110645796898),(1479,986403780672577695),(1480,102816485294234),(1481,819754099772031030),(1482,1666400589322141778),(1483,55011991501149145550733358),(1484,1139544862318485692),(1485,1049465718582927530),(1486,1139540462862295197),(1489,1085463728873414798),(1490,1058449279075868826),(1491,1085463729074946190),(1492,986375739837407374),(1493,139102986346675),(1494,32988503293969),(1495,1085463728604979342),(1496,120411087610010),(1497,995414826875093046),(1498,1630361895557619754),(1499,6899902026121131114550),(1500,1058470171877130378),(1501,1094478076094660755),(1502,1040428282691272873),(1503,103366643761299),(1504,1085497266528559277),(1505,1288079523287638030),(1506,76472970792326687394119834),(1507,1139543211641364653),(1508,1103514961828012178),(1509,1139543212312354989),(1510,1950085030084952078),(1511,1135011021960085660),(1512,1135011021960126620),(1513,517946396431851542),(1514,873796744135131270),(1515,8929066404873044705419),(1517,70729023460506175280332935),(1518,7158124910807975280774),(1520,1135039063399309484),(1521,111829918476942290041921591),(1522,1878064824006098994),(1523,1396179110363324454),(1524,1062978719373934731),(1525,76171182131347188388020378),(1526,1878064273109434418),(1527,986404327542382734),(1528,1139531115805270173),(1529,8929210537655118815371),(1530,963870386017198219),(1531,1089992620221554834),(1533,129207784546474),(1534,86871082655759),(1536,1008885488952279121),(1537,28723388447),(1538,1008892086827352125),(1539,8855274911783164182555),(1540,1085496717980573866),(1541,1504264404458881038),(1543,8412526042313250930856),(1544,837768498281513018),(1545,8707800051580771631158),(1546,8707682954685549297681),(1547,711653962940539014),(1548,56826228627673894269403165),(1549,846779545692659851),(1550,7158183480145401471146),(1551,133055739748507),(1552,1139543762403811501),(1553,1139543762470928564),(1554,76171219020333934464827560),(1555,9298244509318241452204),(1557,846779546565034131),(1559,986399381686542483),(1560,8670996655217579475082),(1561,102816753819818),(1562,101716571013289),(1563,76473487157030168680571050),(1564,1053962723422060682),(1565,8634062613231090950282),(1566,6862977020473640075402),(1567,52594139911488624389079174),(1568,1139539913509036205),(1569,968370137823658119),(1570,1008892088639234076),(1571,86447494243346119557873678),(1572,72846340947976033335263408),(1573,8265123232005697019962),(1574,1139543212648366256),(1575,1504261105521393734),(1577,788217355763310608),(1578,8634062633022300250250),(1579,9298140900131283918875),(1580,986391685037899935),(1581,73146948904731627220058258),(1583,1135026963334570077),(1584,138553901097075),(1585,1396179110094872614),(1587,9335151511563211866284),(1588,1139513522210095274),(1589,8670987648018593210506),(1591,1139542662825058485),(1593,1085496717980590253),(1594,1058466873409249419),(1595,9298140884736309698590),(1596,990912328639144093),(1597,1135039057962598461),(1598,8043492070650799079567),(1599,8855419025868774957083),(1600,12765583798204147130397),(1601,963870386016690230),(1602,5608467799828595417175),(1603,76171219020333935337275560),(1604,123159664853081),(1606,711652310518538270),(1607,131955691233424),(1608,626470808745939689869910900880),(1609,8080547694432385982598),(1610,126458133012614),(1611,96768768655499),(1612,581900129672843494267743715462),(1613,10604134430),(1614,128104850071694),(1615,968361341395034254),(1616,76473450416684750496833712),(1617,10884029392041627942946),(1618,124528694319546960622256176),(1619,1080963972637270070),(1621,76473598022154291630325941),(1622,76473265944722270892425372),(1624,1053963273782313164),(1625,1062978719844090060),(1627,626468388938756412872705859722),(1628,120406858768467),(1630,1134986279256858705),(1631,702640713217220636),(1632,8744810635517526139046),(1633,66195846802871445708161179),(1634,16175112368),(1635,72846488521905530851418279),(1636,7158129430351393734795),(1637,8043483056850581823569),(1638,7158160955549053804682),(1639,100615917846558),(1640,29059063855),(1641,4624869764775942602002249773301894),(1642,846824135148410040490903928854),(1643,1058442681200779430),(1644,626470808782806145974608036021),(1645,1139543211641249949),(1646,13651113095330339184727),(1647,1139540463198101692),(1649,9298248983227028275317),(1650,1062978719843836079),(1651,124806650757288),(1652,8412557571359201657000),(1653,1026919682631073959),(1654,1089950282312196177),(1656,8929206002164486258781),(1657,1135007722015465502),(1658,500184299868763656465291255862),(1659,8670843516337842946223),(1661,990912328102273181),(1662,1058466323049701515),(1663,68915671624569631903293594),(1664,8929291605748087439565),(1665,25233760344),(1667,16242204855),(1668,8043744286519219970071),(1669,9335142488417951441051),(1670,12618090910408098652182),(1671,9298240006267967250602),(1672,1396179110363324438),(1673,1139513522210095258),(1676,810742502202212376),(1677,1053941280395296874),(1678,846779546028318867),(1679,136128068440738034159215693611858126782470),(1680,981870484633411611),(1682,1008926170479853643),(1684,963853886832238615),(1685,67707889381477186628796509),(1686,1008905284121591904),(1687,70729023428980979902242951),(1688,711654509138894875),(1690,963870386016215063),(1691,810742502202146832),(1692,126455918198952),(1693,1396163716931960863),(1694,981871590655615111),(1695,777516413555760094553181634604),(1698,11585046203638290464813),(1699,1085463728873529489),(1700,792729753027199111),(1702,122408351372412926619615298),(1703,71636012991137276994363562),(1704,123315045737123898500644930),(1705,1058470171944280203),(1706,96768768655375),(1707,1324083581899038743),(1708,2535548817784198423396314847182882),(1709,8892294512816187367510),(1710,1103507265045233832),(1711,1085495068646047889),(1712,6863008500583537827867),(1713,702640710801121296),(1714,6510313489),(1715,96216797290539),(1718,8043744255183340355613),(1719,1008923974476505180),(1720,1085495067035623600),(1721,64684505060910222651138134),(1722,1080962878159519856),(1723,9335137998015349260457),(1724,9298244509318241558704),(1725,1049464069583937707),(1727,16175112400),(1728,8670956114573656211590),(1729,981883686357368922),(1731,1134990677303369817),(1732,837753100084912186),(1734,131956764057681),(1735,1010193227901060130431339872281),(1736,9298122867041077305433),(1737,846779545692659869),(1738,1058470170803527819),(1740,1080950778497736734),(1741,8043618171433854951451),(1742,111225787599529899735777297),(1745,114852565067384285721010205),(1746,9297861653862831333457),(1747,8855401009271242760281),(1748,7895909108658951888924),(1750,963872585039945786),(1752,103371644061172647422779414),(1753,986395533261389980),(1755,76171182140359338062487722),(1756,7158178974346951868550),(1757,126458199736409),(1759,1135030265761988697),(1760,1134993977180651535),(1761,11585118260681968443421),(1763,12483747926),(1765,58639839069354975732777094),(1766,6899798441129537486876),(1767,990912328974688403),(1769,1441283832623792187),(1770,7932924206644854997131),(1771,517946946456313882),(1772,563013179299782682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33fa556c11b02f1 0x2d436b4ab3828e 0x2ba41a940b588aa 0x16b45e04ab99aa2) (w 0x26ae4d5852a9583 0xbea4edc4e513b5 0x1cbc2934a95952a 0x2240ba4ac38912)) (q (w 0x2b2e34386489593 0x2545d34acd82ea 0x2b5e0a68b7a959f 0x332256dc0370d91) (w 0x7f44a44aef801a 0x2bee10d8a3a95ef 0x2422580c26b0a81 0x185c1c84b05840a))) (q (q (w 0x7a45744b078902 0x30e258cc35706a6 0x29a2594c1530182 0x16945f54b418bfa) (w 0x10cc39d4b458b0e 0x146c2b38824968f 0x146e1b983790832 0x2d7a412c733107d)) (q (w 0x10cc25c483f8dfe 0x2d9e164864096c7 0x3e007800919a5 0x98a5b4cc33106d) (w 0xa6c4394a7d94fa 0x2dbe13483cc96d7 0x2dee112806917e5 0x12a25cfc4f31111)))) (q (q (q (w 0x24a41e64ba18a02 0x16ac2d08cb09783 0x18dc523897897b3 0x9d432c4bdf8a66) (w 0x25e4298841e97d7 0x5400b441f89e6 0x2dec1114bf38022 0x14cc1fe83f68447)) (q (w 0x8560a6821496f7 0x14aa25ac4330969 0x1ee43e44bf992b2 0x2a044334bff90d2) (w 0x24e411849f193e2 0xf6465949398b42 0x86c32e4c0d8b0a 0x30b618f85409853))) (q (q (w 0x3d2628c27d0d89 0x22142198741145e 0xfda07ac7e70fee 0x2f9444245178a2e) (w 0x347a5f2c433145f 0x135c26984b9077e 0x201c1c38383135a 0xefe1dc8749110a)) (q (w 0x134e2a485431071 0x135e0d181a70af9 0x1d24269835b077d 0x221439484d70866) (w 0xfc423c43bf8772 0x1d9a0bac4b902ea 0x2cd41fb43f192ba 0x134e61483cc88f3))))) (q (q (q (q (w 0x135e3f3807b02f1 0x2ef42aa8ae70d09 0x155610d8d5b04c6 0x14a23a4ca6b0ecd) (w 0x20c35f4a6b899e 0x2cd619e8d7295cf 0x1b1262ec5670ba9 0xcc1c74c6584d6)) (q (w 0x31b60448178871f 0x2762638c72b0ecd 0x25f41704c8b8b1e 0x32a618f80dc92fb) (w 0x1e02657cd8f0a55 0x26d44194cb5944a 0x332606382b29977 0x194a669c4170a55))) (q (q (w 0xb7417082bb015e 0x9dc36986bb06a6 0x228c362864904f6 0x10442682fd1012) (w 0x169c1e189a6815f 0x1a0c15d865a8b4f 0xd5c11a827b066e 0x57c01b86c906a6)) (q (w 0x18a417e88091146 0x1f9c57381788ca7 0x45443c880902a2 0x2ed42f084b88cb7) (w 0x196c44f85e18772 0xc6418b811503fa 0x197c16e82e10526 0x23844af872b135a)))) (q (q (q (w 0x19443418767110a 0x8d4196827b1152 0xd4c1ab8c29063e 0x21ec40488a30d92) (w 0x32ec05786530f8a 0x2be01b8041109a 0x644329c1870405 0x1aec3e2878105c2)) (q (w 0x1b143248a9b04fa 0x2bc45780370d92 0x13941ef40af909a 0x2a8a1efc7c5115e) (w 0x1044215465b8d92 0x6cc32c86db09be 0x9dc2488497065a 0x1b14526835304f6))) (q (q (w 0x104643c88091146 0x14b24d3ccaf0bad 0x1042573c4150932 0x194c40a44118d92) (w 0x9ec13b83370576 0x1f140c886c506a6 0x213440488a30822 0x18a4364804105fa)) (q (w 0x105c5228cd28823 0x1c34208878104fa 0x3672208c65b0e6e 0x2b9c55c465384fa) (w 0x1b1458c827b134e 0x194c3c081910f4a 0x228c20888af07be 0x2bc2db88791012)))))) (q (q (q (q (q (w 0x1cdc38686c90ade 0x24c13343df8eae 0x104605781c91976 0x1f9c10189611265) (w 0x9ac020884d0822 0x1e0436281970f4a 0x196c1ef88a118a2 0x2384324865f0d76)) (q (w 0x319413143df806e 0x22a405781c90436 0x2be0208cbb07be 0xf7e19d8aa90c7d) (w 0x3122208c21b142d 0x194e4bc84fd0aca 0x190424186071621 0xd4c18f86530052))) (q (q (w 0x1c82329c0370d92 0x2cec16e465b83d6 0x15e41ff85dd0db6 0x18fc264858d0856) (w 0x188c24885fb0c82 0x2284289865b13be 0x202445182b90ca6 0x22ac452887910f6)) (q (w 0x1aec3a5870d04d6 0xc7c3b3872b0c92 0xdc3648353046a 0x156c1d0838e8bbb) (w 0x159c0eb8c5d04ce 0xe3c2ee8684871f 0x1b2432e81fd041e 0x22b4426887b006e)))) (q (q (q (w 0x2bc45584111152 0x229c362826b0082 0x307418f874c8743 0x21ec020855d0b92) (w 0x17762c680af1156 0x2dcc06284bd1465 0x28541618955078e 0x28744d08c1d0062)) (q (w 0x2fec2c5887b0b96 0x31aa062c21b0b0e 0x2e943e28a0f028e 0x266c318831f066a) (w 0x163413583570d96 0x172e020821b0b0e 0x1a142ee80c50ba9 0x86c2c385cb177a))) (q (q (w 0x2bc455804118e6 0x17446a78c26818b 0x188c486865c8b97 0x21ec63285cb0aba) (w 0x31405788ab0082 0x15743b445cb915e 0x83c6328c270bbb 0x1044fd80c50b96)) (q (w 0xe8445780af1156 0x330c6b640c58c3a 0xb0c3e28b7311f6 0x319460e831f166a) (w 0x6f443d88af13f6 0x2bc45586c30aaa 0x104062853f0436 0xb0c2d083de8587))))) (q (q (q (q (w 0x14fc36185550436 0x2bc4558041018a 0xb0e3488020818b 0x188c1ce85630e3e) (w 0x22821d0c3b30c4a 0x2884264852b0a62 0x242c38983a10bf6 0x1b2436686d10dd2)) (q (w 0x253c13583fd06aa 0x79c2b38d77063e 0xf7c61b8685106e 0x168402085890d86) (w 0xe8605788ab0a7e 0x8c414c828f0a31 0x9ac2ae890e8533 0xa642aac5d30b9e))) (q (q (w 0x11a42fd88a510f6 0x22ac2d0863f0c86 0x16846114299815e 0x2eb22e5c53f037a) (w 0xa343c085cb063e 0x1a1419d82988b97 0x172c6bb42998082 0x22ac06288330532)) (q (w 0x85c0fe86c3015e 0xe8629f80410742 0x14ac257804d026d 0x3a426b85e30142) (w 0x1cfc335871301da 0x1b3c36889830cfa 0xbec3f3807b0d92 0x6443c0818504e2)))) (q (q (q (w 0x202445089171912 0x22b402082fd10f2 0x213429a80c51066 0x1363e283a113f6) (w 0x13203dc4251969 0xff403d88a113b6 0x31441980af1156 0x1361d089fb115e)) (q (w 0x177403dcc650ba9 0x2bc45589fb009a 0x138c26f404d8742 0x144c1a981910f8a) (w 0x228c137826d1912 0x228441988791012 0x1b1405788ab084a 0x10ac01b870d0d92))) (q (q (w 0x22ac21288a1123a 0x32d406283fd015e 0xa62050c0c51066 0x180c4a7821703ea) (w 0x2bc4558041142e 0x1da2026c0c5009a 0x1ee03d855d13f6 0x2bc45580a1009a)) (q (w 0x201c2ed8576809b 0x190444f84c90772 0x1da419d860719b2 0x31742b2868506fe) (w 0x16342d585ad114e 0x31942ea85d30aba 0x22ac452887b0082 0x22a405088ad015e))))))) (q (q (q (q (q (q (w 0x1ec02687670e56 0x10605080af1156 0xc5a026c3b90e91 0x2a6a03dc3191032) (w 0x133c21540a195b6 0x1042ec89e8815f 0x2c940a480988083 0x303a062c26515de)) (q (w 0x1dfa09bc33d0672 0x213c42c82998866 0x1fda1d0c85d067b 0xa663f487f30532) (w 0x2c422980530dad 0x1c1c1ea89210b66 0x238432f8179003a 0x175c1cc811b122a))) (q (q (w 0x2c9441543998856 0xc2413581fd040a 0x19243308325125e 0x45442c884b108e) (w 0x1c002845e87ab 0x2dcc01a8bd4895f 0x2d7442744d79252 0x1b2442f86f909e6)) (q (w 0x1ef419287b916ca 0x175c42844e38312 0x2174641804109c6 0x138e26486110c2e) (w 0x41c0818bd70ffd 0x184450345cb8c26 0x2d822edc21917ae 0x14fc2ad45dd8da6)))) (q (q (q (w 0x32741d545e38c22 0x10aa1d5c55b0b9a 0x5f41d0465389ca 0x185c2ac80411772) (w 0x9a451d81e50c22 0x211c192812515ee 0x12ca335c84f001a 0x26b408883a102c2)) (q (w 0x343438086fb0cee 0x184442e8c830866 0x21641dc80410f3a 0x135c42b8111909e) (w 0x6340c180d90206 0x34425866b176e 0x211c271885682c3 0x60c61c80d909ae))) (q (q (w 0x52c3498ba917de 0x586425800d02c2 0x281c5fa80691481 0x12ce0a78183031a) (w 0x7961348a3b03c9 0x213c092894903fa 0xc940b087ff0966 0x2c045774125908e)) (q (w 0xc940928617158e 0x211c0b087ff1096 0x2edc2ed89a4824b 0x4960b087ff024a) (w 0x215c30884af0221 0x364002884b09ae 0x44449788468223 0x634083842104d6))))) (q (q (q (q (w 0x1502088c1250306 0x211c192816184fa 0x16840f98cac895f 0x13cc51b84af10b6) (w 0x359c4a444af8f7a 0xf54257885f0212 0x14423815b064a 0x44408a8125000e)) (q (w 0x56e0c787790f7a 0x1c9c4cc8c190af5 0x215a1eac3b912d6 0xcd41ac44af83be) (w 0xe042ae85e286b3 0x320c02089af0c4e 0x215c308861710ba 0x21641dc83d50e96))) (q (q (w 0x9a449481fd0622 0x56c0a8884f095e 0x4940888115031a 0x4960bf81118f7a) (w 0x18720adc47711c1 0x2b6c3dc43d58bb2 0x12be30b885688ef 0x217c4f185911825)) (q (w 0x132429884f309e2 0xf6444444b390b2 0x9742598b2f0a66 0x110c063831d041e) (w 0x25c04a87ff1872 0x1de40928477108e 0x12bc3de81110126 0x58c01e809e87b3)))) (q (q (q (w 0x19b44d684b90246 0x1bc437584d509b2 0xf61dc83f70ea6 0xff429984c9100d) (w 0xf644278433007a 0x1ff4424885310b2 0x6343ce80ab00e6 0x24c3bc84af0082)) (q (w 0x25404b87ff0f7a 0x1d1a01ec5d90222 0x17cc2f489a10bba 0x12ac2198c6b0a6a) (w 0x17cc131409f8526 0x13cc1a68bd1168a 0x31c04f884f0986 0x2e945b9831f054e))) (q (q (w 0x12bc020803d0436 0x4943de8477108e 0x44404a80970ffe 0x58e2248c38807b) (w 0x23da1ecc61110ad 0x201c59f83830806 0xee45af89530742 0x212442984ab0866)) (q (w 0x1bfc377885d0ffa 0xe8642c88e10e0e 0xf741fb825d1829 0x31c44483b3063a) (w 0x213c61c8bb1165e 0x24c3bc80730742 0x25c04a87ff0156 0x238437784830082)))))) (q (q (q (q (q (w 0x27c505884e8157 0x2e945b9831f018e 0x217401e852f0156 0x211c257804107b2) (w 0x25c3ff812508ee 0x6243de8111012a 0x14a42068b7c807b 0xb4204fc72f0a5a)) (q (w 0x62c3de8779081a 0x27c24d879d030a 0x214204fc03d10a2 0x103448e803d0912) (w 0x1ef2055c03d10a2 0x2ca422f411188ee 0x5444ce8bd709ae 0x4940888846824b))) (q (q (w 0x2ac3bc8093030e 0x1764425809f109e 0x5f44cc409f88de 0x213c63584d110b2) (w 0x214423b884702a2 0x454002853d007a 0x27c02081070306 0x103448e40ab812e)) (q (w 0x1e743bc849b024b 0x1ef4168c185030e 0x2ae01e88510156 0xb4601e82d110a1) (w 0x134442784471415 0x31ac4a943a18992 0x27b41d98a27109e 0xe84295870d0dd2)))) (q (q (q (w 0x1cc5cb80930ef2 0x2f5c2e587ff0306 0x1ef423b8847176e 0x10429e80ab05a2) (w 0x214412585d9013e 0xf6442e403d807a 0x1d8a01ec03d013f 0x80c3ae40ab8bfa)) (q (w 0x130403384c285a3 0xe86175831c80cf 0x2d6a1ecc61911c9 0x136c3e843dd98de) (w 0x31c42be440391de 0x12be49b88668887 0x21ca259ca7110b9 0x166a26bc8bb025e))) (q (q (w 0x87c5a944e387ae 0x1c643f544f195ae 0xc6430784c28a5f 0xf322bec5ed0bd6) (w 0x7f44a645918506 0x6ec2d689c68b97 0x17ae14d89088bbb 0x2ef21c6c38d0ab5)) (q (w 0x262422845ed850e 0x15dc447460f9a22 0x6ca2bbc35d06c2 0xc84328461d8642) (w 0x20540b986bf060e 0xfe3248661007e 0x340a988211871 0x11602281128cd7))))) (q (q (q (q (w 0x253a213ca3d084d 0x364a336c60303ea 0x1b0c63546778682 0x30e0618c7c8d23) (w 0x306a349c3411589 0x2241fd46cf843e 0x1bae04483cc8daf 0x1bc6078898f1629)) (q (w 0x1daa0ffc71103fd 0x2afc13186f98506 0x2f3432447118546 0x17162e287f48e43) (w 0x11d2393c48b0ed9 0x1a0c4c685d71972 0x140419f83288e93 0x14066d388c88653))) (q (q (w 0x23223a9cc770fd5 0x1dba3b1ca851802 0x2b2c49d477f866a 0xfe620783f88f4b) (w 0x303a40cc07d0ef1 0xc44661444b8896 0xe3e143838e9043 0x3122415c1c1186d)) (q (w 0x273458847338e66 0x2994588483386fe 0x229e0aa86e0909b 0x229a426c4f31099) (w 0x122429448a782a6 0x2426244852c91ef 0x243e1ba843d1789 0x54404b81050305)))) (q (q (q (w 0x106c21e83ba9243 0x24ce3ee81828837 0x373249bc3411699 0x85c6044953829a) (w 0x13e627c84a892c3 0x2b3a4b5c01115dd 0xf9c68042118422 0x260e0068b2887cf)) (q (w 0x58a4c4c00d196d 0x33140ff4163801a 0x243e1be890e83ff 0x8c24c7cd7f14c5) (w 0x6fc41242319016 0x146e1bd851a9017 0x1232007c1c7001d 0x151432d448d8346))) (q (q (w 0x2360a6808c8cb7 0x109a05ac35f0169 0x34278442786ea 0x20962a88bde89e3) (w 0x2cb228dc36f0a35 0xde421349a782aa 0x26be10d8b44884f 0x17e2001c0790005)) (q (w 0x1c4c4e940798afa 0x1d3a2bec92b0da2 0xcec673474f8912 0x1d3c3f5492b867e) (w 0x276e136865a8e9f 0xcb4027801f0165 0x2c5438c8d3b15be 0x1b4c34386bb06a6)))))))) (q (q (q (q (q (q (q (w 0x13e1358d54803f 0x2132059c40d122d 0x186c1f3484d887a 0x1b6a2d8c5b10c2a) (w 0x22da26ac4d909aa 0x1fc3c744d98a2e 0x36443298da88a2f 0xfc426c4917923a)) (q (w 0x24746d285d693f7 0x259e4b38a2e940f 0x1daa513ca1515f5 0x289c6354a379756) (w 0x16d62da8cb2944f 0x30342e98d7b0b9d 0x213a2d1cbfb0b46 0x5e251ec7a701c2))) (q (q (w 0x2624bdc97b1b36 0x1ef2522c007001a 0x11040264a63823a 0xe62220c8b1118e) (w 0x168c05f439989a2 0x238432f8c6c8b47 0x1fd413e877094e3 0x2ae604487f49553)) (q (w 0x21da064c0f90191 0x3e64d987bf066a 0x131a37cc2870df1 0x258a4d9c4c517ee) (w 0x17646834963864e 0xc9c14d88f4958b 0xeaa184c3090616 0x23d2185c58304b6)))) (q (q (q (w 0x3c43f843ab99e2 0x39c3d64ac790ae 0x2b3e03983fa9597 0x1482563cac708e9) (w 0x592290c7b5064a 0x19bc32c80cf046e 0x13aa067c36b0dbe 0x77c134416587ae)) (q (w 0x13ae06c8814846f 0x23fa337c6170081 0x1f46b14ae78866 0x1de44d8885895df) (w 0xfda4d8c85b0f7a 0x30c18b4af78772 0x18c1ed40c38636 0x47469887be87b7))) (q (q (w 0x5da58ccd2110ce 0x2a643ca4a7f94fe 0x2a660448bc30f8a 0x3c432f87610ef1) (w 0x24ba594c91511c2 0x8144a4492f84e2 0x1684571880a965b 0x2b8e6b0884e9017)) (q (w 0x2412597c2871aed 0x2242334b3594aa 0xdd43068a1e9677 0x2f944764b3f86e6) (w 0x1e9a5a2c04d1152 0xeea534c89f14d2 0xc5c2f788310652 0xdc419f8643047e))))) (q (q (q (q (w 0xeee0e089230c1a 0x109c647818f1a79 0x29a454c80f4884f 0x197c0b68c8f032e) (w 0x3d6341890b11c2 0x29a421b82091689 0x239c0cb8087145e 0x11ac3f88c8f02f2)) (q (w 0x242c2bb80f50496 0x238434187290cbe 0x854357805f110a 0x6ec21381b70096) (w 0xca417e822b0386 0xa4c5df858d0bf6 0x8fc18d8115062e 0x190c2d68831167e))) (q (q (w 0x14cc3068371067e 0xeec0e089231456 0x704611405f8c36 0x33441e640f5867e) (w 0x2d1c45d416d8c92 0x98c0b688ab11e2 0xc5c264861b05d6 0x90c11f831b022a)) (q (w 0xcfc02f84f301ea 0x2d1c58f8a2e80bf 0x2af402f40f58866 0x1e5a02fc615067e) (w 0xb345b34215891e 0x175c665891c8457 0xda41b2858a847f 0xca661482438436)))) (q (q (q (w 0x1f243f58a9710d1 0xeee283859e867f 0xea2213c4891239 0x19b4147443789f2) (w 0x24fc5b9446b8c06 0x168459880be8a0f 0x15de202842a817f 0x99a1d7c1f9075d)) (q (w 0x163c474459f998e 0x17be13889048b1f 0x1abe47483350f9d 0x2c72418c98b146d) (w 0x248e2f485e50866 0x22cc46d8cdd1145 0x1e4a451c5490a86 0xbc24a5c7831296))) (q (q (w 0xbce5528ce905e6 0x17602e82470b09 0x1fd426b8a8d0f5d 0x262e37f8474848f) (w 0x1ecc3fc8c571519 0x29a65128784946f 0xad617886150569 0x98a546cc89130d)) (q (w 0x2a660ed820f0506 0x2a965b98bcf1749 0x2aa530c1bd14c1 0xdc38685270b72) (w 0x14dc5748c8a8a4f 0x15843418743016e 0x1bcc01b874b0c46 0x35446a686ad0e36)))))) (q (q (q (q (q (w 0x13843cd8489092e 0x1edc3e58a4909ba 0x1f242fe86290f82 0x2de415d834e816f) (w 0x16642fe86230ac2 0x2ac3a185970db6 0x1edc3e5868316b2 0x15862fe89c10f82)) (q (w 0x124424b80370e96 0x2d5a2cbc0b70f92 0x2dc2cb80370a4e 0x189205bc5fd0f92) (w 0x157c31145278bfa 0x3e467287ba8abf 0x14d40cb876f0bde 0x125422987951072))) (q (q (w 0x1d2c2c6855f0ac2 0xdc3248b590156 0x18a44e087d10f36 0xec2055c0b70bfa) (w 0x1dbc13e85410c5a 0x2ac01b8737032e 0x384541455f816e 0x1b7c1e880208ac3)) (q (w 0xd5c5c18b0b0dca 0x1b243e087b70f96 0x127424a88e10dde 0x123c29983fd006e) (w 0x120c05584c90f2a 0x8605b855f0f36 0x2bda055cdb70b0d 0x125620780b780fe)))) (q (q (q (w 0x28722afc27d0f19 0x2ed440d459780e6 0x1a6a2ccc1a3034e 0x1de0bd817700ee) (w 0x69e0d181a70af1 0x23d22dccb8b0d3d 0x343c304462d8142 0x1fda055c21b0156)) (q (w 0x9a43c880971562 0x182610d81df145a 0x1cd419a858d15e1 0x6bc45387d50756) (w 0x1b0c47a86090b86 0x86c18d8bbf022a 0x25c04a86e08757 0x182624489e88b87))) (q (q (w 0x15f624d857d1085 0xaf411a839b0cb5 0x1b1443e89df123a 0x1ec424d882301ba) (w 0x33ea2bec7b10afa 0x101436f469f89f6 0x2a4c2eb891d0996 0x1b9647087131556)) (q (w 0x2a5239ac26f0d89 0x63c3c847958936 0x210c32486d305f6 0x3723ddc57d1196) (w 0x4643258b85065a 0x36c06f81950faa 0x224579890502f2 0x1fdc2f787910d0e))))) (q (q (q (q (w 0x208c44b88db0f76 0x1ec42be88cb0c92 0x65c3c8457d9086 0x24142be884304e2) (w 0x2c425c45ef8c92 0x26d442144b9922a 0x1c1c09484b88f77 0x6442be44b991c2)) (q (w 0x334196806a8f83 0x1b7c26f8b8d0cce 0xffc08b86550c96 0x1b5c1fb8395004a) (w 0x464056826d0112 0x18cc22d80ce80d7 0x239a066cb83066a 0x33447a89950846))) (q (q (w 0x175c215857707fe 0x1ac1d984c50992 0x1f043ea811d117a 0x9ac1378115015a) (w 0x224579890502f2 0x197c377899b0d92 0x221401b86490cf6 0x236c44b882311c2)) (q (w 0x43c421889911ba 0x2742be85ef1196 0xfda035c7bb11e2 0x130c1d984c91356) (w 0x289442140cd898e 0x2af2035c06b0f22 0x15f2067c46b1582 0x1ae03587f70316)))) (q (q (q (w 0x210c0358a250f21 0x10ac01b8ca480d7 0x1e4418f827d082e 0x26ec0c481871196) (w 0x1ac6328264821f 0x43c10d8ba502fe 0x43e478831f00d6 0x293208bc49b1499)) (q (w 0x268c3c844178912 0x3c420b88cb032e 0x11ae30c885c8847 0x43c3fb88f10846) (w 0x43c30b88ac821f 0x45c0ca88ca821f 0x30a413e89bb0f22 0x1b24035889906ae))) (q (q (w 0x23c408787b1006e 0xd40178928821f 0xff467689e0822f 0x134377858d15ee) (w 0x372211c8ed11c2 0x21d447a8577864e 0x17be2ac8c728afb 0x199e6e189711559)) (q (w 0x1f5233dc40b0ca5 0x514370462d8c5a 0x165c0bc41458282 0x19242a0868704d6) (w 0x1ac18f81150fee 0x1b840ef86908b2f 0x5240a8814d04d2 0x1ac10d859702fe))))))) (q (q (q (q (q (q (w 0x5a60b48a208b2f 0x24e2348c4bd1469 0x8c42e946e18a32 0x22643ddcb3d0463) (w 0x13ec0a284c48f83 0x23b42c6804d117a 0x16842d68cc11a5e 0x23b42bd83b300d6)) (q (w 0x26ec3e0858d0b42 0x252418f8c6505fa 0x1d9c3958a0911ea 0x83c02f882a828b) (w 0x10d407581748f83 0x10d6304891c82eb 0x27a2304c61900b5 0x17542ae890b0cf2))) (q (q (w 0xff4341840b11e2 0x10d6362826b086a 0x208e0ed81dd00b5 0x313241cc6e10c05) (w 0x17bc13148438aae 0x225e0ef8a2c8bdf 0x15f4087c10f01b9 0x33dc13583aa8afb)) (q (w 0x15f408780ab1952 0x1ec2087c06b1132 0x1acc0c682df01ce 0xd5c4fe86c90fee) (w 0xc5c13581150526 0x232c44c8cf7174a 0xeae035821b086a 0x2e445ba86f90bdd)))) (q (q (q (w 0x21741d5859716e6 0x237410d86190bda 0xeae08789e900d6 0xd222bec2830bdd) (w 0x1cc42184b30312 0xeac4f4826504c6 0x1ac1a986c90cfa 0xc7c21a88cb021e)) (q (w 0x3640c187f68693 0x72412f82e11a76 0x107c0f9459780d6 0x226446e81890c5a) (w 0x12cc2f7c4351196 0xd242cb826900e6 0x1b24359867d13d2 0x2dd418f885d06a6))) (q (q (w 0x1ac08785ed0afa 0x324c5078bb88693 0x5fc13481df0ab2 0xd2408a87190fee) (w 0x1b2433e89e91132 0xc7c42e806b06a6 0x6242f783468693 0x1ac10984351196)) (q (w 0x1f40ca87908b2f 0x1fdc259811b0faa 0x1b2433e89e90b2e 0xc7c21a88cb06a6) (w 0x43c1a481fd028a 0x51630c83ab10ea 0x174a1a4c2130af9 0x1694124868b00da))))) (q (q (q (q (w 0x1b64a282130506 0x43c46e88390c59 0x14c44124249828a 0x7cc5d083a91732) (w 0x2dd444c88dd0c5a 0x5140368249050e 0x1ac21a88cb021e 0x186403e82d080db)) (q (w 0x1fdc0c989e908de 0x1b40ca87910312 0x1582124c4351196 0x186442e835311fa) (w 0x9ac41c88f5064e 0x6543fb87910492 0x1b40c987b10312 0x43c1d58875028a))) (q (q (w 0x1b621a88cb11ba 0x245406e82ff1029 0x3c44be86c4821f 0x5c44f4885d0966) (w 0x186432486bb0d0e 0x39c0c687b0828b 0x72432486bb05c2 0x1fdc4f484351196)) (q (w 0x2a7c4dd4249828a 0x52c61c8189018e 0x37418f8423117a 0x1cc2e1809303fa) (w 0x9241338263192e 0x1b403584351196 0x319423581450fee 0x123c014406b91ce)))) (q (q (q (w 0x5161958b5880db 0x277a124c5fd1915 0x185c3d642d18906 0xea66328b3c8657) (w 0x313a1d5c4b107ed 0x31443b6442387e2 0x11ae308806a886b 0x12c626584cd0d59)) (q (w 0xa6c2f58b03145d 0x158648e87ea8967 0x15f63d780e710b5 0x33522cbc4c914fd) (w 0xcaa2d2c7a901ce 0xb4024432b81c2 0xb624081130746 0x8c2024c5511ab9))) (q (q (w 0x130a118c3730b56 0x184c020437389e6 0x13cc4c245c380d6 0xcae1958d288bdf) (w 0xcaa308c0930305 0x29e403546138326 0x1e4655486c48c5b 0x1ec63fc89410fc1)) (q (w 0x68c0d281a10d41 0x5d609481748d43 0x22455383b507ed 0x1f561418cd6876b) (w 0x1fde2068a911505 0x175a412c0890fc9 0x210e24d887d1462 0x1aa222c44500d5)))))) (q (q (q (q (q (w 0xaa403546158c2a 0x1816302806a8553 0x18322fcc5f900d5 0x24fc035460d8bb2) (w 0x14fe2ec853e90bb 0x1aa2fbc5f700d5 0x176415945f18be2 0x113e2ec844e8567)) (q (w 0x1aa226c5d90899 0x17d403544498892 0xab6156806a8beb 0x1aa158c5d90561) (w 0x176451442af855e 0x22662ec8a4290eb 0x28aa361c5d90d85 0x17643bb48a78bb2))) (q (q (w 0x22262ec88888eef 0x2cda3fdc5d90ff5 0x176425448ad8bb2 0x22f62ec8bd68953) (w 0x1aa465c5d9183d 0x2eec0354295852a 0x23762ec8c5a91b7 0x2af2473c5d91841)) (q (w 0x176467148ed8bb2 0x23d62ec8c2291e3 0x342a49cc5d916b5 0x17644e5493f8bb2) (w 0x25c62ec8c90928b 0x269a4bec5d919b1 0x17644e849a78bb2 0xf9e2ec83e69357)))) (q (q (q (w 0x23227cc5d909f1 0x194035408d8bb2 0x164e2c9806a80cb 0x2e824ddc5d916a1) (w 0x29dc03549c18bb2 0x88e2ec82229397 0x2e7a22fc5d908bd 0x17645b449d18bb2)) (q (w 0x20de2ec883693c3 0x2f2220fc5d9083d 0x58c03549e98bb2 0xa662ec829882c7) (w 0x2d52278c5d909e1 0x1e40354a098bb2 0x20ae2ec882a80f3 0x1aa4d9c5d91365))) (q (q (w 0x1764184480b9016 0xeee1dd806a8613 0x259a067c5d9019d 0x176445149678bb2) (w 0x1ae283806a9147 0x10da283c5d91991 0x17643e044378bb2 0xf762ec83dc8f83)) (q (w 0x21122d2c5d90b49 0x24d443945d98bb2 0x24d64af8682908b 0x31ea201c3b90805) (w 0x110406e842b0816 0x31941334a2993aa 0x22da516c0971457 0x1cac47087070bc2))))) (q (q (q (q (w 0x118c22745e18ece 0x23ac1188a650902 0x23542af89bf1a36 0x83c12d83110bc2) (w 0x197436280dd03fa 0xdc3648617022a 0xbe416e829313ca 0x2c003818d031e)) (q (w 0xe40e481070c16 0x1a0c4af8a2d03aa 0x310c0a8861b007a 0x19740fe85e08073) (w 0x1b2430b81150016 0x1a0c4af82dd006e 0x28b40e48c4302a2 0x118e4f2861b007a))) (q (q (w 0x1f4426885130269 0x118c46988c71172 0x6401c82dd034a 0x28b40e481150c16) (w 0x238438380370e1a 0x186c01e868312be 0x31ac621815113ca 0x310c0a880050a7a)) (q (w 0x4d60dd87508073 0xc6a0d2cd871199 0x1b72231c8db0c9a 0x5240a6853d8c2e) (w 0xe429e45e18072 0x14f46548bbe8a7b 0x1e6c01488ee8c17 0x35c23a8c48303fe)))) (q (q (q (w 0x1d442408391074a 0x185c1ab855f11d6 0x5401c80370d92 0x40c0c1825d0126) (w 0x182c10d853d0bc2 0x182e65483188abf 0x14f42af8751818e 0x73a2afc9e50bc2)) (q (w 0x1d2c681887d0c02 0x7a40d08235006e 0x6140c68a2891b7 0x1dac49c81fb05f2) (w 0xe441bb83a71286 0x8c46d84830902 0xa4c15382df05ba 0xc6468e81fd04c2))) (q (q (w 0x1b1418f865d04d6 0xb5c1258c3901ba 0x60c4f28039002a 0x1a0c4af80370d92) (w 0x178429e81030c2e 0x14f43a8855f0ade 0x17843a842f98bc2 0xe94168848086ef)) (q (w 0xddc2ae80390c2e 0xe629e810305f2 0xe601c861b0079 0x37544d280950bb5) (w 0x79201cc5e10072 0x7960028095043a 0x205217cc93505c1 0x2eac18c43778536))))))))) (q (q (q (q (q (q (q (q (w 0x32aa1d2c1c1044e 0x71432186410b56 0x14f602688b6874f 0x5ba2afc4891161) (w 0x13443340d581aa 0x178602688588bb7 0x11a46dc6191a11 0x29344344047882a)) (q (w 0x21424a1c87311d7 0x216a4dfc85b149a 0xa6c5824a2986ee 0x120446589e4945b) (w 0x128437688509197 0x2eca250c84b10aa 0x120c250885f141a 0x120c3cd44a18f7a))) (q (q (w 0x1bb4014885e8ddb 0x2222250c4a10906 0x129c5728cb108ba 0x213c26485230942) (w 0x274c42d87bd09a2 0x129e332872f0906 0x22b442d858d0761 0x65c4bc87791382)) (q (w 0x212c42a84a50946 0x129c42880370e6e 0x9f40ff885a894b 0x212c1ab806d04d6) (w 0x12943ce80370d92 0x1de20ffc4a10082 0x129410181ff031e 0x120c47086ff16ba)))) (q (q (q (w 0x129c428884f0082 0x128c3ce41ff8942 0x2154456806d07ce 0x13cc25080411096) (w 0x7fe0ff84a710a2 0x120c0ff879b10bd 0x2c240b2863083ff 0x120c01441658bfa)) (q (w 0x7fc376885f0a0a 0x12864c6868287cf 0x14c5b144a596ba 0x12c4325812d02f2) (w 0x3bc48e85d7072a 0x1c1c32f84a501d6 0x2bd436244a791c2 0x180406e86df0646))) (q (q (w 0x1c3429645238bfe 0x211c2bb885e8ccb 0x28c64f2820293a7 0x2a0c0c986170405) (w 0x215c3ef81950ef2 0x290e0c488e10cbe 0xea2524c4890bad 0xea60e189950b5a)) (q (w 0x263c53bc3fd1585 0x2794020836d08d6 0x132427983a91106 0x17721d4c5ad05ae) (w 0x190c1208a7988d6 0xf321d4c5ad0752 0x32a44764a7f9736 0x23b21d4c3a91523))))) (q (q (q (q (w 0x10cc4034345868a 0xd146328a7891db 0xebe1d78112868b 0x29f2549c0f11229) (w 0xd4a0ddc1bb041e 0x29e2486c623121a 0x1b7253ccb011522 0x2c008801508d6)) (q (w 0x17ec2aa4a7d9522 0x18fc2348a7d0c72 0x29e418f81c30c86 0x31942e94a7d8b5a) (w 0x11a453e850b07c2 0x29e418f86430c7e 0xd162d683a9068a 0xf8616f8d5705b9))) (q (q (w 0x198a234c63b1465 0x7ac11a839b0a46 0xd5c1a989df10fa 0x247454e84cd0d92) (w 0x120c42785d7006e 0x57c42487fd10a6 0x142e1f3885103fe 0x27e44ef839b09d9)) (q (w 0x57c42488530dda 0xf4c341890b03fe 0xf9c42885d7123a 0x7fe28584ab0906) (w 0x27543b1842b0881 0x11062fe88fe87cf 0x39c252879b117d 0x148e3cd87b28a17)))) (q (q (q (w 0x8da31dc14d1179 0x1c9c3c24237812e 0xb7458f8b628cc7 0x203c4af89ad0772) (w 0x2e3c19d8683110a 0x1c2c1b38365038e 0x24ca376c1c90352 0x1c9e0a48bbf04c2)) (q (w 0x1bb631d86ed1952 0x153c0a48b9119d5 0x86c1218ce50352 0x75c0ef85590dda) (w 0x1bb630c803d0c76 0x23fe148892b142d 0x11a6513846919c9 0x11c445d83f90f05))) (q (q (w 0x1cfc16f85e90866 0xd4436486b30dd2 0x1dda1a8c073171e 0xde61e383db06f2) (w 0xdcc3b1847906a9 0xd441d9857f06f2 0x23fc14384690a6a 0x2dcc18f8293018e)) (q (w 0x9ac31d8149177e 0xd4604980730436 0x6b40d786b718d5 0x90c494823706a2) (w 0xf431d89a10436 0xc621a8c6ed0c32 0x319c49c82c702fe 0x1c2a0bfc0dd063e)))))) (q (q (q (q (q (w 0x5244cf8b630772 0x23b440742c7822a 0xe9415384c90e16 0xb1a1bcc33b0632) (w 0x14cc3b142c782fa 0xff426485d3115a 0x1341cf88070b1a 0xe3c0bf43a58866)) (q (w 0xf6e29f8d8302ff 0xe9429f817f1a35 0x98c0fe837907b6 0xb1c049807318ca) (w 0x1864020863b012e 0x30e43a885d882ff 0x18ec04b82c702fe 0xd4451586190082))) (q (q (w 0xf3430c80410dda 0xd46163818282ff 0xe960c6818507cd 0x252c1d289110f5d) (w 0x192441e87430da6 0xe3c2838c390d06 0x25c1638093037a 0x14fc30c8041012a)) (q (w 0x103c1cf43a58526 0x30e466288d9116a 0x141c5918d371a36 0x203c2fe8be4873f) (w 0xf6e16389570bb2 0xf6c15383a5073d 0xf416383190526 0x7f410d86190082)))) (q (q (q (w 0x25c039817f04c6 0x255a1cfc093012a 0x2efc4cf895312ca 0x9ac12e80970636) (w 0xe7e654817f073e 0x31466281371549 0x20a2062c2430156 0x2e446ba8d1b0492)) (q (w 0xc7c06282c7184e 0xc6c63582c6818b 0x15642ab80c518b2 0x75c0498095012e) (w 0x774020825f04c2 0x6a2062c17f073e 0x24a43678727046e 0x1ffa09bc21b0486))) (q (q (w 0x36439381c905f2 0x77c09b804106a2 0xb8c2888850826f 0x1a0c01b895f0e1a) (w 0x6140c6818b0526 0x5345fa831501b2 0x72409b8219134a 0x3146548a2b0082)) (q (w 0xf3430c80c582fe 0x13d419a87cc826f 0x21b20bfc4c916b2 0x2d1c07a873905fe) (w 0x1d0c0bf88b50866 0x23c45ac8683063e 0x7140e181bf1052 0x11ac69c40f58992))))) (q (q (q (q (w 0x7140df81c302ff 0x185c69c40f581ea 0x6fc07a825f914a 0x1f3207ac1c50386) (w 0x4dc3f78b0f0326 0x2b9c5f187ab10da 0x70c0df81c50866 0xb1e16b846f07aa)) (q (w 0x33940fe84b310d9 0xb1c45a88890b0e 0xdf41bd854b0496 0x23c407a88290a9e) (w 0x22144d686830e86 0x11bc0e181bf038a 0x6fc0e2825f02da 0x70c0df817f0386))) (q (q (w 0x186469c416d838a 0x6fc0b6885502ff 0x5fa0b6c1c50386 0x5fe0e181bf038a) (w 0x1fc1c0830b0799 0x161c1fb83f300e6 0x152c3fd88890766 0xff42a7837d06f6)) (q (w 0x2dc46a42f988d6 0xbe445a8cb3058e 0x2574468846b11e2 0x22143b38743135a) (w 0x20a41bd854b0d06 0x3d40e281c3037e 0x10943c483fd198a 0x23642a7854d0b9e)))) (q (q (q (w 0x5fc42a846f02da 0x3d601c83cc816f 0x6fc0e280b704bd 0x2a8c31f40b78386) (w 0x1924369854f0aa2 0x256447b40b7816e 0x3634461416d86a6 0x5fe1fe8d7f016e)) (q (w 0x71430b84270d09 0x2dc46181c3037e 0x70c0e281bf1a72 0x132432340b782fe) (w 0x6fe27a8c7882ff 0x2612023c0470855 0x189a0e1c98109ea 0x1fd20e2c4751322))) (q (q (w 0x256c428425f936a 0xdfa163c5230a16 0x2dc4bc42f9816e 0xc5605b88748617) (w 0x29921a8c0b71329 0x2dc31c437b816e 0xdfe05b84a286fb 0x22009c0b70025)) (q (w 0x2dc2844009816e 0xe9605b876a873f 0x2c421edc0b71789 0x2dc61843e7816e) (w 0x11a605b8c4887f3 0x33a2237c0b7181d 0x2dc6634471816e 0x128e05b8b2288f3))))))) (q (q (q (q (q (q (w 0x2972284c0b70b25 0x2dc27f450b816e 0x3e05b800e89ff 0x107a291c0b71565) (w 0x2dc399441f816e 0x106e05b841a8a97 0x33aa225c0b70895 0x2dc388454d816e)) (q (w 0x154605b884c8a9f 0x168a2abc0b70df1 0x2dc3704587816e 0x167e05b859e8b27) (w 0x5a2179c0b705e5 0x2dc21b4169816e 0x168e05b8832886f 0xb8205bc0b71071))) (q (q (w 0x4d461245cf81ce 0x80c6868c9a826b 0x238437f82d70f2e 0x194c3fc45d98fce) (w 0x21e40788a188c73 0xd7c1b08b948c77 0x7f456782648c8f 0xd6c47084430dde)) (q (w 0x996632836106ba 0x1bbc1fd824f0d89 0xd741ad88e10886 0x93e13283cd06c2) (w 0xd4c135831f016d 0xd84511426586ae 0x2874235886106be 0x1f43a0877d0512)))) (q (q (q (w 0x25fc37886fb00e6 0xd6c30b887901e2 0xd86127888f06be 0xd741ad83f10dad) (w 0x9921b0c361105e 0xd6c23987010da6 0x223c30b887906be 0x634440424f849e)) (q (w 0x123c24487a10ca7 0x1f8c30b8879049e 0x1224329424f86c2 0x1d143d086ff08e6) (w 0x93c44d86470882 0xd7c1ad861710f2 0x222c1b087e308d6 0x13cc2fa84c2849f))) (q (q (w 0x18ec0c787e286bf 0x2204207877d0c2e 0xd741ad88f907e6 0x1bbc445824f1126) (w 0x2212127c8e10dfe 0xc941f2435b97da 0xd861d68dca86bb 0x1a1c1ab804f02f5)) (q (w 0x1864445404f8da6 0x6a2127c24f1092 0x354c1218c9902a6 0x18dc29943ad83b6) (w 0x20c096817887cb 0x11ce483817887e7 0x196a31dc70f062d 0x189e31386250c02))))) (q (q (q (q (w 0x60a323c3ff0a55 0x1a160838653811e 0x19961fb86e90cc9 0x1cc3638bdd0dd5) (w 0x1bae5d582b28dc3 0x2bec51c8b91001d 0x12f432146ed8436 0x1bc635d8d3a897b)) (q (w 0xcdc268824f008d 0x30fa023c27704f6 0x4e40068007030e 0xaec32c41398202) (w 0x205406e873504da 0x1be612786c50dca 0x1bee479845110e5 0x1bc2380c9b511c9))) (q (q (w 0x1d6432486c504a2 0x2fc0f9470f81e2 0x1c460c7877a817f 0x1442393cb430eed) (w 0x10343314733830a 0x12c2331c917140e 0x10143a2c3f30d7e 0x238448e85d70cbe)) (q (w 0xe5c2114751849e 0xe5e12785250962 0x2baa05fc0bf0b0d 0x4543764423849e) (w 0x161e58a871900e6 0x5de16f899302ed 0x1dae004847118d1 0x1df613682bd0cb5)))) (q (q (q (w 0xf3428b8a5104a9 0x1e2642280dc8a2f 0x23da3d0c14102a6 0x301c48a47ab9232) (w 0x5b451f88448f9b 0x23dc38b86d30df6 0x130c2648a4882db 0x232445584490f42)) (q (w 0x1e8426184f313ca 0x15dc47946fb8892 0x1e237dc8730df6 0x54003885d1542) (w 0x1e8422484c70df6 0x1e840068c39001a 0x1c942b146fb8892 0x56c1f7891c8fc7))) (q (q (w 0x211460389ee82b7 0x77461e43ef90e6 0x9a20eec00d11ca 0x7746ba81d30b96) (w 0x28fc4798191148a 0x31c14987a107de 0x1f4a0eec2a510e6 0x25bc59a835d0322)) (q (w 0x7741e688850c92 0x77643982930fea 0x1cc46487630199 0x60c0c6818b019b) (w 0x545ea87a103ba 0x7760638007001a 0x3360c680cd0305 0x130c46484c903dd)))))) (q (q (q (q (q (w 0x1f433388f306e6 0x1f4c06687f5180e 0x24c2066c78f10e6 0x121c3fb827504f2) (w 0x3c403e83270eaa 0x64c3fa88f31192 0x1e3c0668185147e 0x21cc3d088d7103e)) (q (w 0x5b2066c24f10b6 0x65c26188c90992 0x2f5414987a1019a 0x31c003800d002a) (w 0x77437d82b10572 0x140429440cd9156 0x514479416d9192 0x5b427a83730fa6))) (q (q (w 0x1c3443984c30992 0x1bec06387a1006e 0x14a446440cd819a 0x1fd20a2c48306f6) (w 0x1cc3d78a5f01c2 0xe041c883fb0746 0x132416f81450902 0x2a2c26384c30766)) (q (w 0x1e8400a80070c2e 0x1d8c295414590b6 0x1bbc4af814483bb 0xdc47086830e1a) (w 0x33430d82b10582 0x545ea80bb0526 0x1bec0638007001a 0x33619483cc8177)))) (q (q (q (w 0x30e401b87010d92 0x31c3d0800d0c2e 0x3c43ac41458176 0x20da0f7c7f51572) (w 0xaac15386fb1952 0x63c0b642698176 0x1a8c28b81ef0316 0xf3447087670e26)) (q (w 0x132413481fd0436 0x30e4155885b1466 0x2ec3d080c7001a 0xc6405dc1451156) (w 0xd720a2cca90f42 0x1f4c3ed867f12de 0x51443981930fea 0x1e3c03e89bc82db))) (q (q (w 0x1f3442d829b032a 0xa6c078816d0f5e 0x51443983d910b6 0x5b645587f50df6) (w 0x1bec0a2837710e5 0x7be3fa88ab01e2 0x7bc42d8619056d 0x5b6003816d1192)) (q (w 0x38451441ef8c36 0x9a642d87f50f5e 0x9a406480d10f11 0x51443987a103de) (w 0x5b422380bb0df6 0x5140c287888177 0x240409240c98176 0x61c0c4878f1192))))) (q (q (q (q (w 0x5b652a86c481a3 0x3243dc80d10fa5 0x51443980370d92 0x24b40ee40c98176) (w 0x6340c581851192 0x374a068c72f0192 0x1b920a2c0370d92 0x1b141508b8b17d6)) (q (w 0x61c0c4878f1192 0x235c40f80370d92 0x32445d80d10f5e 0x25da0a2c145049e) (w 0x12641ff832d0662 0x10ac39a80dd0926 0x61c3e9892d0bae 0x1ebc00680070136))) (q (q (w 0x5240c180c901a2 0x21cc01c83cd0206 0x24b204dc8c9028a 0x2a742eb88f30d26) (w 0x32445d82ab03bb 0x1404464814510e6 0x7720f7c0d10136 0x7bc2be84a510ba)) (q (w 0x232404d88ab0a02 0x22ec0068015000e 0x51443980d10192 0x21cc0a4860a8137) (w 0xe445541dd828a 0x5b440a83cd0afa 0xa4c6dc885b031e 0x3400a800703ba)))) (q (q (q (w 0x26c0a2887301a2 0xd4c47e8b148137 0x51633e8a8281a3 0xf6442d832b1345) (w 0x26c3fa81930f1e 0xa6c0bb41dd832a 0x24520f7c87309ae 0x26c3fa81dd18fe)) (q (w 0x65c19542698192 0x26c3fa8269054b 0x1e3c03e846684d3 0x7743e988bb04d2) (w 0x26e04d87f50192 0x26e04d83d910b5 0x7761dc8b331769 0x9a6289824f0e89))) (q (q (w 0x1952158c24f13e9 0x93c32b42c1849e 0xd7612784ec8663 0x1b6a1b5c24f06d5) (w 0x93c3564381849e 0xe8e12786de8723 0x193a1f7c24f0c95 0x93c5c34493849e)) (q (w 0x12961278b808933 0x1cc2104c24f0411 0x93c6a644d7849e 0x14061278d5089db) (w 0x1afa042c24f0109 0x93c34d4517849e 0x1676127859c8b97 0x8e226fc24f09bd)))))))) (q (q (q (q (q (q (q (w 0x93c3464239849e 0x4c612781308c17 0xfa001c24f0005 0x93c1cc403f849e) (w 0x135612784d48733 0x1b9200fc24f003d 0x93c2dc464b849e 0x1de12780768b73)) (q (w 0x12c2327c24f1ab1 0x93c0b244b1849e 0x93e12784a682cb 0x1542253c1711631) (w 0x23403245518bde 0x236697841c80cb 0x228232acc41135d 0xe406245a58b4a))) (q (q (w 0xd5418082548073 0x1b4c3538179018b 0x95647086490cbe 0x23ea180c11b1291) (w 0x18e43da465789ca 0xa7417146398fd6 0xaf411a865a8d1b 0x277c28a86c5080a)) (q (w 0x23ca349c42710fa 0x1114261469b949a 0x1ab61f78390888b 0x249a35fc07f0cc9) (w 0x45453846db84e2 0x103421388ae8dbf 0x23842ef898a8dcb 0x177e073887d102a)))) (q (q (q (w 0x1d6237dcb0d0c49 0x128423a415b82b6 0x1cc655487b08e5f 0x31aa39ac091175d) (w 0x1fa23a2c0050e2a 0x14144bd87e10a42 0x198434382931062 0x25ec3c845218c92)) (q (w 0xb2416686410a0a 0x1924343852105e2 0x25ec281816e859b 0xb2616482cb0e62) (w 0x1a1c623894d10dd 0xb2417882930c92 0x2416685b500ba 0x25c0ae809100e6))) (q (q (w 0xfe410981fd0d86 0x1a1c01b86c9000a 0xbc0ed86190c92 0x38c3b6405d8e8a) (w 0x1b143c8827d0eb2 0x6f415a82f5048e 0x1cc324868700ba 0x186c2b980970122)) (q (w 0x1d14003802f03b6 0x28dc228886e80bb 0xdc32486c90d0e 0xad417a815d8ae6) (w 0x18c2109c61b037a 0x64c07c897b19e6 0x1d5c30d8c4702ba 0x16343248687006e))))) (q (q (q (q (w 0x17405f8213138e 0x1436183f904ba 0x25c03981db000e 0x185401787450c32) (w 0x576568844c80bb 0x38e3ac80e30f59 0x1e5c0368b4111d1 0x1d2c27a819301c6)) (q (w 0x27240bc40e3806e 0x1a1c07182138fe2 0x186c02e85730c92 0x1cc04b86150c32) (w 0x153c31d800881c7 0x91e0ed8a99157e 0x2402f8ac50155 0x91c5308615186a))) (q (q (w 0x86c1318091005e 0x25c215ac1db01c6 0x2ac0ae84f3162e 0x186417886c30c36) (w 0x98c1238a61056a 0x174071821b0c2a 0x76c003802f0122 0xc1a017c1db1456)) (q (w 0xd5202ec30500aa 0x16fc2ad405980b2 0x3c40c187e481c7 0x4542f5424781b2) (w 0x72449a82e3048e 0x91e0d5829b03fa 0x281413385c90b09 0xd8c1b680e30ab6)))) (q (q (q (w 0x6ac0d7824706ca 0x38e40187ff08d6 0x25d42fe83270e99 0x16142c6855d12a2) (w 0x2bfa123c1af06ca 0x1f94629840f04fa 0x200c373837701e2 0x17f43b442678aba)) (q (w 0x91c113834512ea 0x9842ad855d04ce 0x200c1b181af01c6 0x8a2071c2d70356) (w 0x185c2b9422995aa 0x6bc11480e3048f 0x212a071c1ab06ca 0x6ac07182298c32))) (q (q (w 0x15b42ad40e388d6 0x78610d895103c2 0x165c5ce858d0099 0x185c4aa843301e2) (w 0x7f43ff86c70e16 0xd9430c81bd03c2 0x6bc0d5836d06c6 0x45417e896901c6)) (q (w 0x11ac12580391a26 0x18640de81e1044a 0xdb41b1836501c6 0x9860e081af0356) (w 0x99e26487ab0e31 0x204c30b87fb12aa 0x1b1c13081590bde 0x344c08a846b0072)))))) (q (q (q (q (q (w 0x89412587ff06e2 0x18640de81e10382 0x6ac1b6836306ca 0x25520acc0e3035e) (w 0xc4c525861706f2 0x6f40f081590552 0xd941b1836d035e 0x56607186190356)) (q (w 0x287c24180d71909 0x7e407881c51272 0x4342ae856703ee 0x75c01c855b0d8e) (w 0xd8c0d7824b0486 0x18344aa87ff06de 0x170201cc1c706e2 0x1c1439b81c9149e))) (q (q (w 0x16343738273006e 0xf3418a858512a2 0x183421989470072 0x7f430b846b12aa) (w 0xd941b88363035e 0x18640d5880f01c6 0x454133403982b2 0x185c525898512aa)) (q (w 0x2e3c2f786c71026 0x6ac1b283670072 0xe630c87ff01c6 0x45430b8a9312a9) (w 0x1b1c30c87ff1496 0xd941b380e3171e 0x122428740d78356 0x185c235895501e2)))) (q (q (q (w 0x18643ff8813099e 0xe44ba80d7101e 0x25cc0c986f681c7 0x10cc2fe84410f46) (w 0x25d40d5861712aa 0x38c06b880f0072 0x38e23586190ffe 0x15c43178b1b1121)) (q (w 0x1e8a086c3651336 0x203c2198441031a 0x1ffc4ba861712aa 0x133c086888482b3) (w 0x10cc2fe81591026 0x203c0d7861712aa 0x11ac07187e512ea 0xe430c81ab01ae))) (q (q (w 0x35e02d88128073 0x1b72071c18f0959 0x70c52540398072 0x261427d8db2821b) (w 0x70e08a817882b3 0x216a0e2c21d17d1 0x1c4c13441c796d6 0x133c41388df0cbe)) (q (w 0x10c424b86ac83af 0x14a429583cf00a6 0x1c4c0bc85b31902 0x786268865f0e0e) (w 0xe9a0fbc65b0c45 0xa20fcc343073e 0xf44215421d8992 0x238437783ff07ee))))) (q (q (q (q (w 0x99e1468c5c84c3 0x12c2134c3ab0855 0x124c33942b587de 0x1d4424883908593) (w 0x238432f83f30a2e 0xc8c0f4827e8597 0xd4c36282dd0642 0xb8e49a8be6859b)) (q (w 0xbd65ac84db0041 0x863eb80210fa5 0xc1e13585d314a9 0x2c1a18acd470799) (w 0xf321a1c103087e 0x122445443638512 0x2aac165436f8c2e 0xdc3868a5306f3))) (q (q (w 0xdbe1b788e2873f 0x277a1d5c1150e91 0x13a21e7c91d151e 0x1b641c0871d099a) (w 0x22c221fc1b30cb2 0x11363e388bf123e 0xf32107c20f0799 0x28e41e644939532)) (q (w 0x140e57d83cc899b 0x175a287c55d0b89 0xff457c421d843a 0x159e1938b648a43) (w 0xf322b6c65d0799 0x298c48a45718dda 0x1fa22cbca43109e 0x1bec23a45b38bb2)))) (q (q (q (w 0x11d6485895f131a 0x20fa2dac9db0c41 0x2312127cc03049e 0x1bcc1c8415b82b6) (w 0x246c26e84050876 0x175c48e898d12ba 0x1fc221dc6830ece 0x2e9c1e6415b82b6)) (q (w 0x170648988b08b7f 0xca62c388fd0651 0x23922c3c1f30fdd 0xe42c545c5882e) (w 0x6ea2e4c01506ca 0x293447241bb8506 0x183624485728bb3 0x213a20ac4151239))) (q (q (w 0x962310c859077e 0x1ef2317c1a30342 0x265c4df463b9486 0x197638c833c8cb7) (w 0x214442383990f79 0x3c468488530ffa 0x19862538573122a 0xf8231ccd990c71)) (q (w 0x15dc3fc46739946 0x1bde096842e8ddb 0x211c3de8399109d 0x12da1ccc8530ffa) (w 0xb321f6c42b07da 0x134414d87b70f96 0x1aec36983ed1896 0x286c3e346fb8c92))))))) (q (q (q (q (w 0x2ffc1cc86fb10ce 0x1b4c0bc87610c32 0x238432489ad0cbe 0x129c2db8a71110a) (w 0xe661cc88508df7 0x1982382c0f901b9 0x198630c86fb13ca 0x1d6424880870d59)) (q (w 0x144c13582cb079e 0x2aac43588010d8a 0x1704097812915c6 0x238432f83f30e26) (w 0x336c51a8ce68df7 0x13245a382468e63 0x168405f8b2f0e62 0x211c28982ca8e63))) (q (q (w 0x23843898aab10d6 0x150c0ee88d28597 0xa6c16641dd8e5a 0x1d1632e82468e5b) (w 0x22144d686fb0e62 0x198430c88e10cbe 0x7de19981f68cc3 0x17f45c186c50a26)) (q (w 0x4bc62b880106a6 0x1b4c47087130b82 0xcce01b874b0c92 0xfb426781d710bd) (w 0x238432f8179122a 0x1bee22888cc83af 0xccc0eb873190d2 0x22144d685b70cc2)))) (q (q (q (w 0x75e30c86490da6 0x213c1bb86171a11 0x75e30c81d710ce 0xae415880250df9) (w 0x21c460885db0772 0x180c62e858d0b5a 0xe8a199c86b0ba6 0x2a7406e8ae90922)) (q (w 0x9bc1fe8333188e 0x144c482826904d6 0x1704094886b1556 0x5c45388a571276) (w 0x238438986ef0cbe 0x75c1e680890c5e 0x2432134c6490d4e 0x2e142b185ff0642))) (q (q (w 0xcc41f787250746 0x1b5a199c26f0046 0x1b5416083c1004a 0xc0e12c8303069e) (w 0x9bc136833313fe 0x295c062812b024e 0x219c289826114e2 0x18bc13488b31162)) (w 0x1a9c0eb83cd0112 0x197c37787130da6 0x221447086490e82 0xebc46b0b6e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,264948488252807802602666557457),(4,98967590600839),(7,810744151738220686),(9,98967590600851),(11,657604719695413264),(13,3033037474736217297269997036726999103628779534),(15,130870426222777471049392157),(16,1135039057962623004),(20,16980344920),(22,4381532852081048213366829793575056),(23,1058469619772547207),(27,413),(28,94018043199622),(30,100067303481398),(31,16616546745664767841152857628687286278),(32,14362787926),(34,65289410679054060817121415),(35,168798831366707088053488701717602577555490),(36,134702188298408),(38,59380809293866),(39,1950154857059180566),(44,4243021385370123501594),(45,126456119214177),(46,1414163272303001611),(47,1139534413333717165),(50,66195625441946408410243206),(51,66499000698567076326113426),(53,581890458266250536891381235826),(54,139102985576473),(59,117578587760863920896786449),(60,68312389427989571186147442),(61,8633923006042299809964),(66,14942074387581001416719),(70,8633913992795529773191),(77,131956496031856),(79,12214747190),(80,1024029),(81,1139531114798727325),(85,9298240006267967332527),(87,68725987041360),(89,63778184691729),(90,2028471242300489109506482273075206),(91,1139543212648005808),(93,1080984317696565360),(95,1139543212648317146),(97,65893393987035604224016527),(98,96725207668329623993933838),(100,131956093378672),(101,104581381609640741120475162),(102,175937632559150),(103,76473450479729096623521907),(104,391846156621307918),(105,65289853400927223210492040),(106,66498779238556251163148428),(107,8486511180838037700742),(110,60),(113,68007944075539751606018063),(122,118210050646062),(123,842260551761551502),(124,138550948626493),(132,8389091376),(134,1013430325769355422),(135,32439284260886),(136,100066027593782),(139,1058448728514551943),(146,6510280721),(152,14942272559708702466054),(153,856725236208822016331158601759),(154,76171219020333935068840108),(155,69823362131476081516896302),(156,824254399992012947),(162,227051231690769),(171,837756402579759239),(172,1139531115335729310),(173,8486511167090249621526),(174,72543851175597248313688179),(176,7583793169),(177,1053962719663906930),(178,63140865385740396145041890028911296540),(180,626471413245788021328593789104),(182,16107307055),(186,104584702257691367991140371),(187,247725469376659478),(188,157232243359758),(189,157232243326990),(190,347),(191,1139544861982556253),(192,100954603745421208274419759),(210,1135030261601239129),(211,199018853261347),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(221,8892366574258851537069),(223,1013430326775996573),(225,157240564899854),(226,1062978719373975691),(227,8855274924974552252467),(231,247603725590029680316829155334),(232,1324087979945549830),(235,8892371098201860030495),(238,960750886905764951691325300812),(240,4783666391590919861918527405427953650618220550),(241,467997858884264306003884032134),(242,8671005642625087955083),(247,594277112176858300195044319254),(249,1139543212648267957),(251,7626495531045830588262360036024354),(252,9335137978771412787357),(255,119309226369078),(257,963870386419859479),(260,17531121683048928624328710),(261,10994736874783114616842),(262,10994736881380184383498),(263,102815948431406),(264,1085463729074856075),(265,10552573540341344600078),(266,711652309981650974),(270,16979337304),(272,76473450479738993033724076),(273,70730241085226080816947315),(274,1053937981860438154),(275,1053944578930204810),(276,15503745078),(277,139102986379445),(280,9335137981520191914160),(283,1040427732599824519),(284,63140865388219903370051416335550390344),(287,981870490338205784),(289,129205704024239),(291,15503671382),(292,563013182924087356),(295,284756435760206055206260326431),(297,1360149213027319846),(298,265738769448296462),(303,131951998918686),(304,6510190606),(306,175938840961259),(307,1085494517749325969),(319,2271877479334687806636249575604240),(325,8892168412026620747834),(330,9003029042994028437618),(332,856725237389422654143160631322),(335,11289668611578937106450),(336,21475172369),(338,1013389634442616855),(340,102816485367922),(342,102816619585650),(343,102816350888050),(344,264949393471234821048244518918),(345,819754100241612915),(346,2028481148843671343907465085403142),(347,1080990366688133217),(351,86446461225662594498912303),(352,1823976541990764550),(353,14353071138905942212680),(355,623989487689330232623090040919),(356,212942008510136900825406062598),(357,460568704318032137643786231831),(358,53175407655702561056362779533994377232),(359,8634085085595334041626),(360,1777768),(365,1585335795895246939),(369,63225878470694),(374,842273747041992855),(375,824250551701291150),(377,3793263735438554786575352534868118),(378,5755947164180304060476),(379,12416630957),(380,116561924391106),(381,21475221521),(384,270248416054075421),(385,83687098738808894306839956568598280111968476372548829488259578639630280540170),(387,1062963870932803631),(388,94909974516707936260407322),(389,1139534415615557826),(394,1085460979356147758),(404,8670811983986913894431),(405,83566574952471),(408,1841990940500246534),(409,10505791996172558334299836020145386929656283938826),(411,2515266397298923014271456770277404),(414,856725237389530740534217719834),(415,67706708798869163211096078),(417,65289927318518353005535366),(418,139104395567159),(420,1085496718316134573),(421,837753099548024890),(423,8195009590264874506729783550083106),(424,1139532216458084546),(428,175930249445405),(429,63228495937586),(430,307039356319764441765379637276),(431,9335065931621728469106),(432,581890458303198084178522620038),(433,132503030603822),(437,1805998431794724936),(439,128649974784089),(441,1139534415481421978),(443,63225878470678),(444,7139655797813053822649996924936215),(445,1013429227600052418),(446,1085491219483205826),(447,1013429226861772953),(448,1824012830304206920),(452,1468220762355195910),(454,8560329705973458714759),(455,8892371099301103132841),(456,1747451636638908488),(459,117269752556264099083411545),(460,67707889516604967866515487),(463,247617327665833422764904824863),(464,842273747042099354),(465,1837523629186318408),(466,98968060395688),(467,76473450412170705508991157),(468,1139543211574140983),(469,8080110801832988860438),(470,71032730817071915745009831),(471,576945347090337350419834077318),(472,202317723697169),(474,55497297290311987246705485902222974994),(477,1139527816330846322),(479,4612203991214515216415),(483,119860459298954),(484,128656552321162),(485,128657491845258),(486,1425454),(487,132502963101784),(490,126458199982195),(492,16107626608),(493,9335038905077571535002),(494,76473413581726355199197299),(495,1139540460647653546),(496,11438305414230294511656),(497,8855491084563197567006),(498,9335156013512968044752),(499,8892344074404938547394),(502,12765583798754506653711),(503,1751918947952836614),(504,335),(505,157236269932555),(506,1504246260973486094),(507,183623811153934),(508,1058465771481809034),(509,183623408467982),(513,9298212941230567546955),(520,9335137998015013806255),(522,62128917250121),(523,7584096343),(525,4746640986771170021425083340832913),(526,8633913992795529773222),(527,76473450479738445626884211),(528,96768768532615),(529,247614305093047990154204168202),(531,6510272592),(533,6510313552),(535,2028466291749516060052333485178886),(538,83572548313112),(539,76473450479735146823565427),(540,12470404365078758055954),(541,309519467896989799045954986054),(543,276877467345274043127065911297467054714793164770967586),(544,4612203980218794696729),(545,58830449360938),(546,990912328974418034),(548,120410684416114),(549,70729023460508926341406892),(550,76170591758937146599866416),(551,981901281160478835),(552,21475860539),(559,70730241085215083955568755),(561,58639839069350577686233202),(563,50029859676174),(564,8892375602350840627376),(565,1892466),(567,810744701695393960),(568,842273747646120104),(569,26390359654414),(570,15532676472404940611606),(571,483357),(572,8892393593657189851303),(575,1049465169229701254),(579,53332153016342),(582,262473513392659557448776220682),(585,8892172917275247042606),(586,12322934006825852723217),(588,14942272545964605792262),(591,76171182131329593450250374),(592,343),(593,98967590625448),(594,15089702383366206349318),(595,981886983817388059),(596,1139543211641512051),(598,5387097863744825712655),(599,1441271740009513050),(600,14315123814493904920648),(601,66499000275189672045895722),(602,12765664863547799822362),(603,1558296054712582170),(604,50032745373715),(605,792729753027223687),(606,9335115471219240435867),(614,842268248410013742),(617,1441281086395473966),(618,14942313110800872046621),(619,33853944816845430664527916),(620,100953940049995807582715918),(623,15052993577442286829597),(625,277331515939638287204440408098),(627,1080983763846643793),(628,7505368117057444026128614738804820),(629,10133889074),(630,14942425704640249831496),(632,71031291804385585078034547),(635,1139531116543705242),(636,1139543211574403187),(639,1013431425616593053),(640,15053106169082507141192),(641,1058448728111824942),(643,950359589014364275),(644,6936818041063652671602),(645,1013431426891710658),(647,111230030891126848917733406),(648,12987642820769193140311),(649,23623114825),(650,6510051359),(651,14351814606019314769930),(652,1139543212648112304),(653,9335137998014946844841),(654,13356005721448724906026),(655,391843407506694158),(656,132506989559889),(657,8080516178031825715357),(659,206716575572056),(660,193520556802136),(661,193520556802128),(662,193520556769360),(663,86446460955412531392208922),(667,23757406307),(668,23757471843),(669,15705358563),(670,1035947768311275562),(671,15705333875),(672,491568),(677,72846082621489861283414185),(678,98967590600871),(679,72844680538322124993282214),(680,76473450434699150415782092),(682,132506990542964),(683,1085466478256726191),(687,1008926169338945623),(688,1008893183855820830),(689,1621357445551554600),(691,68727194976315),(693,128108541313192),(694,1441258545937203246),(696,1058448727105191982),(697,14362820694),(699,1024059),(702,8855256894083166822423),(707,626470506329994801637519245342),(711,1135033557518753899),(712,132503030833198),(713,9335137998013872963760),(714,1040428282691068039),(715,8302016717947247255574),(716,199027308847139),(717,277331515939561726010775109666),(718,37480722275694266527842348),(719,8892393593657189851278),(721,72846082657523057020125360),(722,6937138747480824195424324179132471),(723,9335110967619747274927),(724,9298244509318174343337),(727,1085463728806281351),(728,8855504637149830373548),(729,8043744273329241382942),(730,7626473246915312188082296614936610),(732,6490618679009670944675045876916230),(735,1085462629361762350),(736,8265123232001669980187),(737,12214747222),(738,131956831166551),(740,1058470170333364358),(741,14351832620417824284678),(743,1396163716931960857),(747,6510313560),(748,131956831166552),(750,1139543212312363181),(751,517962341498150937),(752,8633895941007986835498),(753,1053969871657287846),(757,517946396431958042),(758,1085494515534741673),(759,139103322202307),(760,15235440754),(761,15235178663),(762,14161436786),(763,124808731189362),(764,1099002567986659442),(769,1139543212648169648),(770,139104664068210),(772,12282019937),(773,222846737750271085600548470799),(774,117660227215449),(775,563013179299782678),(776,788217356300238993),(777,1013396231512383511),(778,1499250),(782,122105197404644304371384354),(784,579421831557904821954267234335),(787,930965670292386916176769679394),(790,842266599142613106),(791,166029410197518),(796,76171182081770207010627614),(797,123707272380444),(802,9335115471769533120691),(803,193520556802125),(804,432),(805,1837523630058856473),(806,7158178969948368552070),(807,309515236545922659105659748386),(808,14315123789751604543522),(809,716157013214765191),(810,8670987630975357657242),(811,563013731605774365),(812,15089887040847405711394),(813,1080987070234017846),(814,7018421895296153251793295267586074),(815,3514655),(817,623989487541639186445048225879),(818,436897547735875598),(819,4611951758295274070030),(821,1053962721878720659),(822,1139543212648169641),(823,15503638614),(824,3186967),(825,6287794581764523613768717758169122),(826,1085497268072161425),(827,1139513521471742109),(828,206715166138455),(829,68727060832285),(830,3383583),(833,420),(834,968361341395017863),(835,3547423),(836,14499591230488700059682),(837,1085497267669303441),(838,11437499269896189689875),(839,3187043),(840,9335115471219240378523),(841,4132507570059144871967),(842,3186983),(844,3186987),(845,1135039055814991960),(847,1139531115805499549),(848,247723820377620494),(849,3481903),(850,2951812344557387202574),(851,3547439),(852,62124487524369),(853,3186995),(854,247613398103517339262421909510),(855,138553901416509),(856,1085496717980950733),(857,3383607),(859,986391134678106271),(861,3547447),(862,3383611),(863,3579064711052293169169),(864,14942268070955837972498),(865,15436898419),(866,48),(867,711649014735487006),(871,1058449279075737739),(873,3547457),(875,1504242962169978911),(876,3318099),(877,166029410254865),(878,126453636219014),(879,10402258975),(880,7158048349614041513999),(882,1135024762163830801),(883,1080944184179867760),(884,3383631),(885,9335043393282626437235),(886,138549068783646),(887,3514703),(888,1950106471098531871),(889,3187027),(891,16617195862012035563948715911994892294),(892,247617327665756854972760399894),(893,1441290434256830523),(895,3514711),(896,16108011567),(897,1058442681200550027),(898,16912957596),(899,3514715),(900,86446313656174570914635807),(901,1053922586415644778),(903,47832447180831),(904,1013412181410529296),(905,3514721),(906,1859767),(908,1288077325875011610),(912,26391433527310),(915,9335043409776911671411),(916,3416427),(917,3481963),(918,53175407663133829582184936262385025040),(919,48384350765078),(920,1441290434257567840),(921,106394770001256980044062807),(922,1085463728604979335),(924,1666400589322010674),(925,50583642456090),(926,396364600662482975),(927,3383667),(928,3416435),(929,3449203),(930,57494912166270017776089803489953439770),(932,8080367511959618904086),(935,8264852977540852801566),(936,247617327665905478158510186519),(937,9298167939323516395550),(940,2080555022),(941,76171219020333936612573384),(942,26390359621646),(943,62128917282904),(944,157232243359761),(945,131956428898385),(946,8389001245),(947,424),(949,76471457997162163891142791),(954,436899747295887408),(955,1139540462862499955),(958,289711822989868742133856722978),(959,702640715096104976),(964,131953878859888),(968,131951999713310),(970,436893147474370577),(972,684627416971264024),(973,8389550168),(978,50031738740750),(988,21475319837),(989,9335137998562622144688),(992,9335065914029274144883),(1002,1085496714558021798),(1006,103366643605651),(1009,1837530227665338408),(1023,819735405792378934),(1027,58830046847058),(1029,626470506330017337229587062898),(1031,981864992377716826),(1033,1008886590141939808),(1034,3691397142),(1036,819734300642762767),(1038,8633918497494601515146),(1040,66195846811884692344004763),(1041,100617059360865),(1042,107212987293711),(1045,9334894774494520754291),(1046,1139539913509396685),(1048,1139531664017686696),(1050,203417369329699),(1051,6936818044912748806259),(1053,797232803033186448),(1056,284756435538809090376894529542),(1057,139100838174745),(1058,1080966175620202557),(1070,7158178972145177116786),(1074,1008923976758140986),(1086,950360),(1090,416),(1092,70730278001254219290083443),(1098,29058629680),(1099,8671010148973494280327),(1100,1103499570611110003),(1105,1666451723256750181),(1107,134704738500723),(1118,6899902034917157068915),(1125,8154433776309922652310),(1133,8523377664426363838487),(1134,56826413437437135541125235),(1136,428),(1139,1139539910891774067),(1141,1008908578696396858),(1146,1139540460714754163),(1147,193520556802135),(1149,68727262117948),(1152,1080987066072694873),(1153,1288079525166702614),(1154,3547184),(1156,193520556761168),(1157,3449209),(1158,7785480252),(1159,9335038907827223019674),(1162,2080587798),(1165,183624683593798),(1166,6510280784),(1168,8080516178032161185927),(1169,111834936455214295537082418),(1170,68010194884602205730046111),(1173,1139535512979595432),(1175,32438747373585),(1177,6936818032266620067982),(1179,1139531114798792861),(1180,76473413581726354863652979),(1182,3375152),(1183,9335002864184515059827),(1184,175930249535536),(1185,1080987068354199610),(1186,76170591758937148277653564),(1188,32989308600346),(1189,916151799441246122774821748752),(1190,68723436568618),(1191,1139543212648366288),(1192,1139543212648317130),(1193,842260551895662620),(1194,963850593868234838),(1196,2892097),(1198,3481935),(1199,3449143),(1200,1085496717980688557),(1201,563009333223710768),(1203,8486484122404553154610),(1205,96768768565387),(1206,9298001285247925452954),(1207,3416379),(1210,1134987379708313724),(1213,10552519497145680912398),(1214,626470505739608931382236455027),(1217,1053962721878532243),(1219,7785349180),(1220,76473192009125538680750227),(1223,1085497268005109960),(1227,1008923976489705526),(1228,1558304301117038618),(1229,3416445),(1230,986391133402873998),(1231,842260551895662682),(1233,2080555025),(1234,842269348257251467),(1235,8080637777418975797363),(1236,1585350641382596700),(1237,76473450479738993033724019),(1238,3416411),(1240,594281947732747471301391073311),(1241,8080637785666051260531),(1242,925743),(1243,126454306676795),(1244,126456320720957),(1245,851280397144834163),(1247,1080987068085764150),(1248,1139543211977056371),(1249,8265123215508995563547),(1250,842269899086766219),(1251,1085497268004847784),(1252,1035930179481075739),(1253,842273747041992818),(1254,132505715417264),(1255,3481969),(1256,626468390340871114055342456947),(1257,138550948839478),(1258,1135030266030686301),(1259,64684246680382504472526987),(1260,68727262249020),(1262,3039543),(1263,852056),(1264,6936818046562150465651),(1265,1135037413930401964),(1266,1761394),(1267,14362230870),(1268,1103481976277581939),(1269,102816753819802),(1270,1504255606821888014),(1272,10552519497145680912406),(1273,29922832695026112912244742),(1275,12987642854854590857313),(1277,8634112174271494750222),(1278,391843407506694170),(1280,1134993975368638494),(1281,270242369075757070),(1283,1134992877668802648),(1284,6899902032168378056819),(1285,990912328639144095),(1286,68725987016733),(1287,129207784136843),(1288,2621617),(1289,8892393616199057277072),(1290,129207784038539),(1291,1139543212648317098),(1296,1139544862318485724),(1298,385041),(1302,4243233054552609906714),(1303,63779392602162),(1304,819742003801505815),(1305,990912328639144083),(1306,139104060407989),(1309,96218677321870),(1310,8043600154838469697559),(1311,1139531116342124698),(1312,8080642289266014240910),(1313,123707273224246),(1314,86871284777103),(1315,1085497268072218825),(1316,6510313559),(1318,7584096344),(1321,50031738740758),(1322,131951059410991),(1323,157233317142550),(1324,563008783400558621),(1325,13577366650333239574576),(1328,131953543487632),(1331,851282596235452572),(1332,123154966773807),(1333,1585335794821455960),(1334,96768432914478),(1335,96768431890447),(1336,3154370586),(1337,96768164479022),(1338,96766553079847),(1339,114905475416151),(1341,8486466144292812767246),(1343,1049465718582886446),(1344,10552375365460568563734),(1346,131951059804241),(1347,1139544861244612796),(1348,126453501665361),(1350,1008923974476660796),(1353,47832447049754),(1355,265738768374538254),(1357,21475860509),(1358,68725987041368),(1359,986391685037965471),(1361,2621629),(1362,76170997447705630625464474),(1365,193520556793933),(1366,1288061931101593614),(1367,193521630584924),(1368,2080587793),(1370,842269349196734606),(1371,819741997224288271),(1373,1657386792527921249),(1375,1085468127255675049),(1379,103371643899066700337438802),(1380,1288055334031802390),(1381,1035911483017846807),(1382,17044175241230),(1385,130307229155533),(1387,1058448728715944075),(1388,12617969311018801094687),(1389,321),(1390,986403780672577675),(1391,1396163716932059167),(1392,711652309847171095),(1393,8043618185727237677083),(1396,15089999657227509891106),(1398,12765709907790410276893),(1399,5756032702882785779727),(1401,3154370582),(1403,1504261105521393678),(1406,981886983818403975),(1408,1450044),(1412,1711436585595797564),(1413,15089945614031377539106),(1417,824254950418817166),(1418,1288077325875011598),(1424,175938840789109),(1426,7158129430352400441490),(1427,5132029044302060292531397067882630),(1428,819734302857355290),(1429,21476384816),(1430,481918149437284378),(1431,9335137998015349252265),(1436,14020088509202183315548),(1437,50030933434397),(1441,15906463915),(1443,517964540790104090),(1444,76473450479738993235148974),(1445,76473192009122789901680778),(1447,132506990739537),(1452,68727195009084),(1455,12618090910408166268998),(1457,12765664862997775466522),(1458,68727194976316),(1462,58639839069354977142194310),(1463,93469629595694),(1464,648596970684858415),(1465,1058448728716075162),(1467,7158160953350030549130),(1469,12323438472114914017294),(1471,1008908581313675322),(1473,21475860533),(1474,14315123789751940145186),(1476,68727195009053),(1478,14905419600110645796898),(1479,986403780672577695),(1480,102816485294234),(1481,819754099772031030),(1489,1085463728873414798),(1490,1058449279075868826),(1493,139102986346675),(1502,1040428282691272873),(1503,103366643761299),(1504,1058448727910498350),(1505,1288079523287638030),(1507,1139543211641364653),(1509,1139543212312354989),(1511,1135011021960085660),(1513,517946396431851542),(1514,873796744135131270),(1516,9335137999114123043026),(1517,70729023460506175280332935),(1518,7158124910807975280774),(1520,1135039063399309484),(1522,522480784801194034),(1523,1396179110363324454),(1527,986404327542382734),(1528,1139531115805270173),(1529,107212048482320),(1532,176478126571600),(1533,129207784546474),(1534,86871082655759),(1535,1441275038544396384),(1538,1008892086827352125),(1539,8855274911783164182555),(1541,1504264404458881038),(1544,837768498281513018),(1547,711653962940539014),(1550,7158183480145401471146),(1554,76171219020333934464827560),(1555,9298244509318241452204),(1557,846779546565034131),(1558,1548336),(1559,986399381686542483),(1561,102816753819818),(1562,101716571013289),(1564,1053962723422060682),(1565,8634062613231090950282),(1568,1139539913509036205),(1570,1008892088639234076),(1574,1139543212648366256),(1576,925713),(1578,8634062633022300250250),(1582,1085494517749383337),(1583,1135026963334570077),(1584,138553901097075),(1585,1396179110094872614),(1586,177),(1587,9335151511563211866284),(1589,8670987648018593210506),(1593,1085496717980590253),(1594,1058466873409249419),(1595,9298140884736309698590),(1603,76171219020333935337275560),(1604,123159664853081),(1606,711652310518538270),(1609,8080547694432385982598),(1610,126458133012614),(1614,128104850071694),(1615,968361341395034254),(1616,76473450416684750496833712),(1619,1080963972637270070),(1620,189),(1624,1053963273782313164),(1626,117657408553007),(1630,1134986279256858705),(1631,702640713217220636),(1633,66195846802871445708161179),(1638,7158160955549053804682),(1639,100615917846558),(1645,1139543211641249949),(1647,1139540463198101692),(1650,1062978719843836079),(1651,124806650757288),(1658,500184299868763656465291255862),(1662,1058466323049701515),(1668,8043744286519219970071),(1672,1396179110363324438),(1673,1139513522210095258),(1676,810742502202212376),(1682,1008926170479853643),(1684,963853886832238615),(1685,67707889381477186628796509),(1686,1008905284121591904),(1690,963870386016215063),(1691,810742502202146832),(1692,126455918198952),(1693,1396163716931960863),(1694,981871590655615111),(1695,777516413555760094553181634604),(1698,11585046203638290464813),(1700,792729753027199111),(1705,1058470171944280203),(1711,1085495068646047889),(1714,6510313489),(1719,1008923974476505180),(1723,9335137998015349260457),(1724,9298244509318241558704),(1728,8670956114573656211590),(1731,1134990677303369817),(1732,837753100084912186),(1738,1058470170803527819),(1740,1080950778497736734),(1745,114852565067384285721010205),(1750,963872585039945786),(1752,103371644061172647422779414),(1756,7158178974346951868550),(1757,126458199736409),(1759,1135030265761988697),(1760,1134993977180651535),(1763,12483747926),(1765,58639839069354975732777094),(1767,990912328974688403),(1771,517946946456313882),(1772,563013179299782682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfba134c2cb10d1 0x21641c883b90972 0x238432f83f310a6 0xe7c28b81dc8597) (w 0xfb426585130596 0xfcc2cc87131556 0x197c0bc8087122a 0x6543bd41dd91c2)) (q (w 0xb2e0c9832b1346 0x1d8419581970ef5 0x211c16584a71502 0x75c470865f0c32) (w 0x4bc13287448597 0x1b244d6865f0c32 0xb2c01b888511c2 0x1c143098a428783))) (q (q (w 0xb2c1e0861914a6 0x1ee43de42cb83ae 0xb2e165846a8783 0x43c25781931479) (w 0x19243698619109e 0x75e0eb82cb10ce 0x51636481450ef5 0x15ca165c41f03e5)) (q (w 0x21da1f6c0f113ca 0xc8c30e44af8f36 0x132e16083530542 0x189a2d6c28718b9) (w 0x157c33c89090736 0x11a1cdc80d1162 0x37440a80af052e 0x124420586c504d2)))) (q (q (q (w 0x250c423886910e6 0x1942023c86b1002 0x125c3a842698a2e 0x207c46b81ef073e) (w 0x91a0f7c1d710b6 0x7bc1cfc40b084e 0x7be0eb8619008e 0x20c2edc27b007d)) (q (w 0xc8c07687a50d8a 0x232414d8dd702ee 0x7bc42888111182 0x18640eb8047025e) (w 0x22ec1cf88b0808f 0x2a02023c1d7008e 0x1dec0cb832b032a 0x21cc4708c510cbe))) (q (q (w 0x27f412341ef908e 0x4bc42d81c70c27 0x75c023861903de 0x1b1419185da8c3b) (w 0x206406e87730f0e 0xcac52183c08bb7 0x20c04385db032e 0x19243d28a530da6)) (q (w 0x7bc097861d1562 0x7be0eb80470c32 0x314451e81970f05 0x1aec30c884f1a22) (w 0x7bc43388bb0c92 0x24f2023c1d7008e 0x11c23541d784fa 0x49c1998302808f))))) (q (q (q (q (w 0x1d6447086ef0256 0x9bc32486a70c5e 0x144c1308a7104da 0xffc270852a83df) (w 0xcce48787768607 0xbe40b4846107b5 0x5a627c80b70a32 0x1efc07c84e516b1)) (q (w 0x237c0f743c190ee 0x166a0f7c0370e1a 0x2e0c5ac863109c2 0x9b40f783270bfa) (w 0x1b4c31780c504de 0xdc3ab86490d4e 0x2d64271863083df 0xc9c2fe83db9706))) (q (q (w 0x7bc137826d119a 0x1b4c044862f018a 0xdc3ab86490d4e 0x7be1a881f2818b) (w 0x19f44cd86c907b5 0x9e432743db8cfe 0x1b1428a8d65092e 0x21dc400886b095e)) (q (w 0x158c276872287ff 0xffe1ff886889c3 0x13e42d08c651425 0xffe023877b07fe) (w 0x13ec65f8bf904c9 0xc7c19286430992 0x7e469b44e38b42 0xff42068cbf148e)))) (q (q (q (w 0x132419985728a33 0x45428c852b1212 0x5c40ac8179155a 0x375c0b982de8667) (w 0x1c4c19988190536 0x1b24368867d0d66 0xcce2d084e306aa 0x1f419f84fb03e5)) (q (w 0xa0c19987851a5a 0xffc30c8171165e 0x13e42d08a1304d6 0x2ff412a4283808e) (w 0x284c1358283079a 0x11c0b884f90b42 0xb0434e425587fe 0x27741f0420b8416))) (q (q (w 0x91a141c697069e 0xcce42f829b0a3e 0x186430b899716c9 0xa0a19fc3ff064e) (w 0xe740d1822d09da 0x2d9447d854503d6 0xcfc14d890d129a 0x1b1419983270bfa)) (q (w 0x15bc30c83ff04aa 0x37640b9860e8667 0x5c419988191b82 0xcce30c83ff04aa) (w 0x11641ce899b02c9 0x23ec48681658d96 0xa6c228866716ca 0x214403e83270bfa)))))) (q (q (q (q (q (w 0xcfe4608785119a 0x29c444287410189 0x95419f8333018b 0x15bc02384ab07fe) (w 0x304212ac6190b6e 0xd440f9828b1aee 0x218c2d083a90cea 0x125c19781f68517)) (q (w 0xdc25780dd0e96 0x7de43b85fd1002 0x243424b81eb09c1 0xcbe2fe8b6511f6) (w 0xa2c0fbc1f70d89 0x16dc023884710d2 0x3102199c2550c32 0x2cbc6268b930aa6))) (q (q (w 0x375c53883cd0512 0x118418f84c3022a 0xbe451081f30c86 0x13e42d0867506a2) (w 0xfd217cc17102b2 0x13b40438405070a 0x17a429b871b0582 0x130c262842d0766)) (q (w 0x135a19fc56f0992 0x14ac22d8233080a 0xcfc3ba863312c6 0x266c38983050606) (w 0x49c35e86e90e7e 0x1b2c36881150256 0x15bc4a080590d92 0x13a202cc3270536)))) (q (q (q (w 0xdac244871b0dea 0x144c26e852709da 0x242c3898b090606 0x1b34368873f1336) (w 0x17f442986c90d96 0x12ac42f832708a2 0x2b7c12342338ade 0xa6c1ab86c90d66)) (q (w 0x9fc0f482e2848f 0x2742db83230642 0xa0a171c8df104e 0x8c0f4822d0582) (w 0x1af416e8d11060a 0xb8c1a986c90d66 0xa6c2b7812b024e 0x82a171c8df104e))) (q (q (w 0x25bc0bc83090106 0x2f9c35c86b50cbe 0x3a4076827f03d2 0x375c0bb83230642) (w 0x209c46f824705c6 0xa6c04e85b70ade 0x15141988500813b 0x49c0d180ed092e)) (q (w 0x2d9448688fb0256 0x17f46ec894d0c1e 0x8cc14d809d064e 0xbe42b784ab018a) (w 0x16dc30c82550666 0x46c0b2409d808e 0x11445b2890d11f6 0x214419385fd1bb2))))) (q (q (q (q (w 0xbe404e88c1119a 0x12ac30c82550666 0x2c4360409d808e 0xaec2f382df0506) (w 0x167455d861f087e 0x1aec3a0827704f6 0x37424b84910e6e 0x221421584270d8a)) (q (w 0x26d447580370c92 0x21a4205880110d6 0x12ac3148619108e 0x274439856f008e) (w 0x14045c18b0a8163 0x10ac24b86c50d92 0x2c443b8a4d006e 0x200443988690816))) (q (q (w 0xd6a058c09d10d6 0x64252871d0a6e 0x13ec63a842d0dce 0x5c408a8c07147e) (w 0x184c064881f0ade 0x31602381c710b6 0x1b8c25987fd0d11 0x20c0438389091a)) (q (w 0xc841ae82611236 0x151430f80dd0f72 0x9dc13d859d1576 0x132436487370dde) (w 0x109c24b84910d8a 0x26d4215803711c2 0x1864062840b149a 0x274023856f0956)))) (q (q (q (w 0xcba062c6290162 0x216c4798059064e 0x19ca02cc81f11ae 0xa6c41388df0642) (w 0x9ec4e9845101ba 0x1b1436486bb04ee 0x1644da80370c92 0x2c404e80470c32)) (q (w 0x9ec3394059818a 0xd4c36283230642 0x2144062c29b136a 0x1b2435d86190193) (w 0x204446080370c92 0x27405880591192 0x74402a825880b3 0x16602c846a80ab))) (q (q (w 0x1924353862f0d25 0x122452684890112 0x20c043803e813b 0x1b143ac827704f6) (w 0x2c6078860e807f 0x1dda093c0f108e9 0x2d6443b412b8b42 0x132427a84f301f2)) (q (w 0x1f5c08d8dd682cb 0x266c584887710be 0x11a413583550d96 0x13d4279856501f2) (w 0x5de264850b09de 0x49c22086810e11 0x1c140c9834b0f3e 0xa2c0a2412790ee))))))) (q (q (q (q (q (q (w 0x211c078812704ca 0x186430b81770ae6 0x11c02c8171021a 0xbdc05e83ae824f) (w 0xd1c03381570ba2 0x130c0b38a670332 0x14cc230846d084a 0x4ac51081f30c86)) (q (w 0x19e08685a1086e 0x2c63de80b10fad 0x2a5c13a827907b5 0x109440c877902f2) (w 0x7fc42f85330bfa 0x2c408d8dd70ffa 0x43a058c5b701f2 0x2c40c98a431a52))) (q (q (w 0x15cc0bb812700ce 0x164086856f0c2e 0x19e30c8171008e 0x2c60cb834b0051) (w 0x57c05ec29d0c15 0x1c1448a8759102a 0x594354877b0162 0x2004439884701e2)) (q (w 0x290c08840b18956 0x46e078810e821b 0x185c2b980b1021a 0x164023861900ce) (w 0x185c432405988d6 0x1c3447b8bfe80cf 0x185c2b980370d92 0x219425741278992)))) (q (q (q (w 0x1c3447b86fa828b 0x15cc0a280370d92 0x11c09384fb0c2e 0x7dc43441278992) (w 0x209c46f872c82af 0x19020b2c45110be 0x32c444484611952 0x10340b2416789f2)) (q (w 0xdc364809d084e 0x51437d868312be 0x1b2430b857302ce 0x11c2db8619006e) (w 0x2c2a04ec12700b2 0x250a093c4df065a 0x29c41f0406780ce 0x7a432886950b96))) (q (q (w 0x2f9c191832101da 0x71c3628353021e 0x1b2440f88d710b6 0x516341895f006e) (w 0x5962a285471575 0x3220b3c39f0289 0x5140b388111182 0x1a0c364895f00ce)) (q (w 0x11ac04e8619006e 0x276076817a80cf 0x207a064c3ab1229 0x1c120a2c1a104a6) (w 0x19c02384f509e6 0x11846548a8682cf 0x13e430b8cb11112 0x59c0338059008e))))) (q (q (q (q (w 0x200405e41678e0a 0xddc40a8759122a 0x290c0c9832b02be 0x11c2558167017b) (w 0x106a0b3c61900ce 0x1dec241853315a6 0x2c41d880290ae6 0x211430c80370e6e)) (q (w 0x37418f86430b1a 0x13cc2f7805902ce 0x1dba014c04700ce 0x1edc3e5803f054a) (w 0xa419281110762 0xc7c42286430b1a 0x59c01b873701ba 0x19c02384f30c32))) (q (q (w 0x19c02384ab017a 0x3e41a940298c32 0x1b2401480bd0163 0x19c02384ab006e) (w 0x21a2014c46b0c32 0x22c2023c8670266 0x7843e84067859e 0x2f645c88c71036)) (q (w 0x4ce4588d2516c5 0x59e02d800517b5 0x2f453883cd0266 0x1d0c2b988a301d6) (w 0x7403984a70d06 0x11c32f897b13e2 0x186c01488e10e0e 0x240c2af40478732)))) (q (q (q (w 0x238432f817102b6 0xe5441a82b4817b 0x1e945af84330102 0x1a0c3a188e10dfe) (w 0xf3445b891d0bae 0x20c411582f082b7 0x56c0ed8abf0012 0x336c02d8005044e)) (q (w 0x228c30685d70992 0x3bc06c86830e86 0x2fc2b980bd01d6 0x231a05ec0290d86) (w 0x15cc05e85c10266 0x2fc47087070c36 0x77205ec0290d86 0x2f4427885115c6))) (q (q (w 0x1c1c394804710de 0x1b0c05f88e1110a 0x11e2db86290052 0x219403e840d0cc9) (w 0x208c39a861b0ef6 0x2f6434884700b6 0x9ac1448aef0a81 0x197c10980730b3e)) (q (w 0x1684014817111c2 0x3be01486c31356 0x10a40a084bb0071 0x128c4c78a3f050e) (w 0x28840f9837508c2 0x13e407784fb0256 0x16840e28c73142e 0x3be01486c31356)))))) (q (q (q (q (q (w 0x25220a0c3250601 0x118418f8a3f022a 0x13ec0958a210c86 0x2f407781410f7a) (w 0x285c2c281fd0766 0xa436185a11356 0x272453840bd808e 0x2722077c02902e2)) (q (w 0x1cc0b3412b82e2 0x238432f812b02f2 0x3bc1e688c50052 0x16a077c029017a) (w 0x45426283c9000a 0xc7c580412b94e2 0x11840fc86410896 0x336c30d888906ea))) (q (q (w 0x23120a0c4fb1962 0x13ec0a083cd0256 0x2f40b8815901de 0x215c014804709f2) (w 0x2b6c13240478052 0x3be2fd84b2817b 0x772095c02910dd 0x22dc4708707025e)) (q (w 0x1d84166414185ae 0x170440888c1057e 0x1b24095829b0282 0x257c470865f006e) (w 0x5c444287290d06 0x137c32341418052 0xcb40d986590702 0x56e23b87ce82b3)))) (q (q (q (w 0x32c42168b210bcd 0x1a0c3a180370d92 0x59c27d815a82cf 0x50427c886f0536) (w 0x18a40148047017a 0x17142b940478b6e 0x56e01488e48283 0x73a0a0c61b0281)) (q (w 0x9dc13d80ed0642 0x1b1401f835305ba 0x233c40b88570536 0x1a0c4af80370d92) (w 0x11c0ad89b50282 0xa446280290256 0x205c0628856807f 0xdc36488e5119e))) (q (q (w 0x1e4a023c68312be 0x114447440c58dca 0xdc364812b0283 0x8e201fc029007e) (w 0x2bc54e8491092e 0x56e01b8757099e 0x21bc01b86c90281 0x21a42bb88cc8283)) (q (w 0xb0403a817882cf 0x1dc06f80db0b72 0x1de0d9865104fe 0x9e406dc1950f25) (w 0x1dc51280da81bf 0x64c3d986c501be 0x16dc07c83210646 0x1b2441388df10ee))))) (q (q (q (q (w 0x374470865f006e 0x37e1958d1081b7 0x36a0bbc37f0225 0xf9a0bdc03f017a) (w 0x13e427984f706fe 0x1f43b0897b022a 0x154465841c78326 0x1dba0e7c4f909e6)) (q (w 0x64c3e18197038e 0x15ac6af878a838f 0x168c03b837504f2 0x233c40b888d0f5a) (w 0x1de125826b0b6e 0x14142d18375074d 0x16ac03b41dd8b56 0x112c20e81bd08f2))) (q (q (w 0x37c3e785051486 0x238432f80370d92 0x1b14135868312be 0x238432f81c71796) (w 0x37e0ca878a80ef 0xf3413881c78f9e 0xc8419186c500ee 0x5ec01f831f064a)) (q (w 0x36c06e812b0052 0x314406f4077807e 0x37419288e50f9e 0x4ac01f802900ee) (w 0x1b24228812a807f 0xfe01f8077806e 0x22da06dc51b1015 0x37e014812b025e)))) (q (q (q (w 0xbfc222817314f5 0x27241a984fb021e 0x1b2408a817110ae 0xfc0148615006e) (w 0xa406f812b11d2 0x43e0cb878a81bf 0x132a095c8c50f5a 0xfc30a407580ea)) (q (w 0x5ce38c865a825f 0x5ee01f83ed108d 0x20c28984550d59 0xf4c47b8171158e) (w 0x21444cb842711ee 0x1ff403a8779032e 0x80c38c80eb10a6 0x1bfc38689e50ae6))) (q (q (w 0x238432f8179003a 0xdc364817b02e2 0xfc09780df122a 0x2441e6403f8052) (w 0xfe03b803e80eb 0x27203bc27b06ad 0x8ec05b4087810e 0x2465a48a170442)) (q (w 0x2762d0882d1425 0x37e2968a6b09cd 0x2d2064c4890191 0xe0c1c38ad907a2) (w 0x238437f873d0ebe 0x177c3cf40b580ae 0xed424280b481d7 0x2b3437781291816)))))))) (q (q (q (q (q (q (q (w 0x10e205ac0f111c2 0x4a62f485e508ae 0x302a097c4970829 0x20e041817900ae) (w 0xda400580110b91 0x56e2fe815a82e3 0x26ca0bdcd891285 0x53e006814f078a)) (q (w 0x10aa0f0cd99084d 0x1a6a0f9cd990ea6 0xe5a06fc48901be 0x14e422141f78586) (w 0x10ec27683eb0e36 0x144c213848911ee 0x213a0ffc8e10e26 0x36642b040af815e))) (q (q (w 0x1efc6c48a0c8417 0x3624092421390ee 0x311409242218ef6 0x13944d441258ede) (w 0x49650381251b0e 0x3aa119c48f0bbd 0xf32075c5731b5a 0x86c1e641d383a6)) (q (w 0x76e0ed83cc8437 0xf320efc1df0799 0x25c1e641d583aa 0x8e613183cc812f) (w 0x89211dc2870799 0x92c14742258496 0x86610c83cc848f 0xf3204ac0950799)))) (q (q (q (w 0x9741e640938126 0x95614283cc84a7 0xf3212ec2810799 0x2f741e6425b84b6) (w 0x9d645e83cc84c7 0xf3213dc24b1695 0x2f2c1e6427f977a 0xa0e60e83cc8503)) (q (w 0xf32142cb250799 0x31ac1e64287986a 0xa2e23783cc8513 0xf32147c4790799) (w 0x33d41e642a59746 0xaee21083cc856b 0xf3215fcc9d0799 0x2341e642c39a92))) (q (q (w 0xb3666183cc811b 0xf32167ca3b0799 0x2ad41e642e39626 0xbe655f83cc85ef) (w 0x2c9a17fcb6d0799 0x92c04843018496 0x78e12581e28123 0xf32181cccd0799)) (q (w 0x1c0c1e643059aa6 0xcb64d283cc8613 0x2072197c5090799 0x16541e643338496) (w 0xd1e125883a867f 0xf32111c24b0445 0x2e941e6400f801e 0xd3e4b583cc8697))))) (q (q (q (q (w 0xf321a8cb730799 0x8441e643578caa 0xd6e12589888423 0xf3203dc24b00f5) (w 0x33941e6403d807a 0xda620883cc86bb 0x19aa1b5c38f0799 0x16bc1e643778496)) (q (w 0xe0e2f683cc86ff 0xf321c2c5a70799 0x20841e643899242 0xe5622583cc871f) (w 0xf321cbc54f0799 0x155c1e64399938a 0xe9e25d83cc873f 0x33a1a4c3490799))) (q (q (w 0x1ac1e640cf8496 0x2ae05583cc80d7 0xf321d4caa50799 0x1f041e64117822e) (w 0xebe44b83cc8757 0xf32121c2430799 0x1f541e643b18c22 0xf1641183cc876b)) (q (w 0xf321e8c64d0799 0x118c1e641bb8376 0x7960f283cc87a7 0xf3211bc2370799) (w 0x13c1e643db883a 0xeb61d683cc809f 0xf3209cc24b0271 0x1cd41e641c5838a)))) (q (q (q (w 0xbe01783cc8497 0xf32194c3290799 0x16b41e643eb965e 0xfb62688998879b) (w 0x14b21fac03f0fe1 0x6140c38a851202 0x9ac53943ff8e1a 0x1aec5f386c50392)) (q (w 0xb5c02344058c92 0x104605e804790de 0x362420ac18b0ef5 0x105c2e1441b83ae) (w 0x1046462841105ae 0x232401b83ff0f11 0x10461fa841107ff 0x107624485211211))) (q (q (w 0x29da208c0bd0821 0x1574510894f0992 0x122443e89df0bf6 0x50620881408843) (w 0x1e4a208c1870ef5 0x3e41938437830e 0x1ed221dca2501ba 0x1e44192843f832a)) (q (w 0x1bb405e844181ba 0x110e01f87e10282 0x21cc222c27d0e21 0xdc36286c904ca) (w 0x1dba225c4430282 0x6243e9827d031e 0x110c0a086c50f72 0x99401b86c90896)))))) (q (q (q (q (q (w 0x3e2225c0370d92 0x115e06e84558312 0x50622584430282 0x1e7a221c03f0fc1) (w 0x72417080e70316 0x9ac13e8a730ef6 0x112e32486bb0d8a 0x179222dc1850f51)) (q (w 0x1dea230c5490a86 0x1b14225827d0126 0x1e440cb8ae08897 0x192435d811b1a22) (w 0x135c35e8d448237 0x11a622b87f888c7 0x1052237c1e10fd5 0x21a4439817b18a2))) (q (q (w 0x105602c87e102f7 0x109c4648c510f09 0x24c20244758ec6 0x16420a846f08ea) (w 0x185c16b80410282 0x185c0a044058282 0x111622286c4882b 0x50402c811b0fc1)) (q (w 0xb5c20a8041080a 0x105422580408237 0x46e43982d70236 0xc840f481a10ce5) (w 0x3743628be70646 0x1d0c23086490d76 0x46c0f4c29b0d06 0x1044ac841c8237)))) (q (q (q (w 0x159c21087f8880b 0x1fac16b866f0912 0x14141f58586882b 0xf5c231441d868a) (w 0x23ec3648459093a 0x1144193856713b2 0x1e5c20e87f91402 0xa6c2db856f0326)) (q (w 0xf840d88d3e87af 0x6c616086970d3a 0x1acc35e82dd0046 0x375c3648121023e) (w 0x1ed419287b917a6 0xa6c3ec856f07ae 0x50402c87e1082a 0x185c202411f8236))) (q (q (w 0x48616b85a104ca 0x1dec0c28d890165 0x1efa059c869030e 0x17f405980f90cae) (w 0x504434812110ee 0x2b40d840b38236 0x344402e81a10046 0x1b2435986bd17ce)) (q (w 0x2ca02ec3531bae 0x47a059c11f03d2 0x3042090c0b30312 0x5041a283eb0596) (w 0x36b20d8c0b30236 0x21dc5b2818d0c2e 0x50409081b101f2 0x3462090c0b3023e))))) (q (q (q (q (w 0x1acc68880e70596 0x1040c682650d92 0xb5c1a283eb0c2e 0x6c407c805c8363) (w 0x62414d81410ade 0x46c08f80b30242 0x61c3c4405d82e2 0x50402c825f02da)) (q (w 0x55a059c05d136a 0x1fe208dc5b7017a 0x114417d80f9086e 0x1b2402e826506a6) (w 0x50402c811b006e 0x2f4059405d8166 0x50402c87e108ae 0x1144234411b80ba))) (q (q (w 0x1b240a0805904ca 0x2cc02e811b006e 0x110a02cc14108d6 0x1ee43e8405d888a) (w 0x1dec0c7817a8167 0xa43f086c504fa 0x7a408dc873008e 0x47c014825e823f)) (q (w 0x68c0a24029808e 0x13cc0778a86808f 0x1b140c38a5481df 0x37419289b50fa6) (w 0xa608d8029023e 0xfc475841b0fc1 0x46e439803710d2 0x17608d805d10e5)))) (q (q (q (w 0x46e01482d70b85 0x239408d84171189 0x26e208dc02908d6 0x11ac06e811f8312) (w 0x17401f84410243 0x10aa014c11b0052 0x196426f83a30826 0xa5c3bd87bf0542)) (q (w 0x125c16e818b030a 0xf3c0e48d890922 0x1aec135823507b6 0x192436280dd0d92) (w 0x1640148345006e 0xfc3f0886b1002 0x13544cc405d90d2 0x219c1fb81230812))) (q (q (w 0x29b403981cf077a 0x3941f7804b044e 0x6cc0c6879f01d6 0x1dec13c83370ca2) (w 0xb8414e8297031e 0x8d41ed81c905ba 0x1aec377870704d6 0x192447086c501ba)) (q (w 0x200401483450c52 0x1f8402c887110d6 0x3ca02ec05d007e 0x19441e786710912) (w 0x374362832304d6 0x1aec16e8023007e 0xa414d88150c92 0x72413583da81cb))))))) (q (q (q (q (q (q (w 0xd1402c82dd0d8a 0x17414d86490d76 0x12242e1405d8052 0x1fac16b821d01d7) (w 0x116a079c05d007e 0x173c2ea83fd1212 0xf6c04681c908fe 0x1b1438686bb04d6)) (q (w 0xd1402c80370c92 0x3cc4f2804108d6 0x3ce16b802900ba 0x9ac5ff8489079d) (w 0xa401b86c50d92 0x279407982d70082 0xeec2d140f380ba 0x9ac11887b50a0a))) (q (q (w 0x374362831f064a 0x17401f87e10fca 0x174090802901e6 0x644646405d81e6) (w 0x1ee43b887b5043a 0xdc36487e105f6 0xfc3f5803f00ba 0x1ee421f877081e7)) (q (w 0xdc36480f305f6 0x3ce02e803f0fc2 0x289407981870f15 0xf245f8411b80ba) (w 0x185c020839b09f2 0x2b409883ef0096 0x9345c281b30bd6 0x2f9c23081a1039a)))) (q (q (q (w 0x1044190829b1a22 0x3cc2db82d70236 0x1d2c4708713144a 0x1d0c32486bb006e) (w 0x1b14137826d0d06 0x16401480dd00ba 0x21ac0ac87be8097 0x2b4072411b9002)) (q (w 0x344451687cb0f6e 0x125c08d83250642 0xf3c1b7849b0922 0x37402c804b17fe) (w 0xdc36488e10e26 0x9ac01486490d76 0x174362826f04da 0x12e244821c8053))) (q (q (w 0x27940208059918a 0xa4235802905ae 0x37408f80f28053 0x63c3c140e58052) (w 0x6cc07785eb0262 0x11840d081cd049a 0x192435d829b17ce 0xc8423586830e86)) (q (w 0x9bc18f80e50e22 0x1b1451280dd04da 0xa601480f300ba 0x176014845506a5) (w 0x21f2072c02908ad 0x6146c48b7f0c56 0xdc364835301f2 0x1f84434802910ee))))) (q (q (q (q (w 0x1743f040ef807e 0xdc36480ef007e 0xa401f86ec80bb 0xa447440f380ba) (w 0x17401b86c908a2 0x1740f4846a8237 0xa421d405d8236 0x394079805d01de)) (q (w 0x2ba43f1402981e6 0x194c0c38afc80bb 0x229c1f240e5820a 0x1fac0f08dc681df) (w 0x3ce014803f0fbe 0x126c3bc818b0f39 0x216c01b89bf03ae 0x15ca08dc0f30052))) (q (q (w 0xffc08d861b082e 0x2bc42f40f381e6 0x46e014803c815f 0xa442886191189) (w 0x43442340f381e6 0x486079811f8052 0x48e0c78c510f15 0x3ca098cdbb1b61)) (q (w 0x3ce47283f50246 0xfc01486190fbd 0x3cc30c81208247 0x4861e2824a81e7) (w 0xc9c58484ed1719 0xf3a084c1091706 0x9ac0ca87eb191a 0xfc07981910d8a)))) (q (q (q (w 0xa3c0ee87ea8283 0x2341ed839500b6 0xc7c3fc85dd016e 0x1b1406e845104d6) (w 0x1f7c07980370d92 0x23601f87e10052 0xfc05bca250ee1 0x2360918141011a)) (q (w 0x1faa090c12100b5 0x11dc3f04123832e 0xfc04687b5007e 0x1e7424d83ce807f) (w 0x236079802910a2 0x275407c894916fd 0x60c08a814b017e 0xc245bb8039030e))) (q (q (w 0x76c18a81fd0d86 0x24c539818b011a 0x5060798363007e 0xa04113834f05dd) (w 0x30920a2c0f314e6 0x324c1d883030422 0x51453981db05c6 0x3cc18a809306c6)) (q (w 0x16c4a2414b807e 0x5140c380f90296 0x29cc04681db0282 0xc54049818b06c6) (w 0x60a046c0f3007e 0x2ddc11d800f0d22 0x285c0e2809d04a6 0xa042d080bf12a2)))))) (q (q (q (q (q (w 0x2ffa04ec0f3007e 0xdc364870d0a22 0x50630d81850ae6 0x25c02d41458236) (w 0x4f43a480d90306 0x55e2fe8a8c8297 0x56643488cd064e 0x32240ac814b0cc5)) (q (w 0x51408d861b0ae6 0x1c344fb87308297 0x5140a580370d92 0x46c361809d028b) (w 0x109a04ec03f011a 0x5663c6814b881a 0x76c04b822716dd 0x16c462417b800a))) (q (q (w 0x3cc140817b0347 0x51404e803f0236 0x215a046c03f011a 0x61c058409d8052) (w 0x3cc04880370d92 0x2440a080b18d86 0x23404e86c301e6 0x32243cd4141807e)) (q (w 0xecc0c0861b028b 0x26a409e84c9098a 0x59c0588141024a 0x24447086ef0e26) (w 0x23404e86c301e6 0x2cc4384091807e 0x2ce6c4821c8163 0x2c405989b71659)))) (q (q (q (w 0x4140c38653022a 0x62c01b86c900b6 0x45459680b08167 0x61c32980f90426) (w 0xdc364805b020a 0x1dea058c18b0166 0x24bc3e840b3944a 0x1ee43b740f98f1a)) (q (w 0x1b2407c82050db6 0x3e632486a7006e 0x141e48bf10166 0x27446280b100b6) (w 0x882059c0f309f2 0x117a079c3c1030a 0x3e409e81418c36 0x2cc002800701e6))) (q (q (w 0x24446280b100b6 0x23601f808d013a 0x24604e80e500b5 0x23140488a89084d) (w 0x274046861b0ae6 0x186408d408d807e 0x2e32048c08d007e 0x12c2b9409d8702)) (q (w 0x1c4c289810910be 0xdc3ab86c911c2 0x1ff442988510122 0x23430b8029108e) (w 0xfa046c08d0c32 0x372048c08d0312 0x47c30c80911372 0x46c01f408d811a))))) (q (q (q (q (w 0x1e5400d891c8123 0x103436d832104ae 0xd4c03f82710542 0x19a436488530ef2) (w 0x61c32486a7006e 0xfc0148851108e 0xa442381110122 0x6e0148847021a)) (q (w 0x6e00d808d0c29 0xa4114403f911a 0xbf400dc01b007e 0x28240e186c68053) (w 0x1b24269403f8036 0x319a03fc01b006e 0x2eac49c408d93d2 0x6c1a0893709f6))) (q (q (w 0x2c60938aae8123 0x1f3c36283530a26 0x30e42168835119e 0x1d0c01b870d0d92) (w 0x9dc13440b38d06 0x1b1403b89150106 0x215c3f88817119e 0x45418889390572)) (q (w 0x1a1c01b86c90166 0x23943b3895d0c92 0x20e462801b0122 0x13ec51f8b430c89) (w 0x51c1a0869f126e 0x2c436240918036 0x83c03f80828163 0xd4a041c01b0432)))) (q (q (q (w 0x205c46787cf0162 0xdc38686c9025e 0x2314472801b0146 0x19ec47440838106) (w 0x1dc32740b191ca 0x23a459c8249119e 0xdc3ab86c9025e 0x30e4216883511ca)) (q (w 0x1d0c0588021028e 0x231400d88e30d06 0x1aba03bc01b0432 0xd4c18f831b028e) (w 0x6c03b80370d92 0x30e203bc07f0106 0x2e4418e82750a0e 0xa8c00d40838036))) (q (q (w 0x2ce153801a8163 0x6a072c2a90035 0xce400d40f38676 0x42610b801a81f3) (w 0x6a086c21f0035 0x217400d41118436 0x47e0aa801a8237 0x6a093c1530035)) (q (w 0x54400d413d828e 0x5360a6801a828f 0x6a0a8c3130035 0x50c00d4153861e) (w 0x4ee09d801a8287 0x6a0a4c1490035 0xc5c00d413f827e 0x59e18d801a82ab))))))))) (q (q (q (q (q (q (q (q (w 0x6a0bdc3190035 0xc7400d41818682 0x6ce014820c8363 0x6a0e2c029053d) (w 0x83c00d41dd855a 0x7a610c801a83c3 0x6a102c2af0035 0xc3400d420d8556)) (q (w 0x846188801a841f 0x6a109c99f0035 0x267400d421793d6 0x86e519801a8433) (w 0x6a10fc62d0035 0x2b7400d4221977e 0x8c613a801a844f 0x822124c27b0035))) (q (q (w 0x30ac00d42098052 0x996141801a84bf 0x6a07bc0f70035 0xa2400d427591ba) (w 0x9ee473801a84f3 0x6a13ecbc10035 0x28c00d4283899a 0xa26619801a8147)) (q (w 0x6a147c4710035 0xad400d429799fa 0xa7e617801a8537 0x6a150cd130035) (w 0xa419b42a3859a 0xaa617b801a854f 0x6a155c9a70035 0xc0400d42ad85fe)))) (q (q (q (w 0x78e0f1801a855f 0x6a15ac32d0035 0x254c00d42cb9b96 0xb8e2b6801a859b) (w 0x6a177c32f0035 0xa400142f792da 0xbf6199801a8007 0x6a17fcd950035)) (q (w 0x278400d43019396 0xc2641b801a8607 0x6a186c34b0035 0xd4400d430f95ae) (w 0xc4e505801a8623 0x6a18bc3570035 0xbb400d43199306 0xc6e291801a85db))) (q (q (w 0x6a18ec35b0035 0x19dc00d432187be 0x1ee03d801a8647 0x6a192c35d0035) (w 0x140c00d432786d2 0xcbe1bb801a865b 0x6a199c7dd0035 0xe8400d433789a6)) (q (w 0xcee278801a8673 0x6a1a0c3850035 0x373c00d434b8d9e 0xd465c7801a869f) (w 0x6a1abc92b0035 0xe3c00d435b8712 0x7e014801e86bb 0x6a014c3970035))))) (q (q (q (q (w 0x282400d43699266 0xe064b0801a86ef 0x6a1c2ca9f0035 0x20ac00d407980f2) (w 0xe3e1cc801a8713 0x6a02fc05f0035 0x30c00d40cd819a 0x1ae035801a8187)) (q (w 0x6a055c0ab0035 0xea400d42f385e6 0xe5e5e3801a872b 0x6a1ccc4930035) (w 0xeac00d4117822e 0xea61d7801a8743 0x6a1d5cb910035 0x1adc00d42438486))) (q (q (w 0x196032801a875f 0x6a1d8c3d10035 0xf4c00d41bb8376 0x6fe0df801a8777) (w 0x6a07ac0f50035 0xeb400d4137826e 0xef66dc801a875b 0x6a1e0c5710035)) (q (w 0x1dac00d436186c2 0x6e194801a879f 0x58642d81610ef1 0x1f42194c0e910ad) (w 0x8221e8c8ef0cf6 0x18e43f543d380a2 0x1f2400f85c287af 0x112403c401f90a2)))) (q (q (q (w 0x216203cc3b10236 0x324078885f0a3a 0x7a08dc7670e56 0x196c23780f10192) (w 0xe9a00fc0410c92 0x24400f43a784aa 0x3221edc07713ca 0x7fc3f940c981e2)) (q (w 0x12ac06487ed0ff2 0x10432d88c503fa 0x1fc03b83db13ca 0x1dc4f2801e8193) (w 0x279200fc0c90146 0x2a8c0b3407780ee 0x7fe01b86c90147 0x45409e871907ad))) (q (q (w 0x192432d868703fe 0x32400f80770082 0x1c0f48140803f 0xf741784077856e) (w 0x2454644820a8193 0x186c06480d901fe 0x1dc08a81510422 0x32615b81db03c2)) (q (w 0x29341e88da31b7d 0x1dc09e861b0042 0xf6401b87570192 0x7c03f88c50c2a) (w 0x1d8c2138cce80ef 0x1a1c039807502f2 0x50408a8b6f0c92 0xadc002800703b6)))))) (q (q (q (q (q (w 0x7c03b8615118a 0x1224563401f80fe 0x328426240778082 0x13e425183c90476) (w 0x3260f4811101e6 0x66a07fcca902f5 0x190411582d30226 0x273453988cb0056)) (q (w 0x25f41ea838b0576 0x7a409380390422 0x672089c01f027a 0x5e43f8419d86c6) (w 0x674089820b80e6 0x45409e86490d0e 0x82c1bf4113803e 0x6ec08984a3033b))) (q (q (w 0xe43248687003e 0x44e08a81e9024e 0x67632486870339 0x44c0ce8c651849) (w 0x49c01c801f0376 0x3fc088811503d2 0x1eec31b8bd88227 0x67630284a30476)) (q (w 0x14441b183a71849 0x1dc21685f9033a 0x4f410889e50082 0x238437f80370e1a) (w 0x7a407f81270072 0x7c0dd853b0226 0x14bc428419d8222 0x4543248687033a)))) (q (q (q (w 0x44c4f2804101fe 0x7a461d83b08227 0x676088811302a2 0x11ec23e80450335) (w 0x83c13a809112fa 0x117c61c82b3058a 0x4440a881e9000e 0x30e42168a2f18c2)) (q (w 0x7a4088801f033a 0x11608981510526 0x10b425080771189 0x5440228c3913ca) (w 0x11608881e90226 0x6c418f8b0106b9 0x5ac1a6409182aa 0xddc1d580c70436))) (q (q (w 0xb40924113861a 0x281c01b84830e1a 0x1fac3b08784824b 0xf5432481250d0e) (w 0xd8c11d8117058a 0x12fc0d682b30606 0x4f409381530546 0x162c0488113022a)) (q (w 0x6ec3618327060a 0x285a089c045003e 0x6c3f5412586ae 0x225438b851110a2) (w 0x8ec09289e50082 0x4f41ae826b06c6 0x6e0aa81b1063e 0x360414b85f105fd))))) (q (q (q (q (w 0x8e414281d500d6 0x394102839f074a 0x7c0dd81130036 0x3194151401b808a) (w 0x6c02280830227 0x18c2fa82268037 0x8e453681d5036a 0x394102839f074a)) (q (w 0x6ec022801b0122 0x314466401b803e 0xa436183ac808b 0xa608883110602) (w 0x6e408b81db05e1 0x554092834d0512 0x49c1518591051e 0xbe418d8029023e))) (q (q (w 0xa7c22f40298222 0x13e40f480c90792 0x24419c82388123 0x31601482810c36) (w 0x309409a81d305e1 0x117c10683190193 0xa40f081e90c36 0xf1446240c5818a)) (q (w 0x5ea062c0c50472 0x164411d828f185a 0x31630a80c504d6 0x1f9a092c01b003e) (w 0x5e409a87eb0096 0xaec53982f100e6 0x5441d881db0c36 0x1a1c08a828503c2)))) (q (q (q (w 0xa409281270c92 0x6e632801f0036 0x24e200fc31f02a9 0x7841d880298166) (w 0x1b0c13c8ca902f6 0x232092c01b0462 0x5ec0f08125000e 0x8c436182791952)) (q (w 0x14f2092c1ff0036 0x238c47281358b1e 0x2ac0b5c1fd02a7 0x7fc00d86c3024a) (w 0x1e1c1bc804e824b 0x1e443b987790f06 0xdc3868649074e 0xeec17781d703aa))) (q (q (w 0x66e01b812f1952 0x144c4f3842f00ed 0x27941f98aab010e 0x235c3fa88bb10b6) (w 0x49400d819b103e 0xdc38686490d0e 0x1de46288e10dfe 0x170a043cca7015d)) (q (w 0x1c644f340af81be 0x4963fa885b13ca 0x188c21585fb02fd 0xdc3a585bb0b7a) (w 0x23940bfc6c50b1a 0x8440a988e30a7a 0x6c03b81fd0222 0x67650782788337))))))) (q (q (q (q (q (q (w 0x32a4110808d02a9 0x1b0c0ce819b0712 0xd520cdc01b00ee 0xca4104822d045e) (w 0x24540bc80ed00a2 0x66c0f9808702a6 0x19243698687033a 0x1dc08a801b0d86)) (q (w 0x21e369833680a3 0x124428b83b70721 0x69c2bd8a4d00a6 0x4bc3b3872b02fe) (w 0x14c13b83d280a7 0x215c00e86c501d2 0x1924343891502f2 0x1fc401b873702ca))) (q (q (w 0x1a1c09288e31952 0x45403f80510c92 0xdc38680af00ee 0x146462801b00a2) (w 0x14e3ac80f102c1 0x1b0c0ce823104f1 0x192436980cc80ef 0x119c41382a680ff)) (q (w 0x1cc2a485fd057a 0x157415f81e70c46 0x872057cc27184a 0x1eec2c6853d06de) (w 0x1454171831f03fa 0x6c02886490da6 0x3363f88c6500fe 0x2ba092c04b0081)))) (q (q (q (w 0x1b141a9826b046a 0x1d2c32486d30376 0x1443f888b7006e 0x14603f801b019a) (w 0x22dc47480eb1539 0x231400d80cd00a2 0x67450a83c080a3 0x185400d86c304f2)) (q (w 0x12240fb407f80a2 0x17641dc8aaf0816 0x2384377870d025e 0xdc39b83d902ca) (w 0x22a2057c8e3116e 0x52c44f40cd82b2 0x122412740eb8f06 0x12c42188806825f))) (q (q (w 0x12e419883ef0746 0x166455583f30a26 0x228c06680eb0772 0xdc38686490d0e) (w 0x1a0c3a187670e56 0x48400c861b0fe2 0x14400d80af00b6 0x14430a88c500fe)) (q (w 0x14607a83d48037 0x13445a3407f8036 0x1ac04b83c0815f 0xe41d740cd83ca) (w 0x86415a85f5012e 0x1d2426480d90986 0x51c0b184890bae 0x51c06680f50082))))) (q (q (q (q (w 0x486462807f0036 0x60c275829301fd 0x2a8c1dd414b812e 0xdc364807f0296) (w 0x6c07a812480ff 0x1fc00d4125918a 0x27540c58d6e80ff 0xf403f813b0a22)) (q (w 0x49401b870d0082 0x231400d80f50242 0x31415b88c480ff 0x1fc00d835b028e) (w 0x41404b8182818b 0x1f12092c05b0243 0x52e454889f07da 0x29cc0cf823b05e5))) (q (q (w 0xf641cc824b16de 0x1c1c0a584270816 0x25c0ed827d11c2 0x5340a480d7020a) (w 0x3d409281150276 0x1fc00d80c5118a 0x84c69584b48037 0x5240a6813b022a)) (q (w 0x1e9c0c5878280ff 0x1fc4aa40c5881a 0x44462a83b080ff 0x2f8412a854a824b) (w 0x4c04c837309de 0xc9418b8447069e 0xddc1d583c117f6 0xf5411881250106)))) (q (q (q (w 0x1312009c6c30036 0x23a2041c4f30e4e 0xc7c0bd82930e72 0x20c01b86c906a6) (w 0x1d0c216801b087a 0x44422f8c390d06 0x4c003823106ee 0xa5c2f883048027)) (q (w 0x2ac2fb81be8107 0x8e4120839f072a 0xd7c041806b0062 0xf04188830d0756) (w 0x1e2018c01b0222 0x7b4007406b83d2 0xeac1418a6d16de 0x14e029879080f3))) (q (q (w 0x14ec03585f50361 0x1e2041c0130062 0x20c26380ab80c6 0x1ac10f81b1035a) (w 0x1ae00980310a76 0x1461c85f501fd 0x4e009803100d6 0x2cc035c20f1271)) (q (w 0x496551817a8107 0x152a041c08301fd 0x128c1cf8481192a 0x3fc05980c717aa) (w 0x20c4e083d506f6 0x78400d80770762 0x26ec046408383d2 0xd4027415381fe)))))) (q (q (q (q (q (w 0x14f424087f301b2 0x13f42c6838b089e 0x27a4375863f0616 0xf541bd80ff1376) (w 0x20c00381531382 0x6c00980770c92 0x26c201ac1e103fa 0x4d447140839486)) (q (w 0x1dc01a81fd0136 0x26e1d880130036 0x309c61281f114e5 0x1d6c1688ad2826b) (w 0x15a452284250d16 0x309c61281350aba 0xec404d8a110036 0xdc364803503c2))) (q (q (w 0x5aa04dc01300ee 0xacc092415380ee 0x1b141358c25037a 0x1b2404d800702a6) (w 0x1dc0f08035006e 0x178201ac1ff0026 0x32a41dd40778536 0x54e07282a08137)) (q (w 0x1d6458a80831a11 0xb0c1d3804100e6 0x26c470865f13ca 0x128c00d80130222) (w 0x31940f0803502a6 0xd6442f40838fe2 0x29d204dca430f7a 0x56658a86f100e6)))) (q (q (q (w 0x1de427807710bd 0x5620b0c03513c9 0x10432488e10cbe 0x7f40b088e500ee) (w 0x44400983cb0106 0xf8c026407783d2 0x1363f987f90fd2 0x20c0268c6500ed)) (q (w 0x1de08881fd0026 0x2f0c10181971031 0x213c52187bd0b2e 0x2384324865f02b2) (w 0x1fc411d89e50082 0x78400981530946 0x20e01a801b00ee 0x2c54684811d0c75))) (q (q (w 0x197c020875902f2 0x1cc3f8811d91c2 0xbba0a9c01b026a 0x54c135823b185a) (w 0x78403b89e50106 0x4e01a80130222 0x21643de8aed10bd 0x7fa01ac84f1486)) (q (w 0x43c19540138026 0x238432f89150ec2 0x45400d88570fe2 0x29841a640138026) (w 0x24540cb820280ef 0x2062041c0411652 0x26a087c1790e32 0xac13e409b93fa))))) (q (q (q (q (w 0x2a6c3da402b804e 0x2843da41538ff2 0x14400941598ff2 0x15f4073843480a3) (w 0x596020885702c3 0x86415a80970f31 0xe12073c0d901ce 0x39c16f82931546)) (q (w 0x58c32486d30d76 0x10400d818d007a 0x51c028803101ea 0x30b40aa40318026) (w 0x25c135827d0be6 0x9e40a481af050a 0x4c08881e5019a 0x492018c03100a2))) (q (q (w 0x59442b82df0526 0x192436986bb031a 0x4c00d818f01ea 0xbbc04b837e807b) (w 0x14401e8ca90776 0x63400d403d8026 0x284453940cd8026 0x58417081c901cf)) (q (w 0x192435d86d30082 0x1b7404b818f10ae 0x53407a801b019a 0x336009803d0292) (w 0x4d430282950c81 0x2407286c504d6 0xc7c36e809706fe 0x5240a6853b01ba)))) (q (q (q (w 0xc401e80cd0376 0x2d8a009c01300a2 0x1f1a018cb470806 0x1c1c01888bf1536) (w 0xf632486d311c2 0xc041de86c31429 0x6c01783c10622 0x11ca028c1110026)) (q (w 0xa8c36386e104d6 0x6c0178127023e 0x14408a81110026 0x6743618614805f) (w 0xbe0288013005e 0xab2028c61b0025 0x1852066c0131952 0x7a4066800708be))) (q (q (w 0x33601780510026 0x8344d980ab08bd 0x14406683010362 0x772055c013005e) (w 0x4c07f80b100d6 0x1e02035c1e1005e 0x103c4fd40cd9296 0x76c0d4412580fa)) (q (w 0xef41d380cc82c3 0x49407f8293051e 0x18543f886830e86 0x7840f4806b00a2) (w 0x2ac00983d9005e 0x1504135823880d7 0x6c418f828f03a6 0x1ac00d805f02ce)))))))) (q (q (q (q (q (q (w 0x97414741638026 0x76c1de416584aa 0x3340b2838f0472 0x1fc40d88293024a) (w 0x1a0c3a181630c36 0xbc055806b0602 0x6c2035c01307b2 0x3ba055c05f051e)) (q (w 0x13f40fd86410b8e 0x1eec2a5837f004e 0xa3c1de82e505d6 0x3fc058839f041e) (w 0x6c03586151382 0x9e0f481e10026 0x8ec007821705e1 0x834064825304b6))) (q (q (w 0x14461c845f0182 0x7a40f080130c2a 0x74c12d8c24801f 0x14f4471405183c2) (w 0xff42e980c18b1a 0x4d430d807313f6 0x3c07f80b1073e 0x1ac0fe81e1004e)) (q (w 0x321a007c02f0026 0x59c18f854104d6 0xbc00782f90156 0x3e009801b00d6) (w 0xbc00985b119bd 0x6c007821103c2 0xe4c4048840804f 0xc2c25a84b70e76)))) (q (q (q (w 0x1ae47087070992 0x197c0bc801d1229 0x304321806b11c2 0x1fc430d88b71146) (w 0x7f408a86830e86 0x3c108802f0026 0x4c30a80270036 0x5e403980e6803b)) (q (w 0x49c1d881db004f 0x197c3f8800f022a 0x4c32486d311c2 0x8419a82f48157) (w 0xec40ed80e68043 0x1cc4748021027e 0x1b4c05588b702f2 0x1fc447086490cbe))) (q (q (w 0x4c1ec800f022a 0x760098615003a 0xb5430386370b45 0x15341d887bb0172) (w 0x74c0ed825b05ce 0x1fc40bc807301ce 0x2384324865f0da6 0x5440f081151382)) (q (w 0x6c00e86150422 0x9a00dc013001e 0x192436988e10cbe 0x7400d80510fe2) (w 0x3c08a8013005e 0x5e40398a6c8037 0x197c2a0826b0fe2 0x3c08a801f11c2))))) (q (q (q (q (w 0x1cc5b7401d8036 0x7e470865f02f2 0x3c00d811505d6 0x3e009801d0fe2) (w 0x4841d88ca904bd 0x6c400dc00f0026 0x2541748b6e803b 0x6c00e83bd056a)) (q (w 0x6e00780130242 0xec404b8c6514e5 0x6c0a6814902c2 0x1b7200ec013001e) (w 0x2dba010c149029a 0x58400e8021012e 0x4c00d814d0292 0x9ac19f400f801e))) (q (q (w 0x6e56f88508027 0xa7c05d83b30235 0x83c0f0808c803b 0x83c0f080290222) (w 0x7422f40218222 0x104237801b01be 0x1aec47087130c2e 0x2b7c01a401d8c92)) (q (w 0x185c020845f009a 0x192435d88e10e0e 0x7a41078021003a 0x3fc14981fd0222) (w 0x2b7c3374027801e 0x31c61c804d006a 0x1aec010801d004e 0x3c47086490e0e)))) (q (q (q (w 0x83c0f481fd0526 0x3a00ec11101fe 0x8e200ec01d08d6 0xeac1d240218ab2) (w 0x7405140278712 0x113200ec6490da6 0x8ec2d440298abe 0x3c30b845e805f)) (q (w 0x217a01ac11103d2 0x29643de404d8c42 0x1f7c42c885f109e 0x22fc09788cc80a3) (w 0x23641388df0ff2 0x2563fc89a30f25 0x10641be806f01a9 0x65404a85fd0aaa))) (q (q (w 0x1be0c984ff0406 0x270a04ac5650719 0x13c4fe871711ee 0x29243f5404f81e2) (w 0x28e2f0884e812f 0x7e4051804f012d 0x16340ef80950616 0x2cc31f84c90762)) (q (w 0x24425180491062 0x3c30b804106d6 0x14fc0f081fd003a 0x3fc10782930222) (w 0x13407888148093 0x31dc0018770809f 0x1f643f587f30fd2 0xfa44f14003809e)))))) (q (q (q (q (q (w 0xc27f806f02de 0x83c14981e902be 0x77c04a824b058a 0xd41d886170082) (w 0x14fc01784a30166 0x3fc0f0800f003a 0x54a001c1110092 0x192440a86d301e2)) (q (w 0x185c020800300a2 0xbc25180b3006a 0x3c07f82930092 0xe08881e1003a) (w 0xe92013c0270361 0xe0c18883ab0692 0xbe001800f003a 0x28043da84db11f5))) (q (q (w 0x6c201ac7e90ff2 0x29fc6bc40498006 0x9c0b383ab073e 0x12400780030706) (w 0x2f92001c01d005e 0x11aa00ec7e91402 0x5ca001c00f0006 0x104470865f0106)) (q (w 0x1e4400986c4805f 0x49c1d88617005e 0x4e0018115001e 0xa62024c617001d) (w 0x4c02480410cba 0x454470865f0e0e 0x562009c1110006 0xdac251897d1652)))) (q (q (q (w 0x185c04a824b0082 0x4f409383b103be 0x8440f08115001e 0x4c088853f0006) (w 0x1ef40578850809f 0x10448a80f111b6 0xec40ef809480a3 0x1be007813f03f2)) (q (w 0x1bc08a808300a1 0x3c30b836b0946 0x44429f801303c2 0xa62009c04f0006) (w 0x185c020801302fa 0x4440018115001e 0x2a4c0264013809e 0x1343a9874e809b))) (q (q (w 0x16ca026c08d0bfa 0x290c0c98203122a 0x20c369815280a3 0x10402680510c92) (w 0x45402780130092 0xea009c1110006 0x197c06c817900e6 0x11aa01dc8e1122a)) (q (w 0xc22009c00f0026 0x50c0dc849f0302 0x344020404d827e 0x6b40aa8617063e) (w 0x3c37087ff0d8e 0xc08f81270026 0x214406887ea809f 0x5da028c7631212))))) (q (q (w 0x66431e877708da 0x13cc0ae84c10afe 0x10444a871700a2 0xc242ad8617063e) (w 0xa44530828703ea 0x49c09e83890682 0xea400182a304d6 0xcc039802b022e)) (w 0x3c00981df16de 0x51809e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,873798393872465966),(4,98967590600839),(7,15436628014),(9,873798394744913966),(11,657604719695413264),(13,93700015981186697497296927),(14,76170370127769744253009950),(15,765703199205351450),(16,1040456320304889902),(19,9334872249898978459763),(20,76170591758937146599858224),(21,129201811284014),(22,4381532852081048213366829793575056),(23,8855401025767003643930),(24,856730678145897723134166622234),(26,76170370127792286120509470),(27,413),(28,94018043199622),(29,7305658325502976581658),(30,76170960693818622468612122),(31,5801219808203854782019430184280078),(32,14362787926),(34,1135030265762152572),(35,166042362306595),(36,14429995054),(37,16979337303),(38,4868360195334482662327146865803379),(39,8080547702678655909934),(40,5132043911975202049852748824731694),(41,72542264503368492559859726),(42,6126015625368137010532962571214854),(44,139103657787479),(45,126456119214177),(46,309518863618560933369928286242),(47,139103321907373),(50,8080520681630714650758),(51,8634085152665811779610),(53,42041399456092968159770420117307080710),(54,139102985576473),(58,79724190687278),(59,76171181924154666487349392),(60,93468824289326),(61,1053945678844493871),(63,57493654617255370003802555713768702067),(66,14942074387581001416719),(67,238060039585838),(73,87420906364974),(77,6490995062957126727328049517551642),(78,247613398103517349160107237410),(79,12214747190),(80,1024029),(90,153824247165830559872306893874126139940878),(91,86871082655774),(94,16980517099),(95,1139543212648317146),(97,8043627186336402997391),(98,8043496541810470821912),(101,104581381609640741120475162),(103,76473450479729094610018351),(104,391846156621307918),(105,65289853400927223210492040),(107,8486511180838037700742),(109,76473450479738443814740082),(110,60),(113,68007944075539751606018063),(114,12148170866),(117,981902376175411290),(121,16980091061),(122,14429708334),(123,87421443268750),(124,12685058205),(132,15772000427),(134,15771984011),(135,10552357344464720879642),(137,986394982431809582),(139,129202750808110),(142,8302016735548023234574),(143,14698111115),(145,711652863495634974),(147,14698111123),(148,916177787546131378791088799762),(149,126450279841808),(152,846820508149572219236770308118),(153,856722215074679958388804870170),(155,8523359626942741372974),(156,824246153520504879),(157,10671595675),(158,14698127515),(159,10537361555),(160,70730240945603495507083379),(162,1008923974476734579),(163,14698143899),(164,10671579283),(165,856725237389674878262953295898),(166,10671579275),(167,8670956120620299018355),(170,12617924778),(171,8265105198913409671228),(173,37783175118555553999888475),(174,72543851175597248313688179),(179,12617859226),(180,626470506329990310133056618611),(182,16107307055),(184,1925315),(186,104584702257691367991140371),(188,157232243359758),(189,12617924762),(192,16980091037),(206,1058470171877007406),(209,126458871079046),(210,1135030261601239129),(213,873792345753075846),(215,124804368777350),(216,11946770586),(217,1342130966025822218),(219,873793445264703622),(225,157240564899854),(226,1378131176279400466),(227,126458936918032),(231,76473450475234845865468019),(232,1324087979945549830),(239,127004801294382),(240,11611234350),(241,57128497300358411217584175),(247,76473450479735145682714805),(255,1392794),(257,963870386419859479),(264,12684976283),(265,87421577379930),(266,711652309981650974),(270,16979337304),(272,12617859219),(273,70730241085224981237751855),(274,1053936882281431087),(276,15503745078),(281,63227757518873),(283,1040424983082360878),(287,981870490338205784),(289,15772180526),(291,797231703320035375),(292,9335106441476708581423),(298,97318121644078),(304,6510190606),(305,7157994304219489812526),(306,873801693615439918),(307,1085494517749325969),(308,2028377149487147582856308617043978),(317,139103992914035),(318,129203757498414),(319,1040428282355720238),(322,7158129427602614665262),(324,12416622762),(325,810744701494034478),(327,100617327837352),(332,856725237389422654143160631322),(337,8080547699380926505006),(338,1085460978416599086),(340,95117487751214),(341,986405975736017011),(343,626468389196880210121209200687),(344,264949393471234821048244518918),(345,819754100241612915),(352,1823976541990764550),(355,623989487689330232623090040919),(356,212942008510136900825406062598),(357,7158183477944901517446),(358,87421577379868),(359,93469830922286),(365,1585335795895246939),(374,100616723710103),(379,1135006074090520730),(381,21475221521),(382,1053940179675463727),(385,846778446986428531),(387,1062963870932803631),(388,846776797584769139),(391,129204562944139),(393,120960977617055),(394,1085460979356147758),(398,9335106444225487724591),(400,139104060088490),(401,139099630723229),(404,1035927971933904915),(406,129203958825006),(407,128657558495279),(408,1841990940500246534),(409,12617703571),(413,8670789457197181001843),(414,856725237389530740534217719834),(417,65289927318518353005535366),(418,139104395567159),(419,797231153564221487),(421,129205234032779),(423,120960977658003),(424,120410617757855),(427,139103456174248),(432,71031550085837409116962950),(433,132503030603822),(436,846764151456030862),(441,1139534415481421978),(443,819748601005752435),(448,132506923581613),(449,1085494515199189038),(450,120409141166239),(452,1139510772894089331),(454,8560329705973458714759),(459,139104395952301),(461,62480855764734559714743111305782501420),(464,1139534412393635886),(468,1058472915756965934),(469,12148097178),(471,120408470012063),(474,1085496714423746606),(478,873798945037435014),(479,4612203991214515216415),(483,119860459298954),(486,1085494517749325870),(487,9334876754598251790471),(490,126458199982195),(499,8892344074404938547394),(502,12765628837499559452698),(504,335),(508,1058465771481809034),(509,183623408467982),(527,76473450479738445626884211),(528,1139543212647260247),(529,247614305093047990154204168202),(531,6510272592),(533,6510313552),(540,12470404365078758055954),(559,70730241085215083955568755),(560,203417369485362),(565,1892466),(579,53332153016342),(586,12322934006825852723217),(588,14942272545964605792262),(593,98967590625448),(596,1139543211641512051),(598,5387097863744825712655),(602,12765664863547799822362),(606,9335115471219240435867),(620,100953940049995807582715918),(647,111230030891126848917733406),(648,12987642820769193140311),(649,23623114825),(651,14351814606019314769930),(660,193520556802136),(661,193520556802128),(667,23757406307),(672,491568),(678,98967590600871),(689,1621357445551554600),(712,132503030833198),(713,9335137998013872963760),(722,6937138747480824195424324179132471),(730,7626473246915312188082296614936610),(735,1085462629361762350),(747,6510313560),(750,1139543212312363181),(753,1053969871657287846),(769,1139543212648169648),(772,12282019937),(778,1499250),(787,930965670292386916176769679394),(791,166029410197518),(804,432),(805,1837523630058856473),(809,716157013214765191),(814,7018421895296153251793295267586074),(815,3514655),(822,1139543212648169641),(823,15503638614),(826,1085497268072161425),(828,206715166138455),(830,3383583),(833,420),(834,968361341395017863),(838,11437499269896189689875),(839,3187043),(842,3186983),(844,3186987),(848,247723820377620494),(849,3481903),(850,2951812344557387202574),(851,3547439),(853,3186995),(855,138553901416509),(856,1085496717980950733),(861,3547447),(863,3579064711052293169169),(865,15436898419),(866,48),(873,3547457),(875,1504242962169978911),(876,3318099),(877,166029410254865),(879,10402258975),(880,7158048349614041513999),(883,1080944184179867760),(885,9335043393282626437235),(887,3514703),(889,3187027),(891,16617195862012035563948715911994892294),(892,247617327665756854972760399894),(895,3514711),(896,16108011567),(899,3514715),(901,1053922586415644778),(903,47832447180831),(905,3514721),(906,1859767),(912,26391433527310),(917,3481963),(919,48384350765078),(921,106394770001256980044062807),(929,3449203),(932,8080367511959618904086),(940,2080555022),(942,26390359621646),(946,8389001245),(947,424),(958,289711822989868742133856722978),(959,702640715096104976),(973,8389550168),(1027,58830046847058),(1031,981864992377716826),(1033,1008886590141939808),(1034,3691397142),(1042,107212987293711),(1048,1139531664017686696),(1057,139100838174745),(1086,950360),(1100,1103499570611110003),(1105,1666451723256750181),(1136,428),(1146,1139540460714754163),(1147,193520556802135),(1152,1080987066072694873),(1154,3547184),(1157,3449209),(1166,6510280784),(1169,111834936455214295537082418),(1170,68010194884602205730046111),(1183,9335002864184515059827),(1186,76170591758937148277653564),(1192,1139543212648317130),(1199,3449143),(1203,8486484122404553154610),(1210,1134987379708313724),(1219,7785349180),(1227,1008923976489705526),(1228,1558304301117038618),(1241,8080637785666051260531),(1242,925743),(1248,1139543211977056371),(1251,1085497268004847784),(1255,3481969),(1256,626468390340871114055342456947),(1258,1135030266030686301),(1259,64684246680382504472526987),(1266,1761394),(1270,1504255606821888014),(1273,29922832695026112912244742),(1275,12987642854854590857313),(1280,1134993975368638494),(1281,270242369075757070),(1291,1139543212648317098),(1296,1139544862318485724),(1298,385041),(1303,63779392602162),(1304,819742003801505815),(1306,139104060407989),(1312,8080642289266014240910),(1322,131951059410991),(1323,157233317142550),(1325,13577366650333239574576),(1328,131953543487632),(1332,123154966773807),(1335,96768431890447),(1336,3154370586),(1348,126453501665361),(1353,47832447049754),(1357,21475860509),(1358,68725987041368),(1371,819741997224288271),(1380,1288055334031802390),(1381,1035911483017846807),(1382,17044175241230),(1401,3154370582),(1403,1504261105521393678),(1418,1288077325875011598),(1429,21476384816),(1437,50030933434397),(1443,517964540790104090),(1447,132506990739537),(1452,68727195009084),(1457,12765664862997775466522),(1463,93469629595694),(1464,648596970684858415),(1467,7158160953350030549130),(1469,12323438472114914017294),(1473,21475860533),(1474,14315123789751940145186),(1476,68727195009053),(1478,14905419600110645796898),(1481,819754099772031030),(1511,1135011021960085660),(1514,873796744135131270),(1527,986404327542382734),(1529,107212048482320),(1538,1008892086827352125),(1541,1504264404458881038),(1547,711653962940539014),(1558,1548336),(1570,1008892088639234076),(1583,1135026963334570077),(1585,1396179110094872614),(1586,177),(1604,123159664853081),(1615,968361341395034254),(1620,189),(1626,117657408553007),(1630,1134986279256858705),(1631,702640713217220636),(1651,124806650757288),(1685,67707889381477186628796509),(1690,963870386016215063),(1692,126455918198952),(1693,1396163716931960863),(1694,981871590655615111),(1723,9335137998015349260457),(1759,1135030265761988697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc22037c24100ed 0x144037807794c2 0x4f4151804f0752 0x13e0098003001e) (w 0x9fc12a8c170659 0x1be2ac827c80a3 0x6741ab80838186 0x4c028804d009e)) (q (w 0x7a028c00f0006 0x45418f80350ab2 0x4c026804f033a 0x20c028800f0006) (w 0x674009800f009a 0x1da00fc003009e 0xc7c02940358302 0xa4c01d801c809b))) (q (q (w 0x10401a804d02aa 0x2dbc03980330c2e 0x77c69e802b050a 0x13c00f80070752) (w 0x4c0018115001e 0x7e370803e803b 0x1d4017850f0bc5 0x77c30b8b6f0066)) (q (w 0xdc32f8737003e 0x47c151826b11c2 0xc08a800f024e 0x19ba00fc01d0026) (w 0xc08a800f0cba 0x2384383865f003e 0xa64337402f803a 0x7c4708707005e)))) (q (q (q (w 0xc08a800f003a 0x16841908ce6803b 0x264131401f942e 0x19f43648b2a805f) (w 0xa4c04d801a8067 0x1c34288803302aa 0x1a0433e895f0d92 0x34c1f3401b821e)) (q (w 0x139424182150fd6 0x2e2419a89870992 0x6c3fc8a010f6a 0x2414486170082) (w 0x7c01781170056 0xa8c13583630b22 0x45409e8127023e 0x4c00e83830006))) (q (q (w 0xe2400f401b801e 0x6c010819c8057 0x8600780030026 0xa601489d50969) (w 0x841b18c1700dd 0x3c001801b033a 0x21c3a34021803a 0x3e40aa82931246)) (q (w 0xed430b8ce70082 0xac01081df1a7a 0xc00d819d0a6a 0x3c009801d0706) (w 0x994079828a8037 0x4c08980028043 0xe2463280208057 0x3c009801d0706))))) (q (q (q (q (w 0x12401e8040803b 0xc08a8285027e 0x74015801b0026 0x1864007846b18ca) (w 0x30144a24003801e 0x8dc0db4013919a 0x5240a6800f03c2 0x24c154401b8006)) (q (w 0x4dc0f081fe803b 0x3c09b801b01ea 0x3c235800301ea 0x23d2007c7010007) (w 0x6e00785a11952 0x1c7c30085630c45 0x87428b89f3092e 0x15e42bd812b00ae))) (q (q (w 0x5e42c6832901c2 0x94412688f50eb2 0x1b14471831f04da 0x7340e582fb06a6) (w 0x1b24470865f0342 0x1d9c39580370e96 0x21412c40218006 0xa745c680ed0562)) (q (w 0xb7436281e705c2 0x205c46788e31a72 0x16dc1a2802118c6 0x1a0c4af87670d46) (w 0x6c3f888570006 0x224001401b801e 0xae1ce805c8043 0xd4c0f3879b0c46)))) (q (q (q (w 0x233c4748d390bfa 0xdc364874b102e 0x3c1c0801b0b6e 0xac312402f8d86) (w 0x1b243a583530c46 0x1bcc24c84388057 0xe742b1871f0e46 0x1e6c3118a2f08a6)) (q (w 0xdc3a581cb05b2 0x188a019c0ed0bfa 0x95c12c82b103d6 0xca4076803318c6) (w 0x197c3ac8b1502f2 0x1a8c01b874b11c2 0x205c341895f0ece 0x2242fe88e3119e))) (q (q (w 0x1fc42db800311d2 0x6c007802f10ae 0xbe0fe83aa8037 0x3a416c84990251) (w 0x9443ac8b1502f2 0x238432f86d9039a 0x1a32019c6830e86 0x96404080850a2e)) (q (w 0x1a0c351895f0066 0x2e1434785370ece 0xae400186c5171a 0x233c40b856f0036) (w 0xbe00d802f0fe2 0x215a019c0e90d19 0x72c134402f805e 0x95c3ac8201040e)))))) (q (q (q (q (q (w 0x2243b386a30e42 0x4640c887ce806b 0x5e407085170f5a 0x205c470865f0eb2) (w 0x94401980848077 0x2e345c2878b0076 0xae401a4033944a 0x238c01988cf102e)) (q (w 0xae440b88cf0fe2 0xbc341895f0036 0xc36f88570006 0xae2fe802a8037) (w 0x12f200dc01b0fe1 0x285c2d089510422 0xce361802f817e 0x843ac80f10cdd))) (q (q (w 0x26d400140218036 0x8401dc7f5006b 0x80c02581228093 0xbec3b886170fce) (w 0x8400180370d92 0xa4c03d404d8036 0x37418f804d102a 0x1260248003068a)) (q (w 0x34d40cb804b10a1 0x1de43ac86170082 0x1f7c00d8003144a 0xd442d404d8092) (w 0x12455b804c809f 0xec05e80498006 0x2bcc001404d8042 0x164c0798b9280a3)))) (q (q (q (w 0x9ec6328d770c06 0x13400d8049009e 0x1b14137802a8093 0x16dc01b87ed0fb2) (w 0xc01087f90076 0xac412c40218092 0x2e0c28985b48057 0x1d2c30b85fd132e)) (q (w 0xdc36287130da6 0x217c3fe88e10c92 0xee42885b70006 0x65c026ca250ef1) (w 0x2bcc30b8d350076 0x1f7c00d804f0006 0x186400dc0490042 0xcc432582c88043))) (q (q (w 0x3a01dc0ad025a 0x74401540498042 0xae1378b850d2a 0x2e14160869500a9) (w 0x13e317826f171a 0x1b5c12c85750bc9 0x1aac0128023038a 0x962012cb850056)) (q (w 0x1a6400080230366 0x9b40568b85009e 0x238437780248003 0x1a9c31786830e86) (w 0x5ea011c0890c92 0xff418f866d051e 0x7f413586a51406 0x285c01781690766))))) (q (q (q (q (w 0x2fc1c0800312a2 0x18042ff809c804b 0x22401288e88057 0x12400d80030d86) (w 0x140a040258042 0x45418e805b009f 0x22da029c8c514e2 0x241401589670076)) (q (w 0x64124829308c2 0x16c1308513000a 0x1d0c470871305ae 0x2243178af30d06) (w 0x29c408a86490d4e 0x2dea015c053118a 0x27444d9845d0766 0x27040e7837309e6))) (q (q (w 0x289459d81c68077 0xc74015803b116e 0x45404488e10dde 0x94474800314e2) (w 0x9601080490036 0x233c4828b830001 0x29c4353862f0da6 0x192416b808915e6)) (q (w 0x2412000c56f0006 0x192446788e30046 0x2e0c5798a71015a 0x432486d30bfa) (w 0xb5c0018021004a 0x843f840018036 0x6ac1bb40018002 0x62c04589d68037)))) (q (q (q (w 0x2dc45ea81828043 0x1cc39040238006 0x960b3836903fa 0xddc15981c10449) (w 0x327c00d402b85fa 0x419d800316e2 0xc01182fc8077 0x1b9c16d88128093)) (q (w 0x1b9a029c80f12ea 0x62c4804035806a 0x1b1452a826d0c4e 0x44da88c90a26) (w 0xdc3a588e10e26 0xc32486a7008e 0x62c5b880f6808f 0x62c3c24055801a))) (q (q (w 0x16e30c80d680af 0x1a40308a411365 0x17600083770036 0x205c45b86f90f59) (w 0x32fa034c857119e 0x1634183406f866a 0x32fc19a87650c6a 0x1d5c4ea842b07fa)) (q (w 0xcec00d4075806e 0x2a6c62240778002 0x61c4ea85d7034a 0x1b4c470871313ee) (w 0x3f403440818c92 0x6c030818301b2 0x174000800306ee 0x1a630b88c50c2e))))))) (q (q (q (q (q (q (w 0x42c0c28489047d 0x6c03080210306 0x10402e800106ee 0x1b6c3c2405d80d2) (w 0x6c02e81fd0042 0x1a9c000800306ee 0xd0a00dc0690c92 0x1ac4286837508ca)) (q (w 0x863018081069e 0x374112831f0441 0x8419780810bba 0x29c05286170d86) (w 0x1540068b71030e 0x40c0c18617118a 0xc7c06383848043 0x1b4c26483530626))) (q (q (w 0x8464486490bae 0x400d8055008e 0x1084163405d8006 0x84644804100ba) (w 0x400d8055008e 0x99c418405d8006 0x1241fe84c9072e 0x24742eb82c705fa)) (q (w 0x104006805d065e 0x15402380211912 0xf5400180010036 0x400d80470042) (w 0x8cc3d4405d8006 0x84020805d10a2 0x4001801b00aa 0x9c43c5401b808e)))) (q (q (q (w 0x1cc39086170043 0x17608386850306 0x1c1bb81fd0006 0x7bc00440698002) (w 0xe32041c28d0cea 0x91c2e6842903b2 0x5a41ea8083019e 0xf0c08480470006)) (q (w 0xddc4d985810b06 0x32243a44083800e 0x104329818b01b2 0x1e4c65e86be810b) (w 0x6140a240879b7e 0x21c47087130a22 0x26cc1d98041010a 0xc0348083000e))) (q (q (w 0x172042c01b0002 0x176003837703fa 0x16842a98b4f084d 0xb1a043c047017e) (w 0x1cca045c0411912 0x22e020808b0316 0x22c05f80870d85 0x2384389805d0082)) (q (w 0x11c0008003010a 0x14001802b0036 0x29a2042c01b000e 0x21e00080030d0a) (w 0x1e6c51280571911 0xc0438083119a 0x15e000801b010a 0x1e140c58c890b49))))) (q (q (q (q (w 0x192437f86a70db6 0x7f402b805d11c2 0x1c000800306ee 0xac04288510036) (w 0xc00d8005000e 0x19b202bc61b0037 0x67c25182f7014e 0xebc0f1823d0306)) (q (w 0xb2c080813900aa 0x156001805b077a 0x1bbc30c89ed0f15 0x60c1d9807311c2) (w 0x1c08286531366 0x402b814f00aa 0x27da02bc01b008e 0x182400d405b8e66))) (q (q (w 0x20e38a80be80bb 0x16c44f815b115d 0x1c4c3a188a30106 0x194c30d88e10d06) (w 0x16dc02b805d020a 0x6c02380010ade 0x15430d814e80af 0x29a202ac0470002)) (q (w 0xc02a81050ca6 0x15600d800100ae 0x1e14644868506c1 0x374512879b063e) (w 0x20c4668013030a 0x4001805700aa 0x19202ac01b008e 0xc19782af1952)))) (q (q (q (w 0xcbc00d804f0002 0x233202bc00300aa 0xc7c07d860902ae 0x117c15580650306) (w 0x15c027832f0c36 0x6c0008003065e 0x18640d1404f80aa 0x136454488c480af)) (q (w 0x1cc30d88e10dde 0x15c08286530306 0x32f202bc0010c32 0x15a02dc42b16b2) (w 0x6e00d8055009e 0x92027cca90665 0x26643854025985a 0x23844ba8707005e))) (q (q (w 0xb340d78d2b0142 0x4ec0a681150426 0x32f2017c1470292 0x2040c5805b00de) (w 0xcc4ea80130a56 0x4ec47087130c2e 0x4023801b028e 0x15605e80468067)) (q (w 0xa45a3826d0735 0x16dc001805513aa 0x1c1c09d8115008e 0xdc3a588e10e26) (w 0x6c0a380330082 0x2843e340298002 0x322402585a48067 0x15602088e10dfe)))))) (q (q (q (q (q (w 0x13245a380eb00cd 0xd4c18f807b0dd6 0x1b4c1a280550316 0x1c1c020833d0c92) (w 0x10401e805591c2 0x4ec08a80030c2e 0x11c00d81470292 0x216201ec0290002)) (q (w 0x21443de884f07da 0x37418f884280af 0xb14016405b8f5a 0xc24181893f037a) (w 0x8fc18f848300f6 0x4ec02d818b06a6 0x41c0a386490da6 0xd14462814d044a))) (q (q (w 0x23843838057005e 0xb608a81470276 0x19c03a818b0101 0x1c1c01689d50196) (w 0x4540a3813b11c2 0x32c0188032805b 0xb4020805513aa 0xa401e88e10e0e)) (q (w 0x4ec08a80470006 0x400d81470292 0x36fc0c580748053 0x4c2eb861b1912) (w 0x11c001808313aa 0x400d81470276 0x186c01440138052 0x5240a6807e805b)))) (q (q (q (w 0x122c062402f828e 0x14ac294814b168e 0x2384389870700ce 0x10c14680a88063) (w 0xff4292823f011e 0x2384383814b084e 0x231c09988a08067 0x12a40388032807b)) (q (w 0x317c1cb8225079e 0xbc01884c9007a 0x4c01688e10e0e 0x45402380030052) (w 0x6c0a3813b029a 0xaac22f40138002 0x1841bb401b865e 0x63c01d40298056))) (q (q (w 0xb630d80130002 0x2fbc017c18f16e1 0x40c780128063 0x160418380248067) (w 0xcc01181b10a62 0x1dc01883510626 0xb40a780130006 0xbc0c140238002)) (q (w 0xef40d88b77004b 0xc016814f0046 0x60a011c0130002 0xcec0198b71009e) (w 0xb6000800300ee 0x295401a8c2d0695 0xbe00080030106 0xc61de81ab0361))))) (q (q (q (q (w 0x18c01ac2ed0305 0xd2c5e782450b12 0xbc018810d061e 0x60a017c0330002) (w 0xbc006810116e2 0xc011802d0066 0x4c00081890002 0x185c17d878a8047)) (q (w 0x40c786490da6 0x1e4a016c0130006 0xbe51280dd0efe 0xb408580290305) (w 0xa600180230002 0xa400680330091 0xc4014c0230002 0x6c1118034805b))) (q (q (w 0x842a0401b80be 0x184010c167063e 0x32d409880d90306 0x238437f86190036) (w 0x4009818f0006 0xc60c4802e8037 0x186c016818f0036 0x400980230052)) (q (w 0x404012401b8006 0xc014801b001a 0x1a4006c0130002 0x246328d768037) (w 0x168420f83d5146a 0xddc084801b02da 0x4c006818f000e 0x62401780030002)))) (q (q (q (w 0x4009818f0006 0x6e0c780308013 0x1400180090055 0x572004c00d000e) (w 0xdcc27988991442 0x1c840fe83f88047 0x1cc011808314aa 0x1430d802f0306)) (q (w 0x4140c4818f000e 0x4009800d0012 0x186401040078006 0x1c00d805f044a) (w 0x34002818f0012 0x1600980010006 0x14000818d0025 0x23d41088588800b))) (q (q (w 0x168420f83c7146a 0x534001816d1382 0xcc0008005028e 0x4ec01740078026) (w 0xc01980070013 0x1baa003c001000a 0x26641a2807b0992 0x1e343c18779063e)) (q (w 0x1c1c0b68a2501ba 0x51c0a4811511c2 0x140198003000e 0x289400b40078002) (w 0x140a4814d0006 0x1ac036400d8002 0x4c08a876d0f06 0x51c34187431146)))))))) (q (q (q (q (q (q (w 0x32d45128001000a 0x1c00680190c36 0xcc00480330006 0x63400080050006) (w 0x1854000c0010026 0x1e00089e4800b 0x1d72004c00108d5 0x28c4028400d8112)) (q (w 0x243f840138002 0x4e00086150026 0x5e00180090e01 0x21f447b862b11d1) (w 0xdc38680dd118a 0x423580588033 0x8423580188043 0x1c0208c890002))) (q (q (w 0x271c0c783468033 0x168406d8345003e 0x1aba00fc0010006 0x3c00f80dd0312) (w 0x4c00c800108d6 0x2052007c001013e 0xd1403d82931596 0x37418f88570006)) (q (w 0x11ac00780070082 0xc00d80170002 0x1600280130032 0xc07882730019) (w 0x1c47287f10082 0x3e00488570012 0x19e4006877d0c49 0x1a84243848901a2)))) (q (q (q (w 0x295c340890b0112 0x16dc020800301e2 0x24462800f000e 0x2442b80090fe2) (w 0x102004c0010c2a 0x13400180070e1e 0x2400281970006 0x140018197016e)) (q (w 0x2600086150012 0x12006c1850009 0x29a2007c0090316 0x3c00380410096) (w 0x14443e440038006 0x1141a98335001a 0x1b4c38680070082 0x240018649006e))) (q (q (w 0x14004818d001e 0x2c000c0010c2a 0x161b680008007 0x2003c3670001) (w 0x44000400986e2 0x3600a80008017 0x2007c3650001 0x221c0004011900a)) (q (w 0xc00680388027 0x2a4c43d40158016 0x45430c884b0c2e 0x3c00087e5098e) (w 0x185c43d4017800e 0x420587e5016a 0x220c11480130022 0x209400b887f0dce))))) (q (q (q (q (w 0xc005800d0002 0xb5c30b811c8033 0x6411480010fca 0x660008017104a) (w 0x1bdc40384590e5d 0x101c20083870846 0x2b3457b83fb025a 0x5d437780f10772)) (q (w 0x238438386ff0cbe 0x34ea008c0130022 0x440398b6f0392 0x212c43d86490d76) (w 0x90c30c86171122 0x1f9400b887f0032 0x5400180010dce 0x2008c00d0016))) (q (q (w 0xfc4605401382e2 0x400988910772 0x12540c78bf2802f 0x5c44188e10dde) (w 0x21fc00988910dce 0xc006801106a2 0x2c00780070002 0x14c1918d2a802f)) (q (w 0x1b9c441840b0856 0x441a888e10e26 0x34001800b002a 0x66000800f000e) (w 0x5c2568011031e 0x5e005800d0006 0x3d400e813708d5 0x11ac1d082908037)))) (q (q (q (w 0xb3c1358a5b113a 0x103c57b807314de 0x273c00c801b17e6 0x5c47087670dde) (w 0xd4443f80131122 0x5400086e70022 0x2c003800f0006 0x46000888d001a)) (q (w 0x279200bc2a517e5 0x238432f861b007e 0x2c00a800d10f6 0x5a00cc0010006) (w 0x4008807300fa 0x131a00bc0150006 0x6e003800f0386 0x7600088250031))) (q (q (w 0x11ac564811506ed 0x223430c884b01e2 0x1f9400e88e10cbe 0x760008015001a) (w 0x1f9400e80170031 0x45401340198002 0x11ac1df8b63113a 0xff444683cd0c32)) (q (w 0x6c43f83b915ee 0x238432f86ef0e0e 0x1f9400e80170032 0x5400880131122) (w 0x185c44640178002 0x6e000887b0033 0x2a7469583231139 0x5c1a8887f11ee)))))) (q (q (q (w 0x220c24488e10e26 0xc0058001002a 0x6c0078007001a 0x6600c80008037) (w 0x10cc40384c91249 0x6443d888d08d6 0xd4443f8af707fa 0x224447086ef002e)) (q (w 0x24002801b0026 0x1600780070002 0x2c00b801b01c6 0x392004c00d0006) (w 0x1e40aa811516c6 0x9ac2a68541063e 0x29bc2df82cf16de 0x2384383800500e6))) (q (w 0xc5407a8bf310f6 0xd4443f83b90012 0x440098891002e 0x3c0018001002a) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h51 h55 h59 h60 h61 h80 h95 h96 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3985,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,(R u39 Z2014 39),(R u60 Z2969 60)⟩,⟨⟨Z314,Z4085,Z314,Z314⟩,Z1211,(R Z2218 u111 111),Z3463⟩,⟨Z550,Z1455,Z2369,Z3724⟩,⟨(R u80 Z755 80),Z1746,Z2736,Z3907⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z2055,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4115,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1260,Z2254,Z3539⟩,⟨Z626,(R u32 Z1501 32),(R u63 (R u39 Z2402 39) 63),Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2781,Z3926⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4030,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1113 82),Z2096,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4133,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z651,Z1536,Z2541,Z3835⟩,⟨(R u82 Z910 82),Z1877,(R (R Z2881 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,(R u98 Z2151 98),Z3339⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2343,Z3642⟩,⟨Z678,(R u34 (R u1 Z1669 1) 34),(R u60 Z2665 60),Z3881⟩,⟨Z964,(R u98 Z1942 98),Z2932,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1044,(R u39 Z2018 39),(R Z3012 u124 124)⟩,⟨⟨(R u39 Z320 39),Z4090,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1218,(R u60 Z2229 60),Z3488⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),Z2375,Z3745⟩,⟨(R u80 Z807 80),(R Z1770 u51 51),(R (R Z2750 u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1075,(R Z2059 u103 103),Z3177⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,Z1268,(R Z2273 u124 124),Z3546⟩,⟨Z631,Z1507,(R (R Z2458 u16 16) u64 64),Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2788,Z3931⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4036,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1126,Z2109,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,(R u82 Z1325 82),Z2329,Z3614⟩,⟨Z656,(R Z1549 u96 96),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z917,(R Z1901 u103 103),Z2898,Z3952⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3392⟩,⟨⟨Z524,(R Z4157 u51 51),Z524,Z524⟩,Z1381,Z2349,Z3680⟩,⟨(R u80 Z710 80),(R u98 (R u65 Z1695 65) 98),Z2692,Z3885⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1052,Z2025,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z332,Z4094,Z332,Z332⟩,(R Z1234 u96 96),(R u60 Z2235 60),Z3495⟩,⟨(R (R Z588 u16 16) u28 28),Z1481,(R u63 Z2388 63),Z3760⟩,⟨(R u80 Z814 80),(R Z1795 u103 103),Z2756,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1082 18),Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1283,Z2285,Z3564⟩,⟨Z637,(R u32 Z1514 32),(R u80 Z2476 80),Z3816⟩,⟨(R u18 Z890 18),Z1850,Z2802,Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1135,Z2117,Z3321⟩,⟨⟨Z486,(R Z4142 u51 51),Z486,Z486⟩,(R u82 Z1332 82),Z2333,Z3618⟩,⟨Z660,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R Z941 u51 51),(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4060,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1190 32),Z2185,Z3422⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,(R Z1388 u95 95),Z2357,Z3688⟩,⟨Z724,(R u98 Z1732 98),Z2706,Z3897⟩,⟨(R u82 Z1000 82),(R u39 Z1971 39),(R u123 Z2952 123),(R Z3975 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4006 u51 51),Z88,Z88⟩,Z1063,Z2051,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z348 u103 103),Z4098,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1247,Z2241,Z3517⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),(R u63 (R u39 Z2396 39) 63),Z3765⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z1810 34),Z2768,Z3921⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2086,Z3222⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R Z2302 u61 61),Z3578⟩,⟨Z645,Z1532,(R Z2512 u51 51),Z3827⟩,⟨(R u82 Z903 82),(R u39 Z1866 39),Z2871,Z3942⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4045,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3328⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1355,Z2338,Z3635⟩,⟨Z666,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u123 Z2635 123),Z3874⟩,⟨Z953,(R u98 Z1932 98),Z2912,Z3961⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4081,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u32 Z1199 32),(R Z2196 u59 59),Z3445⟩,⟨Z542,(R (R Z1443 u96 96) u124 124),Z2363,Z3716⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R u82 Z1012 82),(R (R u39 Z1983 39) u55 55),(R Z2963 u125 125),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,(R u39 Z2015 39),Z2997⟩,⟨⟨(R u39 Z315 39),Z4086,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1212,Z2223,Z3464⟩,⟨Z551,Z1464,Z2370,Z3733⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1751 39),Z2745,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1071,Z2056,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4116,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1262,Z2262,Z3540⟩,⟨Z627,(R u32 Z1502 32),Z2435,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2782,Z3927⟩⟩,⟨⟨⟨Z173,Z4031,Z173,Z173⟩,(R u82 Z1115 82),Z2097,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨Z652,Z1545,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u82 Z912 82),Z1886,(R (R Z2883 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4052,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3341⟩,⟨⟨Z519,(R Z4153 u51 51),Z519,Z519⟩,(R (R Z1367 u31 31) u59 59),Z2344,Z3644⟩,⟨Z680,(R u98 (R u65 Z1689 65) 98),(R Z2670 u51 51),Z3882⟩,⟨Z966,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,(R u39 Z2019 39),(R Z3013 u124 124)⟩,⟨⟨Z328,(R Z4091 u51 51),Z328,Z328⟩,Z1224,Z2230,Z3489⟩,⟨Z562,(R (R Z1473 u31 31) u61 61),Z2377,Z3756⟩,⟨(R u80 Z808 80),Z1781,(R (R Z2752 u119 119) u125 125),(R Z3912 u51 51)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R Z2060 u103 103),Z3196⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,Z1273,Z2276,Z3553⟩,⟨Z632,Z1510,(R (R Z2459 u16 16) u64 64),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2793,Z3933⟩⟩,⟨⟨⟨Z194,Z4037,Z194,Z194⟩,Z1129,Z2112,Z3317⟩,⟨⟨Z471,Z4138,Z471,Z471⟩,(R u82 Z1328 82),Z2330,Z3615⟩,⟨Z657,(R Z1550 u96 96),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z922,(R Z1904 u103 103),Z2901,Z3953⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4057,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1182,(R u98 Z2161 98),Z3395⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,(R u123 Z1382 123),Z2351,Z3682⟩,⟨(R u80 Z713 80),(R u34 (R Z1729 u2 2) 34),(R Z2697 u124 124),Z3886⟩,⟨(R u18 Z983 18),(R u39 Z1959 39),(R u123 Z2941 123),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z2026,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1235,Z2236,Z3496⟩,⟨Z615,Z1490,(R u63 (R u39 Z2390 39) 63),Z3762⟩,⟨(R u80 Z816 80),Z1799,Z2757,Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2076,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4125,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,(R Z2297 u61 61),Z3572⟩,⟨Z638,(R u32 Z1515 32),(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2804,Z3939⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3324⟩,⟨⟨Z501,Z4143,Z501,Z501⟩,(R u82 Z1334 82),Z2335,Z3619⟩,⟨Z663,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u123 Z2622 123),Z3866⟩,⟨Z948,(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,(R u32 Z1191 32),(R Z2191 u59 59),Z3424⟩,⟨⟨Z534,Z4164,Z534,Z534⟩,Z1423,Z2358,Z3697⟩,⟨Z735,(R u98 Z1735 98),Z2707,Z3898⟩,⟨(R u82 Z1007 82),(R (R u39 Z1979 39) u55 55),(R u123 Z2953 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4007,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,Z2052,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z349 u103 103),Z4101,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1248,(R u60 Z2242 60),Z3521⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),Z3773⟩,⟨(R (R u80 Z826 80) u96 96),(R u34 Z1811 34),Z2776,Z3922⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,(R u82 Z1103 82),Z2089,Z3223⟩,⟨⟨(R u65 Z440 65),Z4129,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),Z2309,Z3579⟩,⟨Z647,Z1533,Z2537,Z3829⟩,⟨(R u82 Z906 82),(R u39 Z1867 39),Z2872,Z3943⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1156,(R u34 Z2131 34),Z3333⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,(R (R Z1362 u28 28) u31 31),Z2339,Z3637⟩,⟨Z669,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3875⟩,⟨Z960,(R u98 Z1936 98),Z2920,Z3962⟩⟩,⟨⟨⟨Z308,Z4082,Z308,Z308⟩,(R u32 Z1200 32),(R u123 Z2199 123),Z3456⟩,⟨Z544,(R (R Z1445 u96 96) u124 124),Z2365,Z3718⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z1021,(R (R u39 Z1984 39) u55 55),Z2965,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,(R u39 Z2016 39),Z2998⟩,⟨⟨Z317,Z4088,Z317,Z317⟩,Z1214,Z2224,Z3465⟩,⟨Z555,(R (R Z1469 u31 31) u61 61),Z2371,Z3735⟩,⟨(R u80 Z804 80),(R u39 Z1753 39),(R (R Z2747 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,Z2057,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u80 Z387 80),Z4117,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1264,Z2267,Z3542⟩,⟨Z628,(R u32 Z1503 32),Z2446,Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2783,Z3929⟩⟩,⟨⟨⟨Z176,Z4033,Z176,Z176⟩,(R u82 Z1120 82),Z2102,(R Z3228 u125 125)⟩,⟨⟨(R u65 Z450 65),(R Z4135 u51 51),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3602⟩,⟨Z653,Z1546,(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨(R u82 Z914 82),Z1898,(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3357⟩,⟨⟨Z520,(R Z4154 u51 51),Z520,Z520⟩,(R u123 Z1371 123),Z2345,Z3651⟩,⟨(R Z697 u16 16),(R u98 (R u65 Z1692 65) 98),Z2679,Z3883⟩,⟨Z967,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R u39 Z2020 39),(R Z3015 u124 124)⟩,⟨⟨Z329,(R Z4092 u51 51),Z329,Z329⟩,Z1227,(R u60 Z2231 60),Z3491⟩,⟨Z564,Z1478,Z2381,Z3758⟩,⟨(R u80 Z810 80),Z1782,Z2753,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),Z2064,Z3197⟩,⟨⟨(R u1 Z417 1),Z4121,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,Z2277,Z3559⟩,⟨Z633,(R u32 Z1512 32),(R (R Z2460 u16 16) u64 64),Z3810⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2794,(R Z3934 u51 51)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4039,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1130,Z2114,Z3318⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,(R u82 Z1329 82),Z2331,Z3616⟩,⟨Z658,(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨Z934,Z1905,Z2904,Z3954⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4058,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1184 32),(R u98 Z2163 98),Z3399⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,(R u123 Z1383 123),Z2354,Z3684⟩,⟨Z716,(R u98 Z1730 98),(R Z2699 u124 124),Z3895⟩,⟨(R u82 Z997 82),(R u39 Z1962 39),(R u123 Z2942 123),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z2028,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z340,Z4096,Z340,Z340⟩,Z1236,(R u60 Z2239 60),Z3498⟩,⟨Z618,(R Z1494 u95 95),(R u63 Z2392 63),Z3763⟩,⟨(R u80 Z818 80),(R u34 Z1800 34),Z2762,Z3918⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2077,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4126,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,(R Z2299 u61 61),Z3574⟩,⟨Z639,(R u32 Z1516 32),Z2488,Z3823⟩,⟨(R u82 Z901 82),(R u39 Z1854 39),Z2805,Z3940⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3325⟩,⟨⟨Z504,Z4144,Z504,Z504⟩,Z1337,Z2336,Z3620⟩,⟨Z664,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2624,Z3868⟩,⟨Z949,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨Z302,Z4062,Z302,Z302⟩,(R u32 Z1196 32),(R Z2193 u59 59),Z3428⟩,⟨⟨Z536,Z4166,Z536,Z536⟩,Z1428,Z2359,Z3703⟩,⟨(R Z746 u16 16),(R u98 Z1736 98),Z2719,Z3899⟩,⟨(R u82 Z1009 82),(R u39 Z1980 39),(R u123 Z2954 123),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,Z2053,(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,Z1251,(R u60 Z2243 60),Z3524⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R u63 (R u39 Z2399 39) 63),Z3774⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1813 34),Z2778,Z3923⟩⟩,⟨⟨⟨Z146,(R Z4028 u51 51),Z146,Z146⟩,(R u82 Z1107 82),Z2091,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2311,Z3589⟩,⟨Z648,Z1534,Z2538,Z3830⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),Z2875,Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1158,(R u98 Z2145 98),Z3335⟩,⟨⟨Z515,Z4148,Z515,Z515⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2341,Z3639⟩,⟨Z670,(R u34 (R u1 Z1666 1) 34),Z2647,Z3879⟩,⟨Z961,(R u98 Z1937 98),Z2921,Z3963⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4083,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u32 Z1202 32),(R u123 Z2212 123),Z3460⟩,⟨Z545,Z1447,Z2367,Z3719⟩,⟨(R u80 Z751 80),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨Z1023,Z2011,(R u60 Z2966 60),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u39 Z2017 39),Z3010⟩,⟨⟨(R u39 Z318 39),Z4089,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1215,Z2228,Z3467⟩,⟨Z556,(R (R Z1470 u31 31) u61 61),Z2374,Z3739⟩,⟨(R u80 Z805 80),(R u39 Z1764 39),(R (R Z2748 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1074,(R Z2058 u103 103),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u80 Z388 80),(R Z4118 u51 51),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1267,(R Z2270 u124 124),Z3543⟩,⟨Z630,(R u32 Z1504 32),(R Z2456 u64 64),Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2787,Z3930⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R u82 Z1121 82),Z2103,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4136,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z654,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1900 u103 103),Z2897,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3372⟩,⟨⟨Z522,(R Z4155 u51 51),Z522,Z522⟩,(R u123 Z1376 123),Z2348,Z3668⟩,⟨(R u80 Z700 80),(R u98 (R u65 Z1694 65) 98),Z2680,Z3884⟩,⟨Z970,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,(R u39 Z2021 39),(R Z3017 u124 124)⟩,⟨⟨Z331,Z4093,Z331,Z331⟩,(R Z1229 u96 96),(R u60 Z2233 60),Z3493⟩,⟨Z565,Z1479,(R u63 Z2385 63),Z3759⟩,⟨(R u80 Z812 80),(R Z1794 u103 103),Z2755,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),Z2065,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4123,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2283,Z3560⟩,⟨Z634,(R u32 Z1513 32),(R u80 Z2474 80),Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z2799,Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4040,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1132,Z2115,Z3319⟩,⟨⟨(R Z483 u2 2),(R Z4141 u51 51),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1331 82),Z2332,Z3617⟩,⟨Z659,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R Z940 u51 51),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4059 u51 51),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1187 32),Z2170,Z3417⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,(R u123 Z1387 123),Z2356,Z3686⟩,⟨Z722,(R u98 Z1731 98),Z2700,Z3896⟩,⟨(R u82 Z998 82),(R u39 Z1965 39),Z2948,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4005 u51 51),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,Z2031,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z343,Z4097,Z343,Z343⟩,Z1239,(R u60 Z2240 60),Z3505⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3764⟩,⟨(R u80 Z821 80),(R u34 Z1801 34),Z2767,Z3919⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2083,Z3220⟩,⟨⟨(R u1 Z426 1),(R Z4127 u51 51),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1287,(R Z2300 u61 61),Z3575⟩,⟨Z643,Z1525,(R Z2511 u51 51),Z3826⟩,⟨(R u82 Z902 82),(R u39 Z1855 39),Z2859,Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4044 u51 51),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3327⟩,⟨⟨(R Z510 u66 66),Z4145,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1341,Z2337,Z3632⟩,⟨Z665,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u123 Z2629 123),Z3873⟩,⟨Z950,(R u34 Z1922 34),(R Z2911 u128 128),Z3960⟩⟩,⟨⟨⟨Z305,Z4064,Z305,Z305⟩,(R u32 Z1197 32),(R Z2195 u59 59),Z3439⟩,⟨Z539,(R (R Z1442 u96 96) u124 124),Z2361,Z3704⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨(R u82 Z1011 82),(R (R u39 Z1982 39) u55 55),Z2958,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z2054,(R u60 Z3085 60)⟩,⟨⟨(R Z375 u16 16),Z4114,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1256,Z2250,Z3536⟩,⟨Z624,Z1500,(R u63 Z2401 63),Z3793⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1814 34),Z2779,Z3924⟩⟩,⟨⟨⟨Z159,Z4029,Z159,Z159⟩,(R u82 Z1109 82),Z2094,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1311 u28 28),Z2320,Z3591⟩,⟨Z650,Z1535,Z2539,Z3833⟩,⟨(R u82 Z909 82),Z1872,(R (R Z2880 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4049,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,(R u98 Z2148 98),Z3337⟩,⟨⟨Z517,Z4151,Z517,Z517⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2342,Z3641⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R u60 Z2664 60),Z3880⟩,⟨Z962,(R u98 Z1938 98),Z2922,Z3964⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4084,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1205,(R u123 Z2216 123),Z3462⟩,⟨Z546,Z1453,Z2368,Z3722⟩,⟨(R u80 Z752 80),(R u98 (R Z1745 u66 66) 98),Z2732,Z3905⟩,⟨Z1025,(R u39 Z2013 39),(R u60 Z2968 60),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
