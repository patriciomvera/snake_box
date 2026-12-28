import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2572502 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 1810525) (lf 3391803)) (node (lf 1677910035) (lf 33539064438813) (lf 136905372803241) (lf 3309941)) (node (lf 8117414157133615939732) (lf 127557845983430) (lf 132507124990184) (lf 131954281152576)) (node (lf 129205167055019) (lf 5973385299) (lf 114852675792886373586534460) (lf 129205167055019))) (node (node (lf 2885902347) (lf 16443220149) (lf 6376087639) (lf 3342661)) (node (lf 963853893275631750) (lf 106115557138589) (lf 130307900334251) (lf 3506559)) (node (lf 1482921) (lf 1053955576194228362) (lf 134156727894226) (lf 133055537627226)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 8658034801) (lf 12684992653))) (node (node (lf 94568470126730) (lf 35737953558581) (lf 16242229475) (lf 3391835)) (node (lf 50031738724379) (lf 175930450911288) (lf 139104396091627) (lf 126454307012636)) (node (lf 127005875364007) (lf 1695823) (lf 139104664576213) (lf 138554169589866)) (node (lf 1071953480082866318) (lf 1777753) (lf 3293449) (lf 1071953480082866318))) (node (node (lf 10403111059) (lf 1414162721943142426) (lf 1071984270166999206) (lf 3441003)) (node (lf 981886983818403986) (lf 1468220762757849094) (lf 16175194319) (lf 136351656640566)) (node (lf 32438747504683) (lf 50033618231379) (lf 13872528070710125068344) (lf 32438747504683)) (node (lf 32439284441139) (lf 12765570287405265141786) (lf 3162411) (lf 32439284441139)))) (node (node (node (lf 9799024774) (lf 1089971177462849682) (lf 139103053766869) (lf 3522875)) (node (lf 3691175955) (lf 68723839311917) (lf 1117024664621465768) (lf 3424633)) (node (lf 19193348118) (lf 58829979607051) (lf 132506990739632) (lf 119860592590926)) (node (lf 1053937981860438154) (lf 14832804051) (lf 139104127525053) (lf 1053937981860438154))) (node (node (lf 11476770955) (lf 31339772796951) (lf 778327) (lf 3244363)) (node (lf 119307280507029) (lf 139101174472861) (lf 1071986469458690250) (lf 105563317338136)) (node (lf 30239724216359) (lf 630859) (lf 133605831098546) (lf 1917034)) (node (lf 1433647) (lf 122610110881991) (lf 3187075) (lf 1433647))) (node (node (lf 113811198697607) (lf 66524279136281) (lf 1612345848116297798) (lf 3539291)) (node (lf 6107127819) (lf 106115489988768) (lf 139104127639725) (lf 138548935098396)) (node (lf 1035927981531660455) (lf 131405532717199) (lf 136905641074869) (lf 136355683172466)) (node (lf 132503030849709) (lf 119311441764505) (lf 3408159) (lf 132503030849709))) (node (node (lf 14161240211) (lf 102816351084699) (lf 1071983720075411622) (lf 3342701)) (node (lf 1279072873654468628) (lf 127008023060679) (lf 16040943791) (lf 1523770)) (node (lf 58827831894059) (lf 120410953392339) (lf 16712106216) (lf 58827831894059)) (node (lf 32439284424723) (lf 121510733439179) (lf 3408175) (lf 32439284424723)))) (node (node (node (lf 11208351879) (lf 7852171315) (lf 139103053766813) (lf 3440961)) (node (lf 100615582834835) (lf 106115557187757) (lf 1925227) (lf 3375485)) (node (lf 19193905174) (lf 129206509478091) (lf 1666395641519816786) (lf 138552290541646)) (node (lf 7315234859) (lf 14564368533) (lf 139104060407996) (lf 7315234859))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 14967038159) (lf 3490127)) (node (lf 972865490711134356) (lf 9298010295745849426076) (lf 1071985919098699946) (lf 133051108442136)) (node (lf 56628003266567) (lf 7315628109) (lf 68727597867093) (lf 2064508)) (node (lf 166029410254886) (lf 122609976631447) (lf 3293443) (lf 166029410254886))) (node (node (lf 113261375774854) (lf 66524816023593) (lf 131407277777123) (lf 3342691)) (node (lf 120407060603027) (lf 1745097) (lf 132507057627309) (lf 102266795671606)) (node (lf 3825541159) (lf 1071970524325265550) (lf 1135041812513849524) (lf 3825541159)) (node (lf 132504104607917) (lf 136903762026649) (lf 3522847) (lf 132504104607917))) (node (node (lf 46732801187861) (lf 102816283967642) (lf 66528037642281) (lf 3482023)) (node (lf 88521223348365) (lf 127007486173319) (lf 8855513644349823500462) (lf 136351925076026)) (node (lf 10994736874783114616842) (lf 120410953375891) (lf 2072701) (lf 10994736874783114616842)) (node (lf 11289668611578937106450) (lf 122610245066907) (lf 3522863) (lf 11289668611578937106450)))) (node (node (node (lf 13356032135) (lf 12685058227) (lf 995415378645057692) (lf 3178821)) (node (lf 118209782161559) (lf 139100906021045) (lf 1630362445917274154) (lf 3383707)) (node (lf 12886220956) (lf 120410416439435) (lf 134706483716307) (lf 1785946)) (node (lf 15906218155) (lf 1761367) (lf 1949918) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 12282380454) (lf 194620672491619) (lf 3490135)) (node (lf 118757994471572) (lf 175926223011896) (lf 68726792478765) (lf 105563585773596)) (node (lf 127005338443943) (lf 15906611405) (lf 13724936103172250435636) (lf 138553901154406)) (node (lf 96218744414351) (lf 999917878962176150) (lf 3482023) (lf 96218744414351))) (node (node (lf 82814444134824463330082835) (lf 33539064487963) (lf 131407143526599) (lf 3457383)) (node (lf 120409073868947) (lf 56630687948871) (lf 1135037413930401964) (lf 119858981978166)) (node (lf 15637749927) (lf 647245) (lf 70926621122649) (lf 15637749927)) (node (lf 1080969475564880044) (lf 1794139) (lf 3260709) (lf 1080969475564880044))) (node (node (lf 117108525703317) (lf 35738222026781) (lf 132506789404841) (lf 3424627)) (node (lf 121508719763613) (lf 1035945575462789254) (lf 132507192107241) (lf 119859653066816)) (node (lf 102815948431499) (lf 981902380739747986) (lf 14020102025498824900700) (lf 102815948431499)) (node (lf 102816485367955) (lf 999920078253867162) (lf 3424567) (lf 102816485367955))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 68725718605909) (lf 3440955)) (node (lf 3691192343) (lf 68723570860077) (lf 132506789159081) (lf 3342709)) (node (lf 8117414157133615939724) (lf 1663051) (lf 1085498367919587504) (lf 133053792796736)) (node (lf 129204361715851) (lf 7852433491) (lf 139104664527069) (lf 129204361715851))) (node (node (lf 5033385995) (lf 1098981675319574676) (lf 6376087631) (lf 3211591)) (node (lf 963870385950048390) (lf 139101174472885) (lf 130307900137643) (lf 3539327)) (node (lf 1482925) (lf 1053962173263995018) (lf 134156727894194) (lf 136354072559706)) (node (lf 15906349229) (lf 122610110882003) (lf 8658034753) (lf 15906349229))) (node (node (lf 112160656171146) (lf 35737953558569) (lf 16242262243) (lf 3440987)) (node (lf 3959644179) (lf 106115557105825) (lf 132507057873101) (lf 128653330300956)) (node (lf 127005338427527) (lf 1504253957890457670) (lf 139104664576181) (lf 133057014022256)) (node (lf 1071953480082833550) (lf 66526426882073) (lf 3490067) (lf 1071953480082833550))) (node (node (lf 12013723795) (lf 103916399648939) (lf 8781695141208057757862) (lf 3457387)) (node (lf 981886983818403978) (lf 118211393167559) (lf 16175194287) (lf 105565599039546)) (node (lf 58827026571307) (lf 63228026216531) (lf 13872528070709319761976) (lf 58827026571307)) (node (lf 63225610018867) (lf 122610379350227) (lf 3309867) (lf 63225610018867)))) (node (node (node (lf 1105927) (lf 1089973376486105234) (lf 121510733455517) (lf 3277117)) (node (lf 3691175943) (lf 68723839311901) (lf 1080992019110232232) (lf 3449251)) (node (lf 157236471218198) (lf 12175256455500821782538) (lf 1990771) (lf 1687630)) (node (lf 1053944578930204810) (lf 16443416787) (lf 139104597410012) (lf 1053944578930204810))) (node (node (lf 13624254603) (lf 31339772698647) (lf 778319) (lf 3342667)) (node (lf 119307817394327) (lf 139100905971869) (lf 1071986469458690218) (lf 117657945423896)) (node (lf 56628003282983) (lf 6241755211) (lf 2007157) (lf 1966192)) (node (lf 166029410254886) (lf 122610110881943) (lf 3195139) (lf 166029410254886))) (node (node (lf 95667109314694) (lf 35737953542169) (lf 1612345848116297766) (lf 3318163)) (node (lf 6107389979) (lf 12953452704) (lf 130307900154029) (lf 105564793733166)) (node (lf 1035923583082487942) (lf 122609439662223) (lf 139104664330421) (lf 138554706460786)) (node (lf 106114751783081) (lf 136903762043081) (lf 3440927) (lf 106114751783081))) (node (node (lf 14161436819) (lf 103366643826858) (lf 1908841) (lf 3285391)) (node (lf 88521223397525) (lf 118210990497927) (lf 16040911055) (lf 126456320278586)) (node (lf 58827026554891) (lf 133605092925651) (lf 16712106200) (lf 58827026554891)) (node (lf 63225878470707) (lf 121510733439131) (lf 3440943) (lf 63225878470707)))) (node (node (node (lf 13355835527) (lf 4094107701) (lf 139103053717661) (lf 3506497)) (node (lf 118207768879251) (lf 106115557187741) (lf 58830516477995) (lf 3391869)) (node (lf 157236471218198) (lf 129207314784459) (lf 1666395641519816754) (lf 119861129461846)) (node (lf 11879686315) (lf 16443482325) (lf 1056863) (lf 11879686315))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 122610177982670) (lf 3408215)) (node (lf 972865490711134356) (lf 9298023808193998979228) (lf 1941613) (lf 136349643374616)) (node (lf 10846928735012546469894) (lf 14832738507) (lf 68727597867061) (lf 128658296356966)) (node (lf 97318524510375) (lf 118211661586583) (lf 3350935) (lf 97318524510375))) (node (node (lf 1812127763) (lf 66524816023577) (lf 128108608643271) (lf 3359079)) (node (lf 102814874558603) (lf 1745101) (lf 139104127393965) (lf 105565330604086)) (node (lf 7046766631) (lf 1071978770998050958) (lf 1135043461982617780) (lf 7046766631)) (node (lf 132504104607913) (lf 136903761928345) (lf 3178789) (lf 132504104607913))) (node (node (lf 86321931657363) (lf 1548349) (lf 1621361844068098088) (lf 3539313)) (node (lf 103914654638229) (lf 127008023044231) (lf 1974385) (lf 138550948364346)) (node (lf 102816082665643) (lf 133605092909203) (lf 70926889492541) (lf 102816082665643)) (node (lf 102816619602099) (lf 122610245001371) (lf 3277107) (lf 102816619602099)))) (node (node (node (lf 891803995751956615) (lf 12148170901) (lf 1135028616763703452) (lf 3195205)) (node (lf 118209782145171) (lf 103916399599773) (lf 1630361895557480490) (lf 3408255)) (node (lf 12886220952) (lf 129206509461643) (lf 134706483716275) (lf 126458467762266)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 8658067577) (lf 12685025453))) (node (node (lf 95118293049483) (lf 12282380438) (lf 194621209362531) (lf 3539287)) (node (lf 1269787) (lf 1441222253865304120) (lf 68727060930637) (lf 113260167282716)) (node (lf 100616656707719) (lf 14832738445) (lf 139104933028083) (lf 131957099724906)) (node (lf 131403384971431) (lf 972895731106496662) (lf 3514795) (lf 131403384971431))) (node (node (lf 10134659219) (lf 1414163272303001642) (lf 131407143526567) (lf 3539303)) (node (lf 120409073868939) (lf 47834057990151) (lf 1135039063399170220) (lf 1490998)) (node (lf 15637815465) (lf 925775) (lf 70926621024345) (lf 15637815465)) (node (lf 1080969475564880040) (lf 12765570287955625001034) (lf 3309861) (lf 1080969475564880040))) (node (node (lf 954862087250813074) (lf 68723839311931) (lf 136904835915977) (lf 3473779)) (node (lf 121508719730837) (lf 14564270279) (lf 132507192107185) (lf 1572928)) (node (lf 129205167038635) (lf 1089988771796639890) (lf 14020102025498824900668) (lf 129205167038635)) (node (lf 133603213615283) (lf 999920078253801626) (lf 3506487) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 837769598330101906) (lf 68725718605901) (lf 3473723)) (node (lf 5838675991) (lf 68723570860061) (lf 136904835670185) (lf 3252619)) (node (lf 8117414155484147122316) (lf 58829174317131) (lf 132507124990128) (lf 136352327729216)) (node (lf 129205167022219) (lf 6241853525) (lf 139104664527037) (lf 129205167022219))) (node (node (lf 5033517067) (lf 1499191) (lf 778331) (lf 3342663)) (node (lf 1253401) (lf 106115557073053) (lf 131407411962027) (lf 100065759117336)) (node (lf 12081004712) (lf 1053962173398212746) (lf 134156727763122) (lf 138553095848026)) (node (lf 15906218125) (lf 119311441748167) (lf 8657969217) (lf 15906218125))) (node (node (lf 112161729912970) (lf 35737953558553) (lf 1892455) (lf 3473755)) (node (lf 6107127827) (lf 12953551024) (lf 132507057873069) (lf 131951865233436)) (node (lf 127005875298439) (lf 131405532717255) (lf 139104933028053) (lf 136355548954736)) (node (lf 1071952929991475342) (lf 1549304248486494232) (lf 3391773) (lf 1071952929991475342))) (node (node (lf 14161207443) (lf 103916399648923) (lf 1044962122311188646) (lf 3539307)) (node (lf 981886983751221386) (lf 127007486189767) (lf 16040943847) (lf 113262180548666)) (node (lf 58827831877675) (lf 50033618214931) (lf 136905641238745) (lf 58827831877675)) (node (lf 32439150206995) (lf 122610379350219) (lf 3326251) (lf 32439150206995)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 139103053766861) (lf 3350935)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 1117020816129196200) (lf 3187075)) (node (lf 157236471218198) (lf 12175328513094859710474) (lf 64329148555315) (lf 131955220676686)) (node (lf 1417261) (lf 14832836821) (lf 139104597409980) (lf 1417261))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 14967070935) (lf 3440975)) (node (lf 119307817394325) (lf 139100905906333) (lf 1071986469458493610) (lf 1245208)) (node (lf 30239724199943) (lf 7315497035) (lf 68727597867123) (lf 1982578)) (node (lf 20267261994) (lf 119311441649815) (lf 3227907) (lf 20267261994))) (node (node (lf 113259295359110) (lf 66524816023605) (lf 1612345848116068390) (lf 3514795)) (node (lf 50031738707987) (lf 21743960140) (lf 139104396091597) (lf 1425454)) (node (lf 1035927981128999046) (lf 1071978770998051014) (lf 1135043461982863540) (lf 138555109113976)) (node (lf 132503030849705) (lf 119311441666201) (lf 3473695) (lf 132503030849705))) (node (node (lf 46732801122323) (lf 103366643826842) (lf 66528037642343) (lf 3375473)) (node (lf 121506840682651) (lf 127008023109831) (lf 16040911023) (lf 128655343566906)) (node (lf 58827831861259) (lf 133605361361107) (lf 16712007896) (lf 58827831861259)) (node (lf 63225610002451) (lf 121510733373595) (lf 3457327) (lf 63225610002451)))) (node (node (node (lf 11208417415) (lf 7852204085) (lf 139103053652125) (lf 3522881)) (node (lf 100615582834823) (lf 139101174472891) (lf 1630362445917470794) (lf 3416479)) (node (lf 106113677893785) (lf 120410282221707) (lf 1666395641519685682) (lf 1753174)) (node (lf 12684992683) (lf 14832803989) (lf 25636634718) (lf 12684992683))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1859683) (lf 3424599)) (node (lf 118757524684948) (lf 1581121) (lf 68727060930667) (lf 100066027552796)) (node (lf 100617059377319) (lf 15906480331) (lf 66528305913909) (lf 131956831289446)) (node (lf 97318524510351) (lf 122609976533143) (lf 3416479) (lf 97318524510351))) (node (node (lf 3422740499) (lf 1531963) (lf 128108608643239) (lf 3408231)) (node (lf 120407060603019) (lf 14228750536) (lf 1135039063399415980) (lf 113261912113206)) (node (lf 7046897705) (lf 1071978770998018190) (lf 2039929) (lf 7046897705)) (node (lf 864788446912544936) (lf 977398781112287384) (lf 3195173) (lf 864788446912544936))) (node (node (lf 99516339626131) (lf 35738222026805) (lf 136905372803303) (lf 3359091)) (node (lf 103914654638221) (lf 963883583378350214) (lf 8657969261) (lf 113262583201856)) (node (lf 96218878664843) (lf 133605361344659) (lf 68727329366109) (lf 96218878664843)) (node (lf 100617462112403) (lf 120410684874907) (lf 3391797) (lf 100617462112403)))) (node (node (node (lf 145138219417606) (lf 16443154611) (lf 1135028616763637916) (lf 3227973)) (node (lf 118209782145159) (lf 139100906021037) (lf 131407546245323) (lf 3441023)) (node (lf 160532187676712) (lf 129207314768011) (lf 134706483585203) (lf 128657491050586)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 8658067569) (lf 11879686285))) (node (node (lf 112710479093899) (lf 12282282134) (lf 133606435250403) (lf 3211609)) (node (lf 3959660571) (lf 1441222253865304120) (lf 68727060930605) (lf 119857237147676)) (node (lf 127005875314855) (lf 15906480269) (lf 136905641320661) (lf 133056611369066)) (node (lf 792729753094504590) (lf 999917878962077846) (lf 3547567) (lf 792729753094504590))) (node (node (lf 10403094675) (lf 1414163272303001626) (lf 127008828350631) (lf 3211625)) (node (lf 837755303000948874) (lf 56630151012359) (lf 16175194347) (lf 128655075131446)) (node (lf 127555161366694) (lf 925773) (lf 13872528070710125199448) (lf 127555161366694)) (node (lf 1080969475564863656) (lf 12765570287955625000986) (lf 3326245) (lf 1080969475564863656))) (node (node (lf 954862087519248530) (lf 33539064504349) (lf 136904835915945) (lf 3506547)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 132507192074417) (lf 126456722931776)) (node (lf 129204227498123) (lf 1089990970819895442) (lf 14020102025498824769596) (lf 129204227498123)) (node (lf 102816619585683) (lf 990912328639266970) (lf 3522871) (lf 102816619585683))))) (node (node (node (node (lf 1204363) (lf 1089973376620331187) (lf 68725718605853) (lf 3506491)) (node (lf 47832447000599) (lf 68723839311925) (lf 1117024664621465800) (lf 3375481)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 132507124957360) (lf 138551351017536)) (node (lf 837765199746654346) (lf 14564368595) (lf 139104664395965) (lf 837765199746654346))) (node (node (lf 10403029131) (lf 31339772796967) (lf 6376054863) (lf 3195211)) (node (lf 88520954929301) (lf 139101174472877) (lf 131407411765419) (lf 102264782405656)) (node (lf 1368103) (lf 1679437) (lf 1099011914909499570) (lf 1884262)) (node (lf 8707709976289488486540) (lf 119311441748119) (lf 3162371) (lf 8707709976289488486540))) (node (node (lf 113811198697611) (lf 66524816023607) (lf 56631493189671) (lf 3490139)) (node (lf 3959644171) (lf 12953551008) (lf 139104127639757) (lf 133051376877596)) (node (lf 819750800968704134) (lf 122609439694991) (lf 139104933028021) (lf 138554572243056)) (node (lf 106114751783085) (lf 136903762043093) (lf 3359007) (lf 106114751783085))) (node (node (lf 12013756563) (lf 103916399583387) (lf 1071984270166769830) (lf 3178861)) (node (lf 1286173) (lf 113812943986823) (lf 16040943823) (lf 119859250413626)) (node (lf 32438747488267) (lf 63228026183699) (lf 136905574121688) (lf 32438747488267)) (node (lf 63225475784723) (lf 122610379350171) (lf 3359023) (lf 63225475784723)))) (node (node (node (lf 10134610055) (lf 3825639475) (lf 121510733389981) (lf 3375425)) (node (lf 5838921751) (lf 106115557187765) (lf 1117024664621220008) (lf 3219847)) (node (lf 19193905178) (lf 120410416455883) (lf 64329148424243) (lf 136353267253326)) (node (lf 4094009387) (lf 16443449557) (lf 139104597278908) (lf 4094009387))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 14967070927) (lf 3457359)) (node (lf 87971199107220) (lf 9298023808194401697964) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 56628540203047) (lf 893005) (lf 68727329415253) (lf 2031736)) (node (lf 20267261990) (lf 122609976631495) (lf 3260675) (lf 20267261990))) (node (node (lf 113261375774858) (lf 35737953443865) (lf 1612345298024710182) (lf 3162467)) (node (lf 102814874558611) (lf 1679561) (lf 139104396091565) (lf 136351119769646)) (node (lf 1384489) (lf 999912930287337614) (lf 1117027414004367540) (lf 1384489)) (node (lf 132504104607919) (lf 136903762043033) (lf 3490079) (lf 132504104607919))) (node (node (lf 46731190542357) (lf 103366643761306) (lf 62129454243881) (lf 3457393)) (node (lf 121508719730843) (lf 118211393151111) (lf 16040714415) (lf 131953878499386)) (node (lf 10994520702001000833034) (lf 133605361377491) (lf 136905574121688) (lf 10994520702001000833034)) (node (lf 63225878437907) (lf 122610245066955) (lf 3506479) (lf 63225878437907)))) (node (node (node (lf 13355901063) (lf 93091568025198314593337364) (lf 1135028616763703500) (lf 3547567)) (node (lf 118207768879239) (lf 103916399665309) (lf 1630362445917470762) (lf 3359103)) (node (lf 10805805208) (lf 129207314800843) (lf 1666395090623021106) (lf 131955757547606)) (node (lf 11611234445) (lf 16443416725) (lf 1958111) (lf 11611234445))) (node (node (lf 13624500363) (lf 100617260679318) (lf 63229100089443) (lf 3473751)) (node (lf 118757994471574) (lf 70922862567481) (lf 62129722712109) (lf 102265050841116)) (node (lf 96218610196615) (lf 13758980237) (lf 13724936101522781667380) (lf 136354877866086)) (node (lf 97318524477583) (lf 999917878962176198) (lf 3449251) (lf 97318524477583))) (node (node (lf 3422773267) (lf 33539064487979) (lf 128108608413863) (lf 3424615)) (node (lf 120409073885339) (lf 1630279) (lf 1080994218401956012) (lf 117659958689846)) (node (lf 11879653543) (lf 8781650092016033906830) (lf 70926621122665) (lf 11879653543)) (node (lf 1080961229026328744) (lf 1117012018828214424) (lf 3227941) (lf 1080961229026328744))) (node (node (lf 99516339658901) (lf 35738222026797) (lf 132506789404873) (lf 3391859)) (node (lf 121506840682637) (lf 1035941177416278150) (lf 1657395039200706664) (lf 117660629778496)) (node (lf 129204361732267) (lf 1089990970954121427) (lf 68726792364093) (lf 129204361732267)) (node (lf 133602945179827) (lf 999920078253867210) (lf 3359031) (lf 133602945179827)))) (node (node (node (lf 1138699) (lf 12685058197) (lf 1826911) (lf 3293509)) (node (lf 819738705199775878) (lf 139100906021021) (lf 130307900334283) (lf 3473791)) (node (lf 1417385) (lf 981897982156300426) (lf 133605898215603) (lf 131956025983066)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 8658067521) (lf 15906250925))) (node (node (lf 112711552966797) (lf 100617260679318) (lf 15705358563) (lf 3359067)) (node (lf 6107144219) (lf 175930450911292) (lf 13429788193594314162220) (lf 1277980)) (node (lf 100617059360903) (lf 1062970472097464460) (lf 136905641320629) (lf 136355146301546)) (node (lf 1071953480082866342) (lf 999917328870719638) (lf 3383707) (lf 1071953480082866342))) (node (node (lf 12013707411) (lf 1414163272302936090) (lf 1071984270166999238) (lf 3391851)) (node (lf 981870491076804746) (lf 56630687883271) (lf 16175194343) (lf 131953610063926)) (node (lf 1400875) (lf 1728595) (lf 13872528070710125199416) (lf 1400875)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3211559) (lf 1466419))) (node (node (lf 1237015) (lf 68723570860085) (lf 136905372803273) (lf 3539315)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 132507057856689) (lf 128655746220096)) (node (lf 102816082649227) (lf 1744981) (lf 14020102025498287898684) (lf 102816082649227)) (node (lf 133603213631667) (lf 999919527894007962) (lf 3359035) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x171a3a7c36f076d 0x1d4e30787518d32 0x1a2c2f54755821a 0xd4a3acc6570eaf) (w 0x11b4397475b805e 0x1a64307475d8e4e 0x1d863a982be8ebf 0x12a3b1c0cb0219)) (q (w 0x16f430a4765805e 0xb042dd86128c2b 0x2ec13646138b9e 0x1a2634586888ecf) (w 0x1846160855f0c22 0x1ba23b4c00f06a9 0x10f422f476b8196 0x1dbe0d686cc8edb))) (q (q (w 0x179a3b8c3cd05a9 0x11b42ae47738d32 0x16fc34b85948eeb 0x1de634c86868eef) (w 0x17fa3bdc6990d2d 0x16e432c45ff8d32 0x1a1a3bec44f0cb3 0x1dd42ca877b8ef6)) (q (w 0x1dfe3af85e68eeb 0x9aa3bcc7790bed 0xb5c1a647818302 0x1e16176834c8f07) (w 0xb523c3c159091d 0x16f42e84789867e 0x1e360c081c48f17 0x9ba3c7c12f0355)))) (q (q (q (w 0x6b405d879182be 0x171c2f3810f0f27 0x7fc11d45e78b7e 0x25409f823c8f2b) (w 0x1e663b9866c8f2f 0x9ba3cdc01106a9 0x7fc135479d8176 0x1e8635085948f3f)) (q (w 0x17442ca85bd0d45 0x17b433885cc8ba3 0x1e9603f823a8f47 0x43a3d3c0970779) (w 0x109438c47a98196 0x1eb60b481ac8f57 0x8b23d7c2030011 0x9ec15d422d848e))) (q (q (w 0x14cc13f857a8f63 0xba40a5427f8b36 0xc425645338032 0x17ac0d747b38382) (w 0x1ede08a86fa8f6b 0x15b23dcc4c10a01 0x14ec29247bb879e 0x1efe26084a88f7b)) (q (w 0x1d4e15f87530221 0x1a423e0c47f0acd 0x19c431745bf8b7e 0x1f160e982ca8f87) (w 0x17e2318c64d0c61 0x16fc2e345b78b6e 0x34406a80088b7f 0x171e34c863e81a3))))) (q (q (q (q (w 0x180231fc5bb0c0d 0x1f262e487c78d2a 0x1cc231fc63f0c8d 0x1cc23e5c6e9053e) (w 0x34c00447cd8b3e 0x171c34847cf819e 0xb342d986208fa3 0x1a742ca47d38bba)) (q (w 0x103418783fa8d3b 0xf261e487708fab 0x17b23b8c141037d 0x1c07047d78b72) (w 0x13bc36540e181c6 0x1a642fb40e38dea 0x1b2e3bc82308bef 0x186a2fbc5f70c1d))) (q (q (w 0x18f6166863d0d1e 0x18d23bcc5bb0bf5 0x1f662e586358d16 0x16dc2e547db873e) (w 0x173c3bc82328fbb 0x17b4338869e8ef3 0x1f860d787df8b2a 0x6bc2f8c5bd0be1)) (q (w 0xb223f2c63b0fc7 0x1fa615387e7838e 0xb523f5c141047d 0x1a5434947ed881a) (w 0x1fc62dd85ce8fdf 0x4923f9c3cf0ad5 0x91c39747f582b2 0x4923fbc6db0df6)))) (q (q (q (w 0x71c09247f98396 0x42e3ed810a8ff7 0x173c0d785bb0bdd 0x4742d985dc8b77) (w 0x177601681c48b67 0x1fea3fec53b0ad5 0x64c13547fb8396 0x1fd23ffc291058a)) (q (w 0x1fd62b5856d0a7e 0x9aa400c29504d9 0x22401c26d0066 0x201e366880582fe) (w 0x12b2404c181037d 0x13bc2cc480b8302 0x203e0e782c4901b 0x12aa408c53b0a45))) (q (q (w 0x1a543204813887a 0x167c2cd8704902b 0x20663c58108902f 0x1c1240dc53b0acd) (w 0x173240ec5a10b4a 0x166c397481f8f86 0x208e2d0872e9043 0x1cba412c4cd0a09)) (q (w 0x119a413c6fb0b46 0x18da414c13908f2 0x1d5c2fc482b8cb2 0x1d5e0e882c88bf3) (w 0x3ec03e482d854e 0x44207dc21f072a 0x87e2f685b90b9a 0x4422f6c2190471)))))) (q (q (q (q (q (w 0x38401c47db8fb6 0x18b6345862c81c3 0x20be0a085ed0ff5 0x1b22418c31907ed) (w 0x1a5a364c27b04f2 0x1a5e2ca82bf0ebe 0x184c088475f8516 0x5fc2ee826e8c27)) (q (w 0x10a438a45dd8b2e 0x20d621b87289067 0x86c03e48378e5a 0x1afc05f87189073) (w 0x87e10f81ae9077 0x20f609a81cb0385 0x173c350c64d0d41 0x20fe2e881108b9f))) (q (q (w 0x9aa420c8230e55 0x8ea421c28f03e6 0x141a422c09103fa 0x16e4337484785fe) (w 0x1cc420387188b73 0x68c256466f8d7e 0x11ac2834849832a 0x21360b4825e9097)) (q (w 0x1e6427b484f850a 0x214634586788f33 0x19d2429c0d7022d 0xbbc1aa46758d32) (w 0x215e1b482d490ab 0xd5242cc6870ac5 0x17e40d8485b802e 0x9c40ca81888bf3)))) (q (q (q (w 0x1a342d3485d84da 0x47400085d310bf 0x218e0b1816b10c3 0x1952432c6950ced) (w 0x422433c6770d2a 0x4260d885ef0fe2 0x19dc2da85e9035d 0x21ae016804a90d3)) (q (w 0xafa436c60f057d 0x8da437c1ad0efe 0x169c000487183be 0x64c0c545a78b52) (w 0x21ce34a85e88b53 0x9ec15f48758c02 0x91412386b290ef 0x1bc40b486ce8d67))) (q (q (w 0x1e4613987908d9f 0x15f22dec5bd0c11 0x4bc22746098a5a 0x21ee2ff869090f3) (w 0x12c243ec2710dd1 0x12aa43fc033006a 0xc5c1ab48818966 0x22161ad872a9107)) (q (w 0x221e01780310961 0x2162444c2470581 0x11b42b1485988da 0x223626084aa9117) (w 0xc5c447c42b0e15 0x14ac2c548918f56 0x22561c984189127 0x225e29582730b1d))))) (q (q (q (q (w 0x1fb244cc4c10b15 0x226e1fb87ed8812 0x1b343ccc7990359 0x17dc117489d8b26) (w 0x227e10e858e8bef 0x224a450c8730ced 0x163a449c5110966 0x198a451c4010a56)) (q (w 0x229e30288a58ce2 0x22a62c882210b15 0x22ae0ca819b0381 0x972456c1570381) (w 0x5a424c48af83d6 0x22ce453825e9163 0x1a5432f48b58932 0x22e6295858c916f))) (q (q (w 0x229e12f88a7092d 0x198245dc38b06f5 0x125433cc6790d16 0x11dc28048bd8a22) (w 0x197e439865e917f 0x230624d8873835a 0x6b2461c3930b21 0x19dc2dac5b50bd2)) (q (w 0x231614a858e8cef 0x15fa445c5931115 0x92438248c7896a 0x232e1b783fe9193) (w 0x1e12345c68b0cad 0xe3416a478589d6 0x4400c834e919b 0x14140ad848c919f)))) (q (q (q (w 0x13842cc48d18a02 0x235617783be91a7 0x166246bc2fb05a9 0x16d430048d9883e) (w 0x18062c587068b6b 0x76246dc33307f1 0x1ed20ecc1db023e 0x77c13841db8d16)) (q (w 0x224e44984948f6b 0x71246ec15b0ad9 0x229424c48df8306 0x238e007834e91c3) (w 0x1862472c7d70359 0x217e166800110be 0x239e27684e9087d 0x7860f081e910c1))) (q (q (w 0x7a62c382210aa5 0x1c7a474c169114d 0x7fc11f48eb86b6 0x23be235856891db) (w 0x9ba478c1ff04e1 0x1f4c08e48f38522 0x5a42da825e8fa7 0x23de1c7858a91eb)) (q (w 0x23e638b84270e19 0xaca2fcc5f90465 0xbd247dc5870442 0xb4c20e48fd85f6) (w 0xc4c1fd441b8836 0xf243d3441d881a 0x23fe1c985208f4f 0x204a480c3170699))))))) (q (q (q (q (q (q (w 0x236c1ff481389ca 0x10a4042810c91b7 0x24160ff85289207 0x1722483c1f50475) (w 0x1f2408749098d2a 0x1dec2b0490b84ba 0x205434d477b8b2a 0x243e2ca83db121b)) (q (w 0x240c488c7c904bd 0xd41904913817a 0x44248ac3f907ee 0x153a3eec22f0fba) (w 0x136248bc21d0a3a 0x74c28149198672 0x247625a84949237 0xb1a48fc4750a0d))) (q (q (w 0x24243204921822a 0x32c1ef87630c83 0xd941b0885e9213 0xc1c05f83de86c3) (w 0x14040cf891886cb 0x19b427b49238a0e 0x19c432246998d32 0x88413546638cc6)) (q (w 0x2f40864925843a 0x13bc45681c4924f 0x16542e7810e915b 0x1444326867c8b9f) (w 0x131c25449298c8e 0x24b60ff85229257 0x24be1ce87d90221 0x24c621882f906a1)))) (q (q (q (w 0x23c2499c5d10219 0x11e42304935830a 0x18841664937827a 0x24e60ab814a8c43) (w 0x16521a8c59706a1 0x1a4c34a869b8d36 0x165435086388d27 0x17443b146a1873e)) (q (w 0x24f609d823c9277 0x15e249fc2931241 0xaa449049418d26 0x251627385989287) (w 0x1a8231cc64d0c71 0x6143d746a1811e 0x194e34c8652928f 0x98434cc5bd0d45))) (q (q (w 0x18bc1a149498b2a 0x17f2317c69f0ce2 0x8bc35185fd8c2e 0x21c12486178b2a) (w 0xedc00b83b88ce3 0xd4c009834c9297 0x253629e856a8027 0xb12317c62f0b29)) (q (w 0x17f4119494f83a6 0x254e1e0856c92a3 0x25564a582f7076d 0xbe61a6801305f1) (w 0x52a498c5971261 0x8e411d8957802a 0x1a7e34f859492b3 0x8e411d812112ad))))) (q (q (q (q (w 0x256e047810c92af 0xb34327868d0c31 0x257623684488c33 0x16624afc3870ad5) (w 0x11f42b6496189ca 0x14fc0fb852292c7 0x187630e82cc92cb 0x117c230801905e9)) (q (w 0x259e178846885eb 0x1e1e22f878708d1 0x162a4b4c4750acd 0x32c130496b8a76) (w 0x139c18882f892db 0x25be0ac848a85f3 0x25c629f81f70a49 0xf7a4b9c96f0479))) (q (q (w 0x187c16649758196 0x14a410e85528c3f 0x54c23949778a42 0x16620a9c449089e) (w 0x1934323497989ba 0x25ee06d83fe8c8f 0x15aa34cc6990b29 0x1374468497d871a)) (q (w 0x12a401b831e92ff 0x1a6412e49818956 0x18b631686568d33 0x195e16b807f0775) (w 0xf724c1c2730589 0x304486c595121a 0x98c0ca8186930b 0x262623a8500930f)))) (q (q (q (w 0x8e24c5c2450581 0x20e24c6c23b002a 0x10bc3ea483980be 0x232e21688ca8fab) (w 0x7a23c2c4310f09 0x169439541e98726 0x20c62178830931f 0x1d8a46ac43111a9)) (q (w 0x25449e4763884a 0x26462cf875e927b 0x22d8c5b10001 0x16b400045ab8b56) (w 0x62d780008b5b 0x47202cc5c300b1 0x175408e45af8ba6 0x174e2eb811c8b87))) (q (q (w 0x4722eac5d90239 0x17d410b411d8bb6 0xb3630d82cc842f 0x17122cac6a30b29) (w 0x1a5410b45c58d2a 0x1663268058842f 0x17822ebc68d0c9d 0x1a3c31345d98d1a)) (q (w 0x16ae34785aa8bb7 0xb322e1c68f0b85 0x1a142d642cd8d1e 0x174e34285d28b5b) (w 0x22f0c6850c39 0x19ac2ea40018cd6 0x170632585c08bab 0x187a2d8c64b0b61)))))) (q (q (q (q (q (w 0x18342f245f58c96 0x18361c589168bcb 0x256a30dc59f0f61 0x1094484461d8852) (w 0x189e21486a08c3f 0xafa325c82b0891 0x1f1c12e464d8c2a 0x19ae2dc84f68c9f)) (q (w 0x14841bc806b0a45 0x1a3613c82bc8d0b 0x243a347c8150d35 0xce42824695860e) (w 0x1a8e01981888d43 0x9b43d8c03301bd 0x24263bb860e9057 0x243e3d087f10f51))) (q (q (w 0xc541fd4917884a 0x264e05e825c92b7 0x17224cac0850221 0x2fc30e464f8c9e) (w 0x266626688d0932f 0x14a247fc38911fd 0x1f724cdc5230716 0x207c087499d811e)) (q (w 0x137c2cc481f8686 0x26862758598933f 0x1404283819f09b1 0x163c0d184d69347) (w 0x269e14485b2934b 0x3042bf87d107bd 0xd924d4c285080e 0x1941bc49ab880e)))) (q (q (q (w 0x26be48482c0935b 0x77c4d8c35f0a49 0x26d605f89029367 0x16424dbc4751245) (w 0x23c30949b9852a 0x26f60ab82389377 0x15e24dfc373077d 0x242415e45bf8b7e)) (q (w 0x270626285049213 0x136a4e1c0bf0b9d 0x224e2c4b10332 0x77c3d249c78022) (w 0x272e29585109393 0x18da4e6c8650a21 0x10dc1cd8495114a 0x18de1b1830705b2))) (q (q (w 0x12f625e84bb0fa5 0xb2c163819b03ad 0x274613982c6939f 0x274e0e882910591) (w 0xfea4d2c9a50b15 0x15142c549d58176 0x2766262850293af 0x276e05f840707b9)) (q (w 0x153a4eec2210b21 0x214432149df8442 0xf6e49483da93c3 0x24a62c589df0b21) (w 0x277e209841505a9 0x278e282819b0b21 0x23da334c5b30cd1 0x279649488f7871a))))) (q (q (q (q (w 0xef41db806506f9 0x137c23b845e93cf 0xba422f49e985d2 0x27b617e850093d7) (w 0x12a23b6c4e50ed9 0x27c627289ef887a 0x8562b182150a6d 0x14de2a0836b0a41)) (q (w 0x10ea10ac2150ab9 0x150c291455d8c32 0x186609e823c8ac7 0x12a24f9c3350641) (w 0x1ee24fac4c30626 0xcac24a47b989ba 0xba41db43318662 0x36c18e83fc93ef))) (q (q (w 0x27ee41c80b493f3 0x27f623482fd08c1 0x4424ffc29504dd 0x255c2a94a01811e) (w 0x27bc199898092af 0x8641044a03887a 0xb52502c27104de 0x27b41db4a0785d6)) (q (w 0x282e17f87b89413 0x282626e84c11412 0x9ba506c5190b19 0x28460c28a0f81a6) (w 0xdea506ca0d1301 0x1a5a509c3fb00d2 0x12cc27b4a1584f6 0x9b40c986a2942f)))) (q (q (q (w 0x286e0bd826e9433 0x11dc4d14a1d8522 0x24a24d1c2cf09be 0xc841fd4929899a) (w 0xdec0038069143f 0x7fc11c4a21922a 0x2e402d807c9447 0x102c16a4a25816e)) (q (w 0x640a3440b881e 0x28a6266858a944f 0xfec1af83031125 0x289c22f489387f2) (w 0x137c4db4a2788c2 0x28ae26184a8936f 0xb52516c47f05a9 0x61a1e3c3cb078e))) (q (q (w 0x11ec4f54a2f8066 0x117c17d82f493d7 0xf4c1e882d485eb 0x28ce23f856c9463) (w 0xfda51ac08f107d 0x21242c84a139426 0x151c2b44a378992 0x24ae189892a9473)) (q (w 0x28ee264829d0b21 0x28f62a382990b1d 0x131c2c88267095d 0x82251fc313083a) (w 0x2906135826f00ce 0x24ae4958597147d 0x5ba51fc4e50881 0x14422ecc5af0bb2)))))))) (q (q (q (q (q (q (q (w 0x8fa521c69d10a2 0x7cc1364a4583fa 0x8842a84a47852e 0x132415685909493) (w 0x2936240856c9497 0x117a527c5470249 0x14fc2b54a518752 0x29564b18a2694a7)) (q (w 0x25aa1bac3750a51 0x68c2c74a578fda 0x296e041810c94b3 0x297619c833507ed) (w 0xf1a52fc40d12d5 0x29761b7842d14ba 0x1492530c1ff04d9 0x297a531c53f03f6))) (q (q (w 0xaf252ec3c714ba 0x133c2c64a5f850e 0xb54266896a94cb 0x29a61b687ed14cf) (w 0x2562535c2910589 0xc0c3c14a6d83fe 0x29be0ad848a8f07 0x29c627582ed08bd)) (q (w 0x61a539c31105a9 0x15242b54a758332 0xbbc3b483bc8a93 0x29de2a2856a8ed3) (w 0x29e624084750295 0x163253dc54505a9 0x275c16a4a7d8992 0x1d6c25849d78fda)))) (q (q (q (w 0x28aa3adc4e70636 0x188a515c4e70622 0xa8c0924a7f859a 0x1062541c2a71503) (w 0xa541354a8585a2 0x2a260088146950f 0x2a2e2b4846b09ed 0xee2546c3331199)) (q (w 0x1482547c3730136 0xbe2548c36b0a7a 0x11d42b642f9859e 0x282c47b82d49527) (w 0x23c3b14a958982 0x2a6610c8204952f 0x246a54dc1d10a09 0x17cc0f84a9d88f2))) (q (q (w 0x17ce2fa868083e3 0x17d622f82ff0f0d 0x1452340c6390cf9 0xb4c4944a9f8a56) (w 0x2a8621789a09253 0x15a2551c157028d 0x25ce2b583a712e6 0xe72552c2d309ad)) (q (w 0x1ebc1364aa786c6 0x2141b1892e9553 0x21663bb8858925f 0x8e2555c63f04bd) (w 0x151c2b54aad83be 0x2ac627f82c4955f 0x163a30fc0830c3d 0x150c2c64ab38a86))))) (q (q (q (q (w 0x18ce4e68632956b 0x14024e6c5bd04bd 0x2ade266858b0aca 0x154255cc19f0b19) (w 0x2af62b48abb871e 0x2afe090812303ad 0xf72560c3370089 0x1fdc2af4ac38182)) (q (w 0x23e4465871e958b 0x19400448f98846 0x60c2564ac7802a 0x2b2e0bf826e9593) (w 0x6b2566c35b0dbd 0x94c3704acf82be 0x2b4e0c0827095a3 0x6b256ac43d0961))) (q (q (w 0x93452f477f8efe 0x9bc10c827094bf 0x2b6606b826e95af 0x2a8e00881b71545) (w 0x2b6e1c783870a41 0x70256ec119015d 0x10bc1a94adf8392 0x2b8e1c3837895c3)) (q (w 0x2b96456814d0389 0x2b9e258845d0389 0x712574c4310b31 0x163a2d4c1c30b52) (w 0x2143ed4aeb8556 0x2bb609c84608fb7 0x9aa4d6c3871359 0xcd418f4aef83f6)))) (q (q (q (w 0x852578c4b10956 0xa8416342158be6 0x40c02e81068be7 0x66c0cf859095e7) (w 0x2bde0ac814c95eb 0x27164f7843d1389 0x148a4f7c2ff05a9 0x6fa57cc1fb0a7e)) (q (w 0xa3c0924afb8272 0x9aa57fc29115fb 0x2342580c26f00ce 0x17c40d64b038672) (w 0x4040d08044960b 0x10940874b0781fe 0xb40044b09817e 0x1fdc1e786ac9617))) (q (q (w 0x73c2824b0d848a 0x21c643886da961f 0x2c4614a82bf0df5 0x21c2589c23f0db5) (w 0x19d40d78517025e 0x19ce339866d0be2 0x235233ac28511d1 0x231a438c2ef11c6)) (q (w 0x213e142884f10f6 0x19842c788511395 0x1fb41fc487b84e6 0x23a627088d891c7) (w 0x222a4e5c127035d 0x1c9c366812f0d96 0x1b2e44784eb09de 0x222e04d809d0011)))))) (q (q (q (q (q (w 0x21944494b159066 0x112a449c41f116e 0x19863308b178d16 0xffc1a7887110d5) (w 0x219c288486b89de 0x23a6474888e90cf 0x107c177875b0011 0x1104480888f1066)) (q (w 0x20cc20f837106de 0x1d6e3d5888f09ce 0x145a480c21d0411 0x72428247b58f6a) (w 0x36c06c80089633 0x1afc42786e91637 0x1cc405d84010816 0xd1444d83ff07ee))) (q (q (w 0x107c1df88d505c6 0x1cac3d588330b26 0x1ca427786cd09c2 0x235644788d909ce) (w 0x18406d88710011 0x223c419841f07da 0x1b2a438c8d50f56 0x1b2e39786ad0492)) (q (w 0x1b6c1e083c70792 0xc641a28b15076e 0x20cc20f88db07fe 0x2364270872b0f56) (w 0xd1646a807f111e 0x20cc20f83ad10d5 0xfb446a88d9111e 0x1cc2435c3450f56)))) (q (q (q (w 0x102c3f686bf109e 0x1ba443583b705c6 0x164c20f840110e2 0x138439587ab1066) (w 0x139c39484ef0d9a 0xd1405d888f11b2 0xf041e386ca8817 0xc3c36d894b012e)) (q (w 0x20c41fb8b150012 0x1fc1a280610816 0x2364270872b11aa 0x1eac4478833083e) (w 0x12d44f28730868b 0x19cc27b440b8966 0x107c3ae840b119e 0xe9c396835f0b26))) (q (q (w 0x1ca427786cd07ea 0xd141b784e7106e 0x13ac39388330f56 0x19cc54546cb911e) (w 0x107c2c584b3119e 0xe9c396835f0b26 0x20dc27786cd07ea 0x1eac1a2836f09ce)) (q (w 0x1b2c44784eb0e4e 0x79c02c46739066 0x174c2d6806f0102 0x35c31486bf0bc2) (w 0x5ac0b186e90616 0xd0424a849702d2 0x2ec396835f07b2 0x20dc39484ef0d9a))))) (q (q (q (q (w 0x1eac1a2836f09ce 0x223c27587271066 0x16633d88a50cfa 0x1be13985931621) (w 0x9cc037884d0dd1 0x11bc02c84b30b22 0x1b3427587270176 0x223c273872909de)) (q (w 0x1be33f85bd0c2a 0x49c097823d0db5 0x19ec32c806f0896 0xd7c339852b0a22) (w 0x13bc36683a70e5a 0xd141b784e7106e 0x223c27587270f56 0x1ab41e383270016))) (q (q (w 0x1be41986cb079e 0x2c4a040c5930cd5 0x13ac3938127025e 0x16b644784ef0d9a) (w 0x77c2d686530895 0x164c040867b0a2e 0x139c41b872d06be 0x20cc3d5834506de)) (q (w 0x174e44784eb0e4e 0x125c2f0c65f0355 0x18842d981630c53 0x77c108852f0b5a) (w 0x11bc02c85170a22 0x1bc39884b50ba6 0xf1c1e783270d5a 0x1cb41af800b0d96)))) (q (q (q (w 0x1ca427786cd074e 0xd141b784e7106e 0x13ac39388330f56 0xb41a74059911e) (w 0x223c20f80590012 0xfd441983a506e2 0xfd41a687ab068a 0xe943d5888f083e)) (q (w 0xfea02cc3451066 0x1be3d5841f1122 0x17d41e3830f0699 0x1eac447841f09d6) (w 0x13cc1a28833074a 0x23641a483fa8a5f 0x1643d5888f083e 0x125409386608693))) (q (q (w 0x243ae840b0036 0xc0c1878319078e 0x1c9c41b834907f6 0x1bc39484430a5e) (w 0xdc4447841f00b2 0xe9c1d287ab06de 0x1caa02cc3451066 0xfea02cc05911d2)) (q (w 0x1da41a98009005a 0xd141b8888f083e 0x1be02c88330f56 0xd261a7800f1615) (w 0x223c20f82e3077a 0x20cc3d5834506e2 0x107c1d98348874b 0x1eac1a28371111e))))))) (q (q (q (q (q (q (w 0x21ec39843499066 0x5a433a8497114e 0xcfc37486bf0966 0x2401380db01aa) (w 0xd7c1a483bd05de 0x2ec366872d06e2 0xdbc41b83a505aa 0x13ac39384e70e52)) (q (w 0x223c277841f07f6 0xd141b4805900de 0x1cc2037c7ab1066 0x22dc44980d5923a) (w 0x20dc097844b0caa 0x11ac39587270d9a 0xc0427084eb09de 0xef458a86db0ed2))) (q (q (w 0x1ca416a800905c6 0x2244187831907ea 0x107c02c806f0606 0x1cb41b48371111e) (w 0x20cc3d5834506de 0x5a450286e880b3 0xdc444784ef0d9a 0x1641f5883306de)) (q (w 0x1be0af87ab068a 0x1b3409781db089d 0xd4c00482d7008e 0xdc420f8013069a) (w 0xfa444787850e4e 0x20cc3d5834500b2 0x1d741e385668027 0x1444225852b08d6)))) (q (q (q (w 0x17a42f588650d16 0x1cb41af87d50f1e 0x138439583eb06de 0x4c27786cd025e) (w 0xfa444787850e4e 0x20cc3d5834500b2 0xbbe2f881b083b7 0x76c39884b50c51)) (q (w 0x1384395822500de 0x4c27786cd025e 0xfa444787850e4e 0x20cc3d5834500b2) (w 0x1bc273872880df 0x15b2009c88f0026 0x11ac3ae806f878e 0x1eac1a283eb0faa))) (q (q (w 0x1cac419888f00b2 0x5a40ef887c83b7 0x21940d8851702be 0x112c32d86550be2) (w 0x1641f5872d06be 0xdbc3ad88370e52 0x1c9c41987ab068a 0xd4e3d686e88693)) (q (w 0x16b458a802f04e2 0x17c4432851703be 0x1cb41af865b0caa 0x20dc394805907d6) (w 0x1eac1a2836f0eb6 0x13bc36687271066 0x193433f4371911e 0x9cc14a85170df6))))) (q (q (q (q (w 0x16cc2d5826f03ce 0x5a40b1816b0dd2 0x1cb41af859302be 0x1d6c41b872907d6) (w 0x1eac419834506de 0x1c9c098812b00b2 0x8c03880e882d7 0xc2c16685b30b8a)) (q (w 0x230419684b70bd2 0x176c0b5889d035a 0x112417086230c4a 0xd24095813106e2) (w 0x13bc39586cd03b6 0x1afc1a6834f09c2 0x107c3f6841105c6 0x10041ec83410852))) (q (q (w 0x20dc00986db0e52 0x1e14393836f0eb6 0xd1402c83e9111e 0x1ba2011c8330f56) (w 0x57c0b4867b0f6a 0x1cb41af889d0102 0x20dc394805907d6 0x1eac1a2836f0eb6)) (q (w 0x1c636687271066 0x52c090855112e5 0xe9c1e5823d119e 0x1c4235875d0ada) (w 0x4c36d8369083e 0x13cc393836f106e 0x1ca40118731096a 0xfa444787850eb6)))) (q (q (q (w 0xd1441987ab00b2 0x4c270872a8027 0x2034447841f0b32 0xaca009c88f083e) (w 0x22011c19b0432 0x874102405980c6 0x15ea038c5290a42 0xbec17b40818972)) (q (w 0x1c2a074c3bf0772 0x5ae395812b86b6 0x21820edc36f0a51 0x5fc50241e7831e) (w 0xc2e271859885c7 0x8f21a2c13f0b51 0x5640a343498282 0x1ca21a6c45f08d2))) (q (q (w 0x2c3436d436982d2 0xe961b486e886e3 0x136a1fac4dd1109 0xfd42cc440b8672) (w 0x21d412d43f58e16 0x12c453a84a8896f 0x14be32f84988973 0xbb42344593835a)) (q (w 0x17161e780b68b5b 0x1062176c2ed0699 0x163c2c685d38672 0x188e21b85108bb7) (w 0xb82312c1eb0a29 0x219428a42e194fe 0x194e0e88a6a8c9b 0x198617f82fd0779)))))) (q (q (q (q (q (w 0x136a335c5871491 0x12dc0d846738346 0x19d629d8520896f 0x25ec1bd838907f5) (w 0x5840b388608d97 0x1da60938aac8eb7 0x1c9a3c2c38906f5 0x149439647ab825e)) (q (w 0xb541b688e28f6b 0x20c609381aa8fab 0x2954419c38f0ad1 0x213e2698590906f) (w 0x1402435c4370a25 0x21ee270887188fe 0x81243ec9ef0ad1 0xccc10c84af04c6))) (q (q (w 0x21f4263858b0b1a 0x14ec291852100d6 0x223e29d856b15b6 0xcd625583350961) (w 0x1a12448c35b0dc9 0x129c18985990746 0x1e62449cadb0a42 0x1b3439586fb0b4a)) (q (w 0x1e6623584a90966 0x21ba44ec083107d 0x1afc37d859d0516 0x1f7c0d548a78e62) (w 0x23e4097859f1183 0x1b7c38087350e8e 0x103c45348cf8e1a 0x263c4c548a787f6)))) (q (q (q (w 0xf3c36d86fb0d5a 0x1dcc30788a70d0a 0xbfc16a88cf035a 0x165c27386cd15b6) (w 0x98c16288930f32 0x223c0af818104d2 0x8140ad8adb05aa 0x1ac17f848b0242)) (q (w 0x1f823b9c5230a42 0x1eac36d4799825e 0xcd4273816a8fc3 0x224e56d82ff05aa) (w 0x224a453c08f0ea5 0x2b3436a47738ee6 0x1dce3b985689127 0x61c00188fd0699))) (q (q (w 0x1b9405e86ba919f 0x236605e86be91ab 0x1cc438a859d0c4d 0x11a416b88930e56) (w 0x233c0c180090286 0x132c23e812503f6 0x27c44e284b105ea 0xe8c34283ef085e)) (q (w 0x1ac447896109ca 0x2b6c1e085230a42 0x27d443e46278ee6 0x25e426e83a30d0a) (w 0x189e2908adb0c4e 0x1dce26e84c50955 0x15aa43ec0130fb9 0x19cc13746278c4e))))) (q (q (q (q (w 0x237a339c3350956 0x16c42f1489389d2 0xb44e3416f82de 0x2c042d8c1c1037e) (w 0x233e0b985e384de 0x237e2c683930a9d 0x25411f48e98b22 0x2c624b9c13f11f3)) (q (w 0x138c0df497b89c6 0x27962718506938f 0x27be138819504d9 0x28ea524c43d08c1) (w 0x237e14e84c911be 0x290253ac2d708d1 0x230c2a74a7f853a 0x296652c858a9187))) (q (q (w 0x2ab60e281770b51 0x12aa566c4cf12f5 0x13a40bb8b0b8992 0x5cc455826e961b) (w 0x2c4e19e80449623 0x148a2a6c8c30a99 0x198424648c391ce 0x224644886ee8cc3)) (q (w 0x141a58ac4ed0b31 0x13b40744b1d89c2 0x2c862608502963f 0x10ee2d986510875) (w 0xc861ff88db0641 0x2bc2328c13f047d 0x13942334b2389d2 0x2c9e0bc826e964b)))) (q (q (q (w 0x10fa594c4fb0b19 0x1632595c4dd09be 0x64c1374b2d8a76 0x2cc614782c6965f) (w 0x135a3c0c1fb0f01 0x16340c08b338672 0x6045914b358b1e 0x1e36274878c9647)) (q (w 0x26c259bc1810961 0xd6c38449b18a56 0x2ccc2c74b398e3e 0x540e14b338b1a) (w 0x8e402c8597001e 0x5dc3b94b3b847a 0x15ac17f896e967b 0x25bc2b64b3f8ad2))) (q (q (w 0x2cfc2a8838f05a2 0x2494019826c92df 0x6fa5a0c21d0442 0x2d0e2cb8199033e) (w 0x2d160e1802f0315 0x11025a3c46d09ed 0xa7c56c4b498a36 0x2d2e14a82c495b3)) (q (w 0x277626089dd1131 0x142245fc4df117d 0x137c2814b4d88fe 0xd406e4b4f88ea) (w 0x142426f848c81bb 0xa642c64b518a0a 0x12042834b538a8e 0x2d5e0e6850696ab))))))))) (q (q (q (q (q (q (q (q (w 0x16325acc3ab0479 0x22dc24b4b5b8982 0xf7a5aec1690d36 0x18b42244b5f860e) (w 0x219e43384488c5b 0xdf44f3800505ed 0x2d8e0b4849696c3 0x2d9617f82fb0ed9)) (q (w 0x19225b3c47d08c1 0xd40724b698be2 0xd3e1a8834e96d7 0x1bea1a8c8210e61) (w 0x13ac24547cd8f9a 0x1df434f4b6d89c2 0x68c282477d886e 0x1cbc1e186ac96df))) (q (q (w 0x2dc60e582ca8787 0x14745b9c06b0415 0x13a42cc4b75843a 0xf0e1e1871496ef) (w 0x25525bcc21d0471 0xb121dbc3b705fa 0x6fa5bdc1c7054e 0x18c1054b7d805e)) (q (w 0x2b0a5bfc23d0472 0x2da5c0c35f0c8e 0x60c3d94b83812e 0x2df65be81c28f67) (w 0x41c2c880271625 0x1a0428b4b858202 0x70a340c363154e 0x9b25c3c15b02b2)))) (q (q (q (w 0x15b41e141f983f2 0x5fc02c4b898782 0x18aa5c5c26d04de 0x60449245e58bca) (w 0x2e360e881248c57 0x9c0224b8f83a6 0x26b2022c101020e 0xe4c33549ad874e)) (q (w 0x2b060158ac08cd7 0x27d23a7c42d0e9d 0x13a440549f589ba 0x262626f89889017) (w 0x2a722f9c1150be5 0x167c43b4a9d89be 0x25d6212897490ef 0x2512414c4df1051))) (q (q (w 0x166c3044b91885e 0x231e2ce88c68c13 0x2bea553c421154d 0x13745904afb89da) (w 0x16b627585ac9643 0xd92328c09d0ca1 0x10944ed43658846 0x2e4e215810e93b7)) (q (w 0x1ea24d5c4231355 0x166c52f4b95884a 0x28062148a0094bf 0x2c7a1b8c2b506e1) (w 0x48c46f4b1f8b2e 0x2d1e2d08b4691bf 0x2b923d9c4e90f65 0x13ac1764ae589de))))) (q (q (q (q (w 0x2e5e0ac823c85db 0x24ba3bac5a10ee9 0x10a43ed492f884a 0x18be215862e8853) (w 0x13e027800300a1 0x24aa028c4ef163d 0x13944e247db881a 0xb8e00382e29257)) (q (w 0x1a524e2c4dd1381 0x139450146958846 0x28562cf8a149407 0x18da42ac43110a9) (w 0x66426b4637884e 0xa541478552963f 0xd41f683229733 0x266c2a985228647))) (q (q (w 0x2e7621b844a9737 0x4925cfc31715c1 0xa8c1624ba18346 0x2df40cc818a9747) (w 0xb3c26c4ba5837e 0x26a618389a8974f 0x52a5d4c2d90899 0x14125d5c20b000a)) (q (w 0x68c4bd4bad974a 0x2ec6007823c975f 0x2cfa246cba70919 0x2ece11e8ba78282) (w 0x123e23089fd091d 0x1f563ea87ed12b5 0x12ac2548037030d 0x2ed6221845e92b7)))) (q (q (q (w 0x15a222dc45b0a45 0x12442d4bb78442 0x87411d485b89de 0xcd426d4bb98ad2) (w 0x2a9c38a4bbb8956 0x126a5dec72d0e32 0x133c2824bbf860e 0x2f0e03080de9783)) (q (w 0x45a5d7cbaf101d 0xb41374bc581da 0x2f26030826c978f 0x210c351c6a304d9) (w 0x45a5e5c28f0246 0x26411d4bcd820a 0x2f4626e8504979f 0x1642331c6630935))) (q (q (w 0x10b42cc4bd3899e 0x2f5e241850697ab 0x2f66267854d14c9 0x4925edc19904d5) (w 0x71c5354bdd83e6 0x2f861c5855097bf 0x2f8e3a3852d0e85 0x17625f2c1b30589)) (q (w 0x175430545d9831e 0x182e0e582c48bab 0x2c04137803501bd 0x2fa6236855e97cf) (w 0x2fae0c084e90bc5 0x14a25f6c45d069d 0xdbc2904bef80d2 0x252e1b7894a97e3)))))) (q (q (q (q (q (w 0x2f725f9cbdd1795 0x2fd6138826f0536 0x28fe2568a3f095d 0x8ea5fbc0170479) (w 0x2fe60ff8a23002a 0x4ec5fdcbdd0475 0xbec4664bfd802a 0x237a5ffc3b9077e)) (q (w 0x237e148817b0f3e 0xde2600c4ff0b19 0x2a942a74c0387d6 0x2f9a2a7cb3311d2) (w 0x15144be4aa587da 0x301608b82c692fb 0xd3a5d8c0111761 0x7cc2a84c0785ce))) (q (q (w 0xb4455455183fe 0x2df2604c26b04e2 0x1841384c0b8336 0x303e0fe826a981b) (w 0x221a608c4e90961 0x23a2609c78d09d2 0x12aa60ac54f033e 0x141a60bcbbb033e)) (q (w 0x26c11d448d891a 0x306e0a082389833 0x8ec11e813d17b9 0x307e13182c4983b) (w 0x1a4e2cd86930c11 0x15f61ee89b10af9 0x1e843bb86470d22 0x2af655e856c9363)))) (q (q (q (w 0x72c57d4c218902 0x309606c85b09847 0x9b2611c1811845 0x20dc46b4c278532) (w 0x8f241bc47514aa 0x5cc5804a55826a 0xb861c182e09853 0x30ae2c684ff0ad1)) (q (w 0x1eb2616c5f10f59 0x25408b4c2f8fae 0x2f435e4c31847a 0x30d60878b951867) (w 0x14be0b4852f0f59 0x197e24a865f035d 0x144a615cc2b0589 0x19e621b8b630cf2))) (q (q (w 0x11d45134c3783d6 0x144c45081aa9873 0x253c5278c2a9143 0x12da527c2c503a2) (w 0x2a0c52744b782d2 0x144c42885ca9857 0x5a405e86c29877 0x17243e3825b04ba)) (q (w 0x16142844c3d986a 0x74c52784810ad2 0x14ec2b44a4f9856 0x22d60b488b49857) (w 0x30fe38583070e31 0x289a619c0cb1865 0x13744464c4189be 0x311614a858c9887))))) (q (q (q (q (w 0x1aaa623c4751881 0x1ada355c08f0106 0x21436b4c49817e 0x1aba36bc6ab0d4a) (w 0x2e52357c12f0106 0x31360d68c4b8f46 0x87a627c2a3058d 0x1bac0418c51825e)) (q (w 0x4bc46046a78d4e 0x1b8409787369183 0x314e0b48c4c8dc3 0xfe262ac4df08c1) (w 0x10b41b788db17fe 0xbf417f874e98af 0x2418c83b698b3 0x1d3c292845300c6))) (q (q (w 0x2a341c988ff1296 0x315c4658c5905aa 0xdbc21683f911b6 0x207e215881e8e9f) (w 0x1a7a465c42b0b9d 0x2f452d48db8b3a 0x296e0fd85629297 0x87a585c17b1615)) (q (w 0x91415e4c5b8026 0x317e19e84da98bb 0x318604980970011 0x318e3e68547104d) (w 0x8845a08bc90011 0x87411c823b002a 0x319e62d86cc98cb 0x8ec03f8239024e)))) (q (q (q (w 0x4c0884c69843a 0x57c446872898d7 0x144c0d687ad086a 0x173442088650fae) (w 0x7ac088883f0b92 0x4c2a185470e5a 0x1b6c366852b0b2e 0x10d461c488d98d2)) (q (w 0x7ac09785130e4e 0x14fc395872d043e 0x165c00983510b3a 0x31a436d852b0242) (w 0x1cc463585c910ca 0x1e84446c6cd111a 0x30e60098c6b0fe2 0x276a472c8e50b99))) (q (q (w 0x20ec0868c6d8c82 0x1c6400989210d7e 0x173e00985ce98df 0x2484638c0830d59) (w 0x1ba405e86bf18d6 0x1fc42e780bb04da 0x1b6c10e80130f42 0x2b3a639c22118d2)) (q (w 0x1ba42e689250fae 0x1b34009888d0222 0x254c5de488d98e6 0x1ba2639c47512a7) (w 0x4a40af826b0eb6 0x17343eb81af035a 0x10b435f87191612 0x22c35687151242))))))) (q (q (q (q (q (q (w 0x22340418089011e 0x1b6c366821d041a 0x1dba3adc22118d2 0x1d6c63185950be2) (w 0x24940af876f8026 0x1c52446cc390dd2 0x1ba261cc42d011e 0x1dbc0af826b172a)) (q (w 0x87400987a10fe2 0x1c643ad8c630442 0x31a436d888d1872 0x18961b186248edf) (w 0x1d12446c0bd0d31 0x812634c5a50b46 0x91c4d74c75800e 0x1f6c2748a2e98ef))) (q (q (w 0x14923edc4a9095e 0x12940c44a2f83fe 0x2aac1ef4c7991ce 0x2e7e2738b9e9557) (w 0x70a63dc1411685 0xa1c4d34c7d826e 0x269e0af8498850f 0x8f263fc31d0961)) (q (w 0x142c5bf4c81812a 0x30260bf8c089907 0x1652642c12f0895 0xa640924c87960a) (w 0x57c4374c89853a 0x322e452849690df 0x169a418c15f1061 0x11d42b44c8d818e)))) (q (q (q (w 0x32462618504991f 0x10f45b3c13916cd 0x322c46d4c9389d2 0x27342ca4c95896a) (w 0x325e0e48124939b 0x185430d4c99839a 0x327618884ac9937 0x131458c4c9f8986)) (q (w 0x28560098a149633 0x328626183130959 0x167c43687511729 0x1fc45ca459f84f6) (w 0x328e065825d0c0e 0x3296294899b06f1 0x15f2653c1570299 0x4922bec7ef102a))) (q (q (w 0x4541654ca9854a 0x32ac2f987fa9957 0x32b63e481129957 0x193c0864caf84be) (w 0x242e05e890a9963 0x141a659c219101d 0x168c63b4cb595ee 0xd963208364996f)) (q (w 0x14e265cc01115ed 0x28c42b645398706 0x32f626684811977 0x163a44fc219113d) (w 0x7ac34c4cbf8a76 0x330e2c185669983 0x2e4a662c5a117d1 0x1e2c5c94cc78ba2))))) (q (q (q (q (w 0x332e3e388ae9993 0xc5c25c888715c1 0x1db45158836862f 0x11cc225476d887a) (w 0x211c19c82d488e7 0x32c12e48378a0a 0x8ae115811095c3 0x982061c0c31919)) (q (w 0x30c2d74c8d995a 0x4b409481e08187 0x6bc096c16102ce 0x32b60e889c083c3) (w 0x2182666c5b504c1 0x4c48448618252 0x144c29c85169213 0x16cc2eb86830872))) (q (q (w 0x10f444744398b5e 0xc5e27383168a73 0x163a2d7c47d0ad1 0x1ac10245b38fda) (w 0xbc229834e8baf 0x15042c74683830e 0x33462608bd0999f 0x20da669c1690f1d)) (q (w 0x110c2324837871a 0x272c11e4465964a 0x64c0cf84ac99ab 0x141c2688a2c99af) (w 0x5a412d44d18a0a 0x2cfc10e896e945b 0x2cee5be8b3a92df 0x275a66cc4370a2d)))) (q (q (q (w 0x2440044cdb93ea 0x30ac17f8a6e99bb 0xbfc4ef4a6f8ffa 0x337e3fe8c2b197e) (w 0x158a670c15b0f71 0x1fc05a4ce383ee 0x19a633484be99cb 0x15b2673c19b19a1)) (q (w 0x126a674c47b07a6 0x10dc34d8ceb916e 0xdd6100837499db 0x2dfa458c3071161) (w 0x30b43324cef826a 0x151424e8a12985b 0x11d40e789589427 0x33ce3f88a0099e3))) (q (q (w 0x6b2589cb130209 0x33d615f87918f22 0x1fc13788310479 0x44413988318176) (w 0x17c43c582bf021e 0x1b3467bc5950c2a 0x283e0bf8a0e99f3 0x119a67dc0d317e9)) (q (w 0x65c0824cfd85ae 0xaca67fc29b17ea 0x34061368271032a 0x1e8e08887a30361) (w 0x49c03f8d0382be 0x341611c823b04e2 0x68c683c19904dd 0x1fc093821e9a13)))))) (q (q (q (q (q (w 0x8ec11c88071a17 0xa6c092893d108a 0x3436138826d052e 0x1704088808d0039) (w 0x9444368289023a 0x1ddc3078a5f014a 0x17443bb860f0582 0x1f3400ec6fb0e5e)) (q (w 0x341440341118e62 0x18242be872c823b 0x36c3f7866f0e32 0x25408680090b92) (w 0x2ec398823b00fe 0xdec1fe4289908a 0x17464728a008b83 0xb02682c7cd1469))) (q (q (w 0x17541464d0f8486 0x17561398752851b 0x2f72456c0471159 0x2b411e815919fe) (w 0x33fe2b585690156 0x12b2688c43d0669 0xb6443c4d138996 0x3456518856a90f3)) (q (w 0x345e16a84850ad9 0x2d3e0d1819b169d 0x344a54fca9f0ad5 0x1240e24d1382f6) (w 0x346e4c487269a33 0x1f3468eca350db5 0x1d7e3af86be9a3f 0x15f44ed83630e59)))) (q (q (q (w 0x20ec4cb85c9102a 0x1afc398866f0e32 0x34c04a80089a43 0x34364228d0d0476) (w 0x4d455d88dd1675 0x201c0698bf519fe 0x33dc36687970012 0x1f3468681ff03e6)) (q (w 0x347c08888450df6 0x1cc437d87cd0ebe 0x323c28d84608223 0x237613181be8ebf) (w 0x2c2267fc3511469 0x74c5aa4d0d8f16 0x29ac0c988f29a3f 0x34965a081249a47))) (q (q (w 0x4d430581cb11b9 0x1d7a46ecbdf17ba 0x98c4e3475f88ea 0x2aea693c1cf101e) (w 0x11d4647856d0eb6 0x1b3409787270ebe 0x1e842ce872b1a4e 0x1fc42db8233024e)) (q (w 0x23c3988a010b96 0x1b6c67f81df0db6 0xe0431e83c48ebf 0xb641ac839f0742) (w 0x15ac056822286b3 0x494147880f0eb6 0x1674410872b1a3e 0x1d7c39887ff1a3a))))) (q (q (q (q (w 0x1f5c4e543818222 0x20fc03f869f047a 0x237431ec6cd078b 0x194c68f8bdc91bb) (w 0x1cc446e859d0e56 0xd8c32685c891bb 0x2ec663464d9612 0x220439449cb9a46)) (q (w 0x9cc131877d0af6 0x1c9c22082c505b2 0x272c5ee8c1d02ae 0x20fc03f823d024e) (w 0x193438c842f0e16 0x1cbc29687770d22 0x1cc40ef88dd06a2 0x3492440c1ff0e5a))) (q (q (w 0x23762b6856b02b2 0x9cc144811d04e1 0x8ec04a80091006 0x23741a8872f108a) (w 0x1ffc05580950012 0x2114440823b0472 0x44408a86bf0702 0xa260af8c868223)) (q (w 0x9b21c0c47d08cd 0x46446ec0f901da 0x321e1c985509397 0x9bc366813f100d) (w 0x3e40768cf7047a 0x321c2b581190156 0x1f3468286db03fa 0x1cc400e81110df6)))) (q (q (q (w 0x7608889cb0f9a 0x1d7e35f88810ebd 0x3474403c59d0e55 0x1ed2440c7311a3e) (w 0x220439781e90c12 0x1b6c50085c90fde 0x9cc1f187310802 0x9b41478291024a)) (q (w 0x472304c41b07ce 0x4943048845127a 0x9c4136828f0522 0x45420d83e70ebe) (w 0xf5200ec111003a 0x15ac2b4838d05fe 0x1acc56886a48223 0x1acc46486a8823b))) (q (q (w 0x1a960bd87728c13 0x8223afc4750ed9 0x33c0768a3d197e 0xa243664209853e) (w 0x464104829f04de 0x1a12104c597003a 0x174c59642898a76 0x131c64e45d3997e)) (q (w 0x1a1423e843f1462 0x10c42cb853b1856 0xb523b6c3d1085e 0x28c468b4773890a) (w 0x15140c48125098e 0x28f42c8858f0332 0xa7c46e826b1006 0x232653984a89103)))))))) (q (q (q (q (q (q (q (w 0x7410488810231 0x33dc37d42098b2e 0x82610488818d9a 0x26344e5c8030011) (w 0x13245f384ac94e7 0x2b46217859702f6 0x200c64ec29d0249 0x17462e886da998f)) (q (w 0x277c16a84cd0b21 0x15b42a2847f19ef 0x277c55b4cff8ad6 0x1cac67f83d31462) (w 0x7414f86fb0b4a 0x82610481190b2e 0x2f6a682c4310e2a 0x56411c4bdb853a))) (q (q (w 0xa64632858c9a4b 0x1b6c3fb89ba98cb 0x349e37d88271377 0x349a694c7f11611) (w 0x341441386fb19f2 0x34ae567826a9a0b 0x34162188d050e29 0x66452c83e704dd)) (q (w 0x1a8c1354d2d853a 0x16441f3826c8d47 0x286e14e8a1a9a5f 0x21ba683c29d1a0d) (w 0x21be136827104e6 0x29940c9854509a1 0x29962cb829d04de 0x10ca698c4810a01)))) (q (q (q (w 0x2f4a682c3991a0a 0x29941f38d33853a 0x2abc1e987ec94cb 0x128c0c44d35947a) (w 0x183468383fd006e 0x35c2c7826d0b22 0x341e56c8411053e 0x128c4f94d378232)) (q (w 0x164445d83fd006e 0xa7c06b858f197e 0x12b206bcad90822 0x128e2cb83fd863a) (w 0x165c00e82091a6d 0x6142a742099a0a 0xe5c41c49f384de 0x1b1414587469a0b))) (q (q (w 0x34e601680de9a6f 0x6ba2d3c5a70ccd 0x17c43c582c10456 0x1b6c115c5950c2a) (w 0x199e3e686cd0df6 0x1a469dc2f70775 0x24e06f80050126 0x32f665e84cf0249)) (q (w 0x164469eca3313bd 0x8ac2d2872b197a 0x1bec36683cf155e 0x1c5408c829f0db6) (w 0x183a115c6670412 0x209c39788890bce 0x1b6c08c829f0456 0x8ae33386cd0df6))))) (q (q (q (q (w 0x14121b2c3651611 0x1e405a45e78b2e 0x1544333c099079e 0x2f3c1e781190ad6) (w 0x222611582090e2a 0x14cc22b8cff0915 0x199c14f837d0776 0x4640ff823d02b2)) (q (w 0x2f3c1e780990f76 0x8244448715085a 0x8aa104c22b108a 0x1bec104882719f2) (w 0x1ba413d88a68413 0x1f34115c7310db6 0x28d436c437d8412 0x28d43684533885e))) (q (q (w 0x82438a8533121e 0x4bc2608d1a8a67 0x23c629821f0e52 0x1ba42d286db0e56) (w 0x1b341be85330e32 0xdf621782090e2a 0x8ae3e6822b0e29 0x1eb423a87b90e51)) (q (w 0x173409787d70e4e 0x30e43958a01043e 0x1ba468e85a50db6 0xdf411587150866) (w 0x1c5469382090d9a 0x77c34c422b8df6 0x14ce1568bd286fb 0x2dfa0eac15b03a9)))) (q (q (q (w 0x18f41154667827a 0x1ff45578b7e9113 0x327c0d78a31024e 0x17340af87290fae) (w 0x165c3d48c4d18a6 0x1b342178719146b 0x209c10486e90f9a 0x32f25e9c5a50e56)) (q (w 0x1f342c7859118c6 0x55c2814d1d904e 0x25ac2408b7f1a4f 0xab41558cbd024a) (w 0x1f342cb84111a3a 0x29e42b64d3f904e 0x8ec11c898d0156 0x1afc13c890a9a83))) (q (q (w 0x1ba45e984331a7e 0x1cac6a081df0412 0x8ac44488270b4a 0x10e4396422b8df6) (w 0x1c9c12e853904ea 0x1b6c0978129025a 0x155439881610e52 0x4a404c823c8253)) (q (w 0x26466a412d824e 0x209c3978c770db6 0x183c0d78877025a 0x31343e388650fae) (w 0x17242e6875118a6 0x1ba438c80cb172a 0x8ac21682090d9a 0x2fe44e541618df6)))))) (q (q (q (q (q (w 0x23c36c420983fe 0x31442f422b8e26 0x1c4e418810e8873 0x28ba418cacf04dd) (w 0x217e29d87fd15c6 0x174a43bc1fb0d45 0x25622e9c7fd07a2 0x1406f488997ba)) (q (w 0xe4441c490b8006 0x309a4e5c0b7015e 0x3f2567c12517ba 0x2f4e14d826f032e) (w 0x492593c29b164d 0x272c4c64c77843a 0x1407249cb812a 0x28cc16a4cd58006))) (q (q (w 0x2e269fca311467 0x1e65188d3f00f2 0x3945b5802d1261 0x14026a0c42f19aa) (w 0x7562cb850503aa 0x2ba6a1c4850249 0x8d405b4d4580ee 0x151416a8ce912b2)) (q (w 0x213a674ca310ad6 0x29ea427c2ad082a 0x2abc2b6856b1a86 0x5645bf4a7b9462) (w 0x2e126a1c56d0ffa 0x4925c2c0770556 0x5646154d479a86 0x2a411d823d0416)))) (q (q (q (w 0x24f4004803d01fe 0xf620a8d47024a 0xf40398091015d 0x33a466f8b7e807b) (w 0x48c08f82ad109e 0x24f46a2812480e7 0x2e1401e40a9812a 0x1cc53d80a901a2)) (q (w 0x165c5e040a98822 0x346367873e815f 0x17c408780bb19e9 0x1b3e2ca87f10c2a) (w 0x2f3a5c2c4790a0d 0x77c6974ce983ee 0x34d4395899d197a 0x20fc3e685a5056e))) (q (q (w 0x1c4a4cec2731872 0x165441f87f10be2 0x103453d47138f42 0x16943958d1d14ca) (w 0x267436d87130f9a 0x34aa389c2730d9a 0x1f742e681df0fae 0x20fc15b808f1402)) (q (w 0x9cc36686db011e 0x105455b42b78e2a 0x1e62cb8cff00f2 0x7cc3268cbd1171) (w 0x272c004880303be 0x169439580790d7e 0x8243968cf90f9a 0x9cc0b082b7108a))))) (q (q (q (q (w 0x1c5439787130e32 0x337c63987268413 0x87c2e5812f0c6a 0x1c54047829f1402) (w 0x11d46158952856f 0x23c10f812f0e4e 0x265c2e586350e2a 0x169439582b70d7e)) (q (w 0x1b3438c88a70f9a 0x1c5436d82090e5e 0xe7c67e87268413 0x140c1e0815706b2) (w 0x299409284810ada 0x34d43958635197a 0x28043e685a50b96 0x824217870b107e))) (q (q (w 0x2942cb86db011e 0x2204104c72f0e2a 0x1e614f8078856f 0x28f46998cbd03a9) (w 0x172440a83dd0802 0x1e435f883b1612 0x217c395872d06c6 0x1c6415b87cd0b4a)) (q (w 0x1cbc422871502c2 0x295c2e040798412 0xb3c169840d062a 0x32f40048a7b01b6) (w 0x35c39589cb14ca 0x33e43e685a51a6a 0x8244228079085e 0x26ea03cc72f02c2)))) (q (q (q (w 0x18f206bc5a30aaa 0x1c5403c80d70b46 0x35e067800880f3 0x314c6268129035d) (w 0x209c21787190196 0x21943eb859f0f42 0x17242e687f10f8e 0x1c6406586cd0c3a)) (q (w 0x1b6c03c86e9085e 0x167c38c41298e2a 0x4f46a041d5885e 0x2dfc092803d15e6) (w 0x163c2c8876f067a 0x337c53d82cf082a 0x1dbc2a6403d80e6 0x826413890e80e7))) (q (q (w 0x5840ea8731007a 0x1e4374842f0e32 0x228c1ee403d8252 0x209a15bc3630a2a) (w 0x22bc396883f0ba6 0x167c2e487310f8e 0x32c38a808f132e 0x1ba413c842f0e32)) (q (w 0xd6601e86bf00f2 0x1ba434b8a35131d 0x1b342a6c42f0e32 0x170635f86e904f2) (w 0x1cc42e088271385 0x1afc1ac86db03aa 0x1ba42178719007a 0x9cc2a6403d80f2))))))) (q (q (q (q (q (q (w 0x272434c43598d9a 0x1cc41ac88271266 0x10bc38c80cb03aa 0xf413980790dd2) (w 0x102469f403d8252 0x32f46984129881a 0x165c15682ab024a 0x14ec44c872883ab)) (q (w 0x22bc657872d02d2 0x9cc0ea86bf017a 0x1cac3e381291a3a 0x1f3441385a50b92) (w 0x1b6c047883f1402 0x7563e683c48253 0x6ba1acc8270789 0x1f1c3eb825d0ed2))) (q (q (w 0x2f408785c90b9a 0xd6405486bf04f2 0xf4219812903aa 0x1b3438a80790dd2) (w 0x2394087403d82c2 0x2a636787a080f3 0x29d2094c7cd0d9a 0x30fc24d8343086a)) (q (w 0x34fa0eac70b0b2e 0x1f2c2c88413082a 0x32f42b88b090d7e 0x15360978d1a86b3) (w 0xd642e687d7035e 0xf3c3958aaf197a 0x1c6405488270b4a 0x4a436d86e9085a)))) (q (q (q (w 0x2a637486cd007a 0x4a604c85c5104d 0x58401e80a90c7a 0x132418f84ac8153) (w 0x10c42cb884f02f6 0x167c3984359885a 0xf421687190152 0x12cc61f852e8b3f)) (q (w 0x14be29c8b2d0e52 0x9dc13a816710c1 0x6b40d780890116 0x18542f881130576) (w 0x1fdc3d085950fe2 0x4b40d741138db6 0x17c42de885102d2 0x7ac2ca869d1292))) (q (q (w 0x1c9c089852f0e5a 0x1c6406584310f32 0x4b636d8571085a 0x32f42a68c4b035d) (w 0x16941e78aaf0e56 0x10b438c812d104e 0x14e4396412d8db6 0x1e640898cc10e4e)) (q (w 0x44e47a87290db6 0x1cac5268ce70249 0x209c2d283cf155e 0x9cc47a87290226) (w 0x10b438c80cb025a 0x4b650185908227 0x58408981290789 0x167c01e80a90d9a))))) (q (q (q (q (w 0x2a617a8a92807b 0x17a2089c59715e1 0x4bc5d4412999d6 0x59e14b812482c3) (w 0x3fa17acb49167d 0x2f020d0c2af0342 0x6544ad452f8336 0x148a2a6c5970956)) (q (w 0x323a2cfc5210bae 0x4a40d545c18a7e 0x4a661f8169086e 0x260425483330b21) (w 0x165c05445c58a9a 0x1cc2c640a988ea 0x175e337857e80e7 0x1ca326c4811855))) (q (q (w 0x165c2e2412d825a 0xb5426388c88b8b 0x1c4e53b8d168d9f 0x8ca01ec03d0df5) (w 0x14fc2b4476983be 0x1da63b4826a8f97 0x29d23eec9470669 0xf3c549485f824e)) (q (w 0xf942c840a98152 0x165c254854d07cb 0xd861b0839c90c3 0x25b2440cc2f0b99) (w 0x198c4ba489982d2 0xc241f0466382d2 0x21842e248a38192 0x21863e885788b8b)))) (q (q (q (w 0x56c453c1930249 0x23260978b9c9173 0x4a2487c1931481 0x4a636d812f07b2) (w 0x4a438c8c390bf1 0x1b6c097816903d6 0x1fc441d810e8253 0x6bc10f85ef1872)) (q (w 0x4bc09486e9127e 0x1ca439687270db6 0x2f62094c6cd007a 0x34343244949854e) (w 0x16542f8835292a7 0x1afa1a9c6cd0e52 0x30e441f496d9612 0xd4c49f896d0e32))) (q (q (w 0xf436d85950f16 0xaa45ec812486a7 0x13d4458499d8be6 0x3041308605114a) (w 0x2f464644f582d2 0x13d438c8c391377 0x293c4a1872b0d7e 0x75227ac1eb02d2)) (q (w 0x1f0c45281b1024e 0xf6444c86050fae 0x26ec35f41d582d2 0x49c2308479133a) (w 0x75438c8c390bf2 0x1c2c2cb84f51082 0x75639681eb02d2 0xd442ce80a90e55)))))) (q (q (q (q (q (w 0x1ba40ea80a98e62 0x1b3401e87290db6 0x7561a981290886 0xf663858a4f1109) (w 0x2d2c0e984ff144d 0xa541ec884100e6 0x75405484430b2e 0xf4221812906a6)) (q (w 0x2a63d486ec80e7 0x4a609182a31665 0x2e3a0eac0bd00f1 0x2d2c1a9c1d110ee) (w 0x34b459944f5852a 0x1ea629d8b2d0ba6 0x21de10c82210a45 0x2ce1d883a30165))) (q (q (w 0x26760e88b6f0589 0x26ee37781690e75 0xa3c162828f06a5 0x9cc05e88f486a7) (w 0x4942f982c70d7e 0x23d616581d303a2 0x75435f49cb8dd2 0x5aa0eac169022a)) (q (w 0xf437481d51396 0x4920eac7290d9a 0x272e59889d30f8a 0x754385803d110a) (w 0x1cc27a816a946b 0x26aa039c03d03aa 0x1c54216871912a6 0x1afc0398731003a)))) (q (q (q (w 0x1ca40ea8a35022a 0x1ce01e85970e16 0x75604c89fb179d 0x7445c781f30d45) (w 0x2e4a27ac2951696 0x254e08a86bf017a 0x2e5a47ac88111ea 0xa3c38a81250132)) (q (w 0x29ac162801d0a0e 0x4924fdc5970596 0x27ec0e881d317e6 0x1b3447a86e909ea) (w 0x1c2c0b58729007a 0x26c4396407380e6 0x78412e44f59982 0x1f1c3eb81e184be))) (q (q (w 0x2f45c985c90b9a 0x1ba409285f30d7e 0x1b340e9870b0db6 0xb2c163819b04e6) (w 0x332c2e448f5807a 0x23d647a816a93f7 0x1fb42a188bf0881 0x28d62c8858d024a)) (q (w 0x334416181d303a2 0x2702532c4c10b8a 0x4b43d549c18b2e 0x299466882c3035e) (w 0x4b636d8a4f0982 0x4b4398828503c1 0x5ac35f86e90db6 0x17242e687c70fae))))) (q (q (q (q (w 0x1ba435f8953017a 0x1cc47a81150e16 0x1d1a096c03d0d9a 0x22520f0c71106b6) (w 0xb2247ac58d0666 0x347a532c293022a 0x270c38c4a758b2e 0xd4435f8715085a)) (q (w 0xa3c0928a751387 0xb2c53582c5003a 0x29966688a650b2e 0x11d423f809304d9) (w 0xf3c147821d1682 0x10cc09287f30f76 0x74457e4093927e 0x7438a4a7583a6))) (q (q (w 0x10b453a82c714ef 0x7442cb8a4f0126 0x492049ca6503a6 0x13043adc58d0eb6) (w 0x29940e981d1052a 0x29d601e8073025a 0x2bfc163801d1385 0x165c49f809314ea)) (q (w 0x1cc0968a6503a6 0x492049c16b007a 0x66c092412d9382 0x8e2096c219025a) (w 0x4b44e0c23b1a16 0x4b603980930d9a 0x270e11d898d19b9 0x299611e8c3100b1)))) (q (q (q (w 0x1632096c12d02d5 0x30d253ac4c118ee 0x1cc435f82850c9e 0x29d255bc6e91076) (w 0x23d42c84a7583a2 0x29d40eb819f19ae 0x10cc5e781df156e 0xb1449080730b2e)) (q (w 0x23d601e8093025a 0x7442608a350b89 0x270436645c5858a 0x11044fa49c18126) (w 0x7dc647856b1462 0x223251ac125043a 0x1ba439886bf050a 0x27040ef8a3506a2))) (q (q (w 0xb1449081d10b8a 0xf40398093025a 0x254c37445c591ea 0x6bc2f787f10e16) (w 0x128c4e18a65024e 0x17140eb8193033e 0xb1c49082c511ea 0x24c03986cd025a)) (q (w 0x2f9c66b412d807a 0x2f3c0f9812502f6 0x335a2e2c5970866 0x29cc5ee8a1d07e6) (w 0x24fc57f82c50b8a 0x1cc2cb812d108a 0x5aa096c03d0126 0x45416585c583a6)))))))))) (q (q (q (q (q (w 0xc7618e8008911b 0x22341588cd102d5 0x48408f803d00e6 0xf409685c5025a) (w 0x22342e282c4911b 0x2eea2e2c03d025a 0x2d2c16282630a0e 0x7fc0ab81590882)) (q (w 0x2645e7823d0c32 0xb2a446c11f0b2e 0x22342cb81d314ee 0x317c01c48f5852a) (w 0x2406d81850946 0xc7408f829511ea 0x24f4422888d0866 0x2406d89f28073))) (q (q (w 0x2ac2b68a770866 0x56c0ab8a23047a 0xe416382c503a6 0x13c2e28845111a) (w 0x4b4090811f127a 0xf42cb80730126 0x1ce054871c8073 0x1ca43748c530e31)) (q (w 0xe421780938d9a 0xc443418c9e8153 0x17cc2a184190882 0x1ee40e8895b024a) (w 0x16442c6839319a2 0x10bc2cb84c11506 0xc762cb8cac825b 0x327c6908d1506a1)))) (q (q (q (w 0x23c0658caf02be 0x1c642f982210432 0xc7409286db0dd2 0x10c438a859704e6) (w 0x10bc01e80a9025a 0x248401e431d8072 0xdf427a44a3863a 0x87c3af87aa89eb)) (q (w 0xd4463783630e5a 0xf4366859709ea 0x23c398842f0e32 0x1afc14286db0072) (w 0x19bc37487311076 0x10bc096831d0946 0xe42188715007a 0x2a0c01e412d8152))) (q (q (w 0x128e4a1803c863b 0x16442c683111129 0xb140eb819f19ae 0x128c2e2c42f0b2e) (w 0xf401c80a9063a 0x32a449040a9825a 0x13d218ec03d0be6 0x20ec35f859d050a)) (q (w 0x1ba439587190e62 0xc74217866f0db6 0x2a601c812d0152 0x1a8c39681df056d) (w 0x1c5414a812306a6 0x24fc41d87190862 0x4b601c842f007a 0x2e3c18ecbc10249))))) (q (q (q (w 0x219440a8597025a 0x10bc41d861d0b92 0x10c449f87150db6 0x4b601c803d0152) (w 0x4b42608ad10eb5 0x2a449f82950072 0x2afc487412d807a 0xa543d482c503ae)) (q (w 0x48c2a18b3286a7 0xa5449f85c48947 0x1716420893289eb 0x23c49f83531076) (w 0x4b427a86db0e2a 0xf401c842f0862 0x274c092412d8152 0xa4416343539662))) (q (q (w 0x74598812509eb 0x165c054812d0e2a 0x2a601e80390862 0x2132096c1d319a1) (w 0xb1439486e904e6 0x1f1c0e9812d1696 0x10bc41d861d0b92 0x10c438a89430db6)) (q (w 0xf043b68bbc825b 0x1a0e217843112c6 0x4bc0af87270b8a 0x18d4047821f035a) (w 0x18742e687d70b96 0x20ec09684310e2a 0xe421789430db6 0x4b601e80a90d9a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,95),(14,623993719114188847510786392151),(17,9298023808193931911324),(28,1004415978279477342),(30,1004408281698082910),(34,66498447197157976790245524),(39,13825851535),(40,8818512056613516525702),(44,98416425255046),(55,136904768676044),(56,8966135548799832473746),(57,10552591572333918765150),(60,51680200966170),(64,114852675792886373519163437),(73,128657491706030),(84,8228067607675428610142),(87,1139543211842601133),(89,8228216246803560079508),(97,2176950012070290743302),(104,9150639005139001606187),(106,13356577678601401155658),(107,842259452384067718),(110,914332989407846546),(112,539802914745270831757384581259),(113,1076465869292830766),(116,69521425950599287017750662),(125,121508719665298),(132,211692274780946454),(133,3468384250458057949206),(136,1121530462466654360),(137,71032730835103358228185226),(142,1116992773347090489),(148,9335151511563211907253),(149,1687665),(150,9335056904081173061726),(169,108816532174566936611143750),(176,108202698242195238399959087),(179,851283145454321821),(181,1966286),(183,17531121683048928624328710),(208,41875144472763757057525538908229812372),(234,7969961830322925699225),(236,131954281685166),(237,1094498968963571890),(240,138554572914812),(243,18438037404183536125165574),(244,136355885326525),(248,14757656497436332810258),(252,846779546430816403),(260,1116998267013128251),(266,7626502961104250170341420817875020),(267,126034796609696959604080660),(271,51680200933398),(277,981902378725490711),(278,11437526296992653131814),(319,14020088512500382261301),(323,1842040971433844776),(324,76473745663672971553325268),(326,37478951172067865624117276),(347,61483813145229706234866594308866588698),(358,26374471756),(368,35364253437550236529123334),(369,8929066404873044705419),(374,69823804979453883109982342),(375,238047421874214),(378,9187559539076997996711),(380,8671005664617938149581),(389,16175055023),(395,8670987648569691291822),(398,9335137999661194150056),(400,70730351788228314701971594),(401,1053963822531436699),(408,1630361895557636173),(410,1071985919098724522),(418,589330187723301517027263463559),(420,127005875363990),(422,71939609680754869359984774),(423,113813011087502),(424,16913465473),(425,1085473625619103904),(428,626468692498521012173263839370),(432,6936816844682566351526378080387078),(434,481935743771074589),(436,128646820257835),(440,977399328853729337),(442,1094498968963309715),(446,6604510890821396422682),(448,9187550532425552830630),(466,128655343083563),(475,70428415494743934782554318),(481,136353804386393),(482,100613904646191),(483,136903762043084),(484,119311441690777),(492,139104932708545),(493,287236849347507371761057022026),(498,9335115473419337556156),(506,15772401870),(510,8781713157805120503947),(517,1135039063399309484),(525,138553297944732),(526,9335110969269954388122),(532,48384350666777),(540,3357685765567091392518),(541,4206317070397085155368),(557,9003105614086855344295),(562,1089998668676251814),(569,891425031574052344718489354278),(582,41875712501565594377366083961204605096),(583,74962256325246109491724454),(593,9335147007963584495797),(603,3947873480190435123238),(604,71939757254709658328088714),(606,4612194985114302054440),(616,9187564047073665220781),(634,106115422855328),(663,1139543212849340589),(665,1139543211641249949),(667,1139544311555875029),(668,9335174031210683621558),(676,136903694917813),(678,71335294344913888814252206),(679,626472622208523650349258932396),(680,9298262511619103187123),(686,513466439257718860),(689,1139544311555596466),(702,69290938346567771454956415572857290778),(713,486447588594540586),(714,28992077918),(719,9003105606937009897652),(723,200662080110598),(724,71939720181062681064751242),(725,216055242899462),(726,1040455773166624934),(727,136905574113449),(728,8781442908838840983698),(729,1139544860841803964),(730,21139677226),(731,3449143),(732,3481969),(733,19260629030),(734,3547451),(735,10589007627788848300124),(736,1121529914053157045),(737,216057524879400),(739,3383643),(743,1048602),(744,100061396983850),(745,76473745663668571493073049),(746,851250704625967126),(747,940910600227007778617708871740),(748,18438258805648117498970122),(749,9335151499467107565724),(750,8228094636420488282251),(752,199564514902054),(753,8781496958631842013354),(754,2711851),(755,132506990665904),(758,103916131229862),(760,3547439),(761,106115020071065),(762,74962256325246109492125894),(763,1445686270402904086),(764,2029367053930761338902),(766,3547447),(767,3383611),(768,9003074078441485598784),(772,1116998270905163831),(773,106115489980585),(774,136355885244595),(776,4722911482203211309112),(777,576512433712463894),(778,3547457),(779,4722789852024635015190),(780,127005875314838),(781,1441220604597854264),(782,157236001693722),(783,3394610777814538313753),(784,27381104716),(785,13651113095330943262802),(786,111829918476942290041921591),(787,9187577560622870315190),(788,3984978658960616013862),(789,1103511113872875695),(790,1508763056686776390),(791,70374046384198),(792,3514703),(793,1544798451580813394),(794,3449175),(795,284758853980834210783664201807),(796,3514711),(798,100616991932510),(799,2842939),(800,2842911),(803,3514715),(805,1544791853705740358),(806,1139547611231821993),(807,1292566082363998234),(808,968374537145409671),(809,132504104689837),(811,972895731105456151),(812,3481959),(815,3984978658962427994150),(816,74961998034795331998515350),(817,32342381650910975959195695),(819,8929264565456209346729),(820,37480832969660159670714408),(821,134706416558269),(823,138553096110173),(824,38690090763120168722120729),(825,623994324130717185555184304282),(826,1139547611231699154),(827,24897773610),(828,287236849716500806075570077743),(832,284755831186615783449415794710),(833,56829628885998840697637327683319963670),(834,9003105606939157643476),(836,3449209),(837,3449191),(838,11806492703664504242205),(839,23287824478),(841,4612231017210527318076),(842,4722848418613416312911),(843,70375052943420),(844,4722789854223926706202),(845,27918336094),(846,28186771550),(847,28455207006),(848,1085498366912733360),(849,8633923006042299809964),(850,1085496717980688557),(851,69520097501235421798391855),(853,117657945169943),(855,8486186851289478258711),(857,1116976274834137143),(868,1134992872366907451),(869,4908892835657731691631724427624587),(871,76473339799274552521515208),(875,117659959230487),(880,9150620988537844391975),(905,1139547609419579561),(935,1094502817254269082),(936,3383583),(937,576512433712496662),(938,176477924704278),(939,1085473625686253728),(940,2941231),(942,136354877808745),(944,157788509052988),(945,157236270161942),(946,95668988403846),(947,103366643826715),(948,93698687838172068329078806),(949,12482994203),(951,134705141162158),(952,8781690611216795689130),(953,1121524414548639913),(954,4464634545523806421080),(955,27717009502),(956,1292563332980850710),(957,4722911482202540408888),(958,38689869460746878073749542),(959,21542330410),(960,8966176069101918003375),(961,1071978770997010503),(962,1089992620221554834),(963,74962256325246109491986630),(964,8707854111270720045196),(965,3547423),(966,1058448728514674830),(967,1360143716006092842),(968,1360189902138351663),(969,1360190454108643355),(970,133603213631638),(971,100617059246215),(972,576517383460937775),(973,8781650092015765217415),(974,103366643761179),(975,1094478076094898346),(976,28723642462),(977,423364206314962966),(978,12282380311),(979,8191322754810400415879),(982,166033436925999),(983,1094477525801844870),(984,981878737481195666),(985,1062978716488294539),(986,134154512908402),(987,88521223381056),(988,139104396075240),(989,136904768675993),(990,1139547611231568050),(991,9335137999664885547210),(992,1121530463808848073),(993,3481935),(994,132504104542368),(995,3416379),(996,2580767),(997,136905507012789),(998,16913006721),(999,102814874558598),(1000,3121499),(1001,378344153630998568),(1002,76473524208164645364777099),(1003,3481903),(1004,2810143),(1005,5132034008455146133830219586699419),(1006,601710798849949524908637053062),(1007,20335034462),(1008,126456051392551),(1009,29058523174),(1010,23018725414),(1011,869298093920985248),(1012,1139516820342284448),(1013,1040432131183337622),(1014,139103053766856),(1015,3416445),(1016,3514655),(1017,136905573982361),(1018,1121529912374952103),(1019,136352328237113),(1020,869293696008708268),(1021,106114953126063),(1022,139104933011672),(1023,106115422896301),(1024,1139516821147631770),(1025,103366643826827),(1026,842269349062525062),(1027,16107184253),(1028,8781708627814328426662),(1029,1062978718233223343),(1030,14899863727),(1031,132504104698031),(1032,1139547611231699122),(1033,1094504467595583658),(1034,3416411),(1035,136352327803005),(1036,29058351126),(1037,1139547611231748312),(1038,136352327802993),(1039,43435675926554),(1040,16644055165),(1041,16644055153),(1042,1139543212849471664),(1043,16644571265),(1044,1085494517078286505),(1045,65893393987040003142942866),(1046,1139543209829310624),(1047,8523265060698026549423),(1048,1360190454109519919),(1049,136904768692437),(1050,128650578813027),(1051,1085498366912831664),(1052,116560246309013),(1053,14631010331),(1054,8781519474430888452238),(1055,8590704662),(1056,16644964481),(1057,869297544702107818),(1059,1085498366644265136),(1060,1071985917487980717),(1061,132507124498537),(1063,139101979648157),(1064,3449203),(1065,986391133537132696),(1066,1071974922706862215),(1067,986406530055766216),(1068,38690090848697360352739384),(1069,999912928475013255),(1070,8633918497494601515146),(1071,1071983720074371111),(1072,12802616916633994494044),(1073,32340684347767820887670790),(1074,3416435),(1075,35063091988392191936053318),(1076,24897773606),(1077,13651113095330943262770),(1078,226507985788988),(1079,6899884008972030058543),(1080,1121528814340243657),(1081,24360902698),(1082,2580783),(1083,133605830926517),(1084,108202661326189092844003375),(1085,1121528814205788361),(1086,30790016974870),(1087,1071985919098314891),(1088,157787099717679),(1089,71939757236704607076925582),(1090,1966159),(1091,1071985919098216587),(1092,8486344547653704319144),(1093,118209782145162),(1095,9335174031210683580598),(1096,131955221282874),(1097,1058442130840731787),(1099,139102985822269),(1100,11585037213481465954351),(1101,9335052420824927125704),(1102,70375052861465),(1103,139102986346675),(1104,35063091961341453690814502),(1105,12765628835850292445195),(1106,3481963),(1107,98967926169768),(1108,139104060407989),(1109,1071960626908471438),(1110,932341341543014539),(1111,11585073225236054728730),(1112,109411771653779054783848495),(1113,1634839654044090394),(1114,32644945066126123295170586),(1115,3416427),(1116,128105185681579),(1117,1103514963975757970),(1118,35063092006408789468790858),(1119,132506990731465),(1120,4722830405312002252842),(1121,1099011915781652655),(1122,1139544860908855483),(1123,14020088508102268911676),(1124,108203104088588605979025455),(1125,8590581786),(1126,121510599164104),(1127,8781496958631842013357),(1128,9150670558927857172680),(1129,16175055055),(1130,927843788289327131),(1131,119311240364231),(1132,10469466139),(1133,233104854622302),(1134,995398333932773533),(1135,76473708734137883092770989),(1136,1914089222441615402),(1137,9335052420824927109274),(1138,19260629034),(1139,16040878255),(1140,9335169527061367193780),(1141,131956025802831),(1142,1094477526070509718),(1143,16712106089),(1144,1094477526070542490),(1145,869297544030929050),(1147,139104060383445),(1148,824256599484997767),(1149,9039899997201130422428),(1150,977398780709625990),(1151,133605831188693),(1152,1103514961828012178),(1153,157236001456153),(1154,1094498968359362743),(1155,100617461874835),(1156,70373106745400),(1157,119857237680263),(1158,4722789871818260496410),(1160,1292566082363932698),(1161,3210003717241516040217),(1162,70730351792736862400528588),(1163,8590680123),(1164,1135037413930541228),(1165,8892402629997260972201),(1166,13356005721448725102666),(1167,1121528814340202672),(1168,106115489833113),(1169,9298244511517399384285),(1170,134702725243050),(1171,1288081174434127894),(1172,9335169527061703000269),(1173,76171292834334579537576138),(1174,1099011914909311159),(1175,517963990832963609),(1176,69521462808054238968660102),(1177,70375052623894),(1178,8966176068551893532811),(1179,8892402627248079167657),(1180,1035925232752582790),(1181,576512435457318934),(1182,100616656593031),(1183,106115422724249),(1184,4722929496601989464156),(1185,139101174210713),(1186,15772401871),(1187,8966176068551625236614),(1188,76473708765689469166059693),(1189,10551960980966120595481),(1190,136905506881749),(1191,132504104698025),(1192,1950088878576943126),(1194,69521425955105635693084872),(1195,623996742240588306150480822446),(1196,1035928531555958952),(1197,71939794188743396533059756),(1198,13208413754460270772294),(1199,136905573966035),(1200,15772475614),(1201,136904701575337),(1202,1121529913046130869),(1203,8781690634858375987335),(1204,1121530463808970968),(1205,1139547611231781084),(1206,19194413147),(1207,76171514204273412018692263),(1208,1121529911972389045),(1209,824256600088977543),(1210,1558296054712582203),(1211,9298276039463033012434),(1212,16175161566),(1213,132506990272685),(1214,139104932831445),(1215,9150670557828278436040),(1216,71939794188743398680805580),(1217,12953452605),(1218,38689094629935189986861085),(1219,851278747542053002),(1220,136905372827879),(1221,1441222253865263129),(1222,12282380423),(1223,16107184193),(1224,68725785501725),(1225,1414163272303001629),(1226,157236471717913),(1227,1288079527045947421),(1228,76473708761184222754480328),(1229,133605831123122),(1230,132507124637869),(1231,16175128798),(1232,15503966415),(1233,1135039612953878729),(1234,9335151511563212128460),(1235,1630397080600928330),(1236,2596457946922180315549132560752669),(1237,12765709907790410670109),(1238,119861331779735),(1239,70375052943416),(1240,4929066279031579845472555744329754),(1241,134156726722611),(1242,1288079527045734425),(1243,9298280541963685781725),(1244,1139540462862344379),(1245,8855491099955487432747),(1246,100617260769449),(1247,8966117537150907105427),(1249,100617260572810),(1250,132506923172013),(1251,1085464278964977830),(1252,12281339927),(1253,132504104689824),(1254,4722789854223926640666),(1255,1080970025119318176),(1256,12953321533),(1258,999920078253801499),(1259,9335174027361318961352),(1260,8892402629447505019053),(1261,1558314196654506013),(1262,1139543212648267957),(1263,139103053611165),(1264,3039579),(1265,9335137999664952606893),(1266,132506721845423),(1267,73148203422957272563351750),(1268,1085494518957662409),(1269,9187550532427432255689),(1270,1085498367919333575),(1271,102816283992218),(1272,1094504467595583690),(1274,1085496717980950733),(1275,8523395679932775022793),(1276,8670960626972128403595),(1277,10588949045255738941466),(1278,1071983720075436198),(1279,1139516821147566234),(1280,19193847863),(1281,73450951463264434129682638),(1282,8929066404872709161106),(1283,968390481809039495),(1284,76473450479736795956920521),(1285,1139543212648243401),(1286,42041764581562445830645806811278049468),(1287,846779546028187787),(1288,1058449279075721355),(1289,344407132515148118647215148768832901570774),(1290,8389140539),(1291,1657454963591094376),(1292,70729097265498520244568235),(1293,1139539910891774106),(1294,1058452027854921882),(1295,579423041886100374585972310154),(1296,4908922547125590342974219367334092),(1297,133603213631654),(1298,7969948301930314039449),(1299,71939646596776408078729384),(1300,1139544862318362829),(1301,1085496717980852429),(1302,11585037196439035723823),(1303,1099011913835569335),(1304,136903761952921),(1305,1121528812863652044),(1307,9335124487215729164461),(1308,139104932921525),(1309,1139539913106481325),(1310,1139547609687875765),(1311,1090000867967975594),(1312,8929070911221921120426),(1313,4722888963654916227154),(1314,842273746773524627),(1315,842273747780214938),(1316,8966189605742343676070),(1317,1139539913106366621),(1318,136905372663977),(1319,139104932995265),(1320,71939646596776410830545111),(1321,136905506881717),(1322,100617059377302),(1323,9335174031210750632136),(1324,139104597278893),(1325,1139544311555645621),(1326,9335174031209609765079),(1327,1441220608355999797),(1328,1094478076094898330),(1329,1121529911972421813),(1331,76473745663681218024734920),(1332,76473745663681217957617864),(1333,106115422879917),(1334,8966153550553756844200),(1335,9335174031211019157681),(1336,1044962122311327951),(1340,9187564044322335940742),(1341,1139547608614011033),(1342,1139544861915447469),(1343,76473487157030168680571050),(1344,1139516821281800360),(1345,139101174472872),(1346,995415378108162204),(1347,1139516821147631786),(1348,819750800968704143),(1349,13577925168706454691948),(1350,121510599155912),(1351,8966117537701804040339),(1352,1121529913046393045),(1353,136905372786904),(1354,1139543212648243404),(1355,1288079527045980215),(1356,851282596369686674),(1357,1085498367919268013),(1358,1085497268072095913),(1359,13651712129607257440306),(1360,15503941839),(1361,100067437764751),(1362,66800641758581733673107611),(1363,12618090910408166268950),(1364,8965964399367460831366),(1365,232760536037143348928926007322),(1366,71937949244090909535092874),(1367,139104932790453),(1368,1085497817962127548),(1369,1139544311153000629),(1370,1139544312226742453),(1372,1139544858761240749),(1373,1135041812513890484),(1374,1135044011537268916),(1375,131953543487662),(1376,13624508557),(1377,104575551798932480008347677),(1378,931005870027791523546487750760),(1379,116009685147786),(1380,8781713157803979694219),(1381,846779546028163211),(1382,139104395583661),(1383,9334894775044209442970),(1385,1058448728716075162),(1386,8966189605742276329642),(1387,102816485294234),(1388,1139531114798727325),(1389,133605831155925),(1390,864776900630986900),(1391,8892402596458196713614),(1392,1414180314800414770),(1393,981904030141407378),(1394,69520872399639044158505094),(1395,589330491615048968907691212942),(1396,15973671119),(1397,1139544860908757149),(1398,8781695141208057569449),(1399,1094478076094881962),(1402,139102986313901),(1403,1049465169229701254),(1404,1121529913046163637),(1405,1040428282691272873),(1407,106115557187752),(1408,103366643761299),(1409,74962293218733706819772616),(1410,29058523178),(1411,66498447071048940483936394),(1412,19193880605),(1413,9335124487216131694765),(1414,1139539913509036205),(1415,1085498367919268015),(1416,8781492448434943377550),(1417,586850076478099532079491612810),(1418,15503966383),(1419,1896072624640639014),(1420,1085498367852011693),(1421,120409073868934),(1422,132506722099376),(1423,1080994218401956011),(1424,1139543212648366256),(1425,71032730812578761746538634),(1426,1058473471284658342),(1427,842268248611438731),(1428,9335151512113303224497),(1429,16175194339),(1430,1139547611231781052),(1431,846779546162536602),(1432,106115422920864),(1433,9335151511563211866284),(1434,626471413208682846405227020459),(1435,8781708649256550097071),(1436,131956026753114),(1437,8781654582419776725158),(1438,1085496717980590253),(1439,1121530463741853863),(1441,1067475718978773158),(1442,589330187723269991831885406374),(1443,1657391190910009447),(1445,139101174456496),(1446,1121528814205739184),(1447,1121528813870096557),(1448,9150670557825929183400),(1449,1139547610761617589),(1450,1121528814339752105),(1451,1085498367650685097),(1452,1004422028345139366),(1453,1139544862318485692),(1454,38689611206327097360867375),(1455,104576031423286146071388186),(1456,40213812376413816909377341111314006216),(1457,13355929156955920621615),(1458,1094503917571219657),(1459,9187550532427431927977),(1460,2842927),(1461,981896331680506002),(1462,1076488417939357864),(1464,106114617516192),(1465,1089987120784113843),(1466,134704335896755),(1467,15772401839),(1468,134702456807590),(1469,139101174358189),(1470,1071953480082833547),(1471,1089973376687440038),(1472,129665079103057033033113629),(1473,972895727750684807),(1474,1085498367583584425),(1475,1071984816164249742),(1476,127557711364185),(1477,6936818041062713122950),(1478,1085473625149415592),(1479,132504104632497),(1480,15772377295),(1481,19193782298),(1482,19193880635),(1483,128105386942614),(1484,9150688559029829476539),(1485,9298276039463032750258),(1486,13208386729564038815782),(1487,129207314800782),(1488,130304812941480),(1489,139101174407344),(1490,71939831077705953421156518),(1491,9187577558970112794791),(1493,599232499111751435999570624679),(1494,72846562335905072721289382),(1495,132504104591533),(1496,12282093703),(1497,9187577558970112794774),(1498,8929296117045168758982),(1499,136904768463029),(1500,1121523862846480534),(1501,76171182144862937689718954),(1502,12618662937388286410774),(1503,13355924648408021327914),(1505,981870491076845706),(1506,121506840666264),(1507,846779545692528779),(1508,846779546229465235),(1509,70729281732942006387622062),(1510,66497856779740532003995788),(1511,118209782366361),(1512,132506990764208),(1513,6899861494274374975636),(1514,15973703895),(1515,1085498365570318505),(1516,76473708765689468830515373),(1517,1139541010403442861),(1518,842273747646120104),(1519,106115422871725),(1520,1135041812513841332),(1521,9298249016208954138736),(1522,869298093920968871),(1523,8043694750228364476572),(1524,113643749955257346237980728),(1525,1058449279075877039),(1526,8523418192982236782734),(1527,1094498966211616915),(1528,1099011914909573335),(1530,6899906535768945041562),(1531,109413689245831),(1532,133603213631623),(1533,842273747176325270),(1534,842273747176317063),(1535,8191349782456284315798),(1536,9335151512112900571313),(1537,8154424767462272884882),(1538,106115489824920),(1539,932356187030143111),(1540,8781492450084345192587),(1541,8781501455634198216843),(1542,842270998262898835),(1543,846779546565165203),(1544,1058470170803429546),(1545,8670987630975357599883),(1546,626472622208523650349258932401),(1547,76171182144862937689759914),(1548,118209782366355),(1549,127005875388591),(1550,1040434330542112918),(1551,869297544433631403),(1552,9298280542513910939817),(1553,8671010152272834715817),(1554,71939166783244619765596315),(1555,1139513522210095258),(1556,846779546028318867),(1557,139104933011688),(1558,199568541573167),(1559,233653402034223),(1561,119857236893723),(1562,1288149350665142331),(1563,287236849716500806075570118703),(1564,122610243788823),(1565,1292596872448065586),(1566,579421830598534488294473220143),(1567,119860592730187),(1568,72846340961487379959759016),(1569,1139543212648317098),(1570,1139544861982597307),(1571,75264524642109965081100456),(1572,837755298705260571),(1574,50031738871850),(1575,139101174407328),(1576,463922442357039126),(1577,58829979476015),(1578,1085495069049110694),(1579,1094495120403939478),(1580,1094502817254269129),(1581,3154427926),(1582,11806492703664571342873),(1583,1135039063398908045),(1584,118207768879242),(1585,134703060787329),(1586,1139540460647669941),(1587,11677253654),(1588,136355549028417),(1589,2342934),(1590,1292601818639646749),(1592,10200997911),(1594,837769598330101899),(1595,134702188298408),(1596,1076485117055426698),(1597,8744797145060078903469),(1598,8781442908838773768327),(1599,8781708649257690808459),(1600,100616455266439),(1601,837770148085809267),(1602,13208337187768711438383),(1603,9298262516566905512115),(1604,139100906021032),(1605,1914089222441812010),(1607,136905574195431),(1608,1085498367852257456),(1609,9187573052624927580329),(1610,4612194984015730294826),(1611,1085466478122492072),(1612,132503232192687),(1613,1950127362490720312),(1614,1139514622124392616),(1616,8892402629446632841386),(1617,50031806079026),(1618,8966135553199758000274),(1619,1035927981732978822),(1621,106114617417881),(1624,3468258134273986609174),(1625,1085473625216540847),(1626,72846562317888475188486278),(1627,66526762246199),(1628,1049465169229701263),(1629,136904768585881),(1631,1139547611231649980),(1632,38689869402176441069002778),(1633,9335174027911947329752),(1634,13872496542763753201720),(1635,9334894773395344654475),(1636,29058785306),(1638,265739868960014362),(1639,1139544311153205436),(1640,139104396075184),(1641,11142315362309506523183),(1642,119859250946183),(1643,1071985917487882413),(1644,13651108587333000773682),(1645,626472924403067052012930293960),(1648,1139543212647915689),(1649,1139544311555612853),(1650,118757524668439),(1652,1094492919233421465),(1654,38689869460746878073782314),(1655,8929061901823508865193),(1656,616566985941803192001534238888),(1657,28790415415),(1659,9335137985368885264541),(1661,6899906535768945041547),(1664,76169411027718040785748122),(1665,770167216481288214),(1666,134702188167317),(1667,9335169514413695025309),(1668,130304678666394),(1671,1441222253865263145),(1672,8966189605742276354218),(1673,8781708637711678005421),(1675,1121515068699803817),(1676,8781582520427289559175),(1679,1121528814339891369),(1681,106115422855322),(1682,128105387016361),(1683,8892402629997260775591),(1684,28790448157),(1688,1121528814340243625),(1689,1139543211641364653),(1691,9298239962829606625341),(1692,981870491076804751),(1693,569517707998579937309006938246),(1694,9335174030110232346781),(1697,76473745542053789032677545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572502,get4 s2572502 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572502 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1408a801d0561 0x20fa2e2c5970596 0x17140e9872b0b3a 0x1b6c38a8731011e) (w 0x2a4090811f025a 0x2a601c8431007a 0x200c06f412d8c7a 0x74442045c584da)) (q (w 0x1cb40fb85d3024a 0x49c11c81df056e 0x205443287d7035e 0xb1458485c90b9a) (w 0x1afc41d87191506 0x349459042b79286 0x220412e872903be 0x2d2c16286e904e6))) (q (q (w 0x174e2e487c703a6 0x15b46a1815b1695 0x1c9c09883610782 0x2440048683003e) (w 0x49c0af823d00fe 0x29ec0d781ad064e 0x18d43eb85d31082 0x24f458485cb0b9a)) (q (w 0x4b415b8121023e 0x1c5438c883b0d7e 0x10bc21889430d9a 0x7e01e80a90072) (w 0x762cb801d06a5 0x32c2098c1d10589 0x8f411c807f03be 0xa94065812502ae)))) (q (q (q (w 0x248416586e904e6 0xade2f98115127e 0x220416288490e51 0x7409286e903a2) (w 0x19bc1ef83030b2e 0xd7c1b1872d12e2 0x43c2e4881513b6 0x1cc415b86bf1076)) (q (w 0x16743958d1f0e32 0x1c54398812d06a2 0x10bc054801f0d9a 0x165c01e80390862) (w 0x165c5288962803b 0x11f46158b7e803f 0xa546024039827a 0x2a62608a9c807b))) (q (q (w 0x27c2096c0ed0b21 0x256215bcad50332 0xd4e4b281f7087a 0x55c0ad8a231579) (w 0xe5403d43618242 0x1a1207ec0fd0206 0xbfc5b645d395b6 0xf52341cc2b0ffa)) (q (w 0x30ac3fe8adb090a 0x1d7e16c84288eb7 0x256a3b6c1231291 0x45a3d4c4dd0982) (w 0x6407447ab8526 0x412422c23d077e 0x213615282c5033a 0x223637980cb0e49))))) (q (q (q (q (w 0xb1244ac3a70a51 0x48433348f58542 0x222632988888ccf 0x3082487c1f31795) (w 0xa9c098493d8242 0x25260e885088263 0x338c0928953899e 0x137c52786611656)) (q (w 0x2ae459946618b32 0x1ff44d6852092e3 0xa9c53e49c18a76 0xefc17d83d693a7) (w 0x14ec59f43bf8772 0x25640ab82c493e3 0x55c5ee49f38472 0x28d65a5823b047a))) (q (q (w 0x23f2528c1d31709 0x75a1d6c017075a 0x2fc37341d7833e 0x241a532c6b711fb) (w 0x640a549078122 0x25645d58b7e94e7 0x1cec5f1886a94eb 0x7444e24a778e86)) (q (w 0x29ee25a8940938b 0x28d253ec1850011 0xa54163856d0156 0xc6618c8008956f) (w 0xc8a3abc2a50ead 0x69462f43238666 0x7620f801c9573 0x2c9a20fc4df126d)))) (q (q (q (w 0x139415b493781a6 0x220e2178882856f 0x7a568c4ef1a31 0x1094451401f88fa) (w 0x1db6527876c884b 0x87a451c0631791 0x1694160421f8856 0x2bc62408cf095ab)) (q (w 0xd62579c5971675 0x293c49e4359926e 0x2bf60918bd8927b 0x20fa213c4271329) (w 0x2a94137442b8856 0x220e2738882932b 0x350a211c42316bd 0x48401c4aa58242))) (q (q (w 0x108621086808073 0x13c2340c4c70fb5 0x29dc39a47db869e 0xb4c50f4a778e8a) (w 0xc86190837b0712 0x256250fc1990249 0xf52593c58d043a 0x2afc1624b3b8a8a)) (q (w 0xc641fd4b418546 0x2d260c981888633 0x211611d8b731089 0x1ab25afc4b50e51) (w 0x19bc3494b6f925e 0x1a4e397872d0e62 0x4925b9c2a10249 0xd860cd828f06c2)))))) (q (q (q (q (q (w 0x8641108af10ad1 0x1e843f88c349753 0x11c41ae87d29757 0x2f060d18bba8fa7) (w 0x123a5e4c1fd0011 0x7c25e5c14109da 0x2f448140018002 0x1236246850483e3)) (q (w 0x2f661e2830b0d99 0xb1a5f1c4e90955 0x73c1654bf396e6 0x2dca618c6cd180b) (w 0xb2c16381cb038e 0x1f9e15287e696e7 0x492625c1411759 0x9941fd4c5f826a))) (q (q (w 0x2dfc0ab8a7498df 0x9744d98ac298e7 0x33ba2e3c5ff0b8e 0x71c16245ff8242) (w 0xa144c949b3854a 0x323606588ca9327 0x1ca24fbc9f705a9 0x2c2435b4c9f92f2)) (q (w 0x253c4444ca98dce 0x26f64de8958995b 0x6fa657c1df1131 0x13bc0954b45968a) (w 0x2f64395863d0b32 0x2f660fe8c188c7b 0x2e2e05080611715 0x2f7411c81b304d5)))) (q (q (q (w 0x32c609a8b7c9833 0x26c292838f077d 0xefe1b98a8f0402 0x24b4652858707f5) (w 0x9b4138843f006e 0xa745674cbd926a 0x4d45114ccb84de 0xa6414e812519bb)) (q (w 0x32f266fc17f0f3e 0x5e45674cbd83fe 0x1c65e41799996 0x32f65e4826c959f) (w 0x13a463fc18318fd 0xd5e27783569997 0x2c2673c36b0a49 0xd8c66c40b18232))) (q (q (w 0x94612882c099b3 0xb52675c11b0201 0x73465849999332 0x310c0ca8afc9963) (w 0x4d40df4cef8f52 0x33d627181cd19e3 0x1ea24bdc4c512f5 0x32f23d4cc43032a)) (q (w 0x7345eb4acb9596 0x227c1054bd785aa 0x33e617d80b4997b 0xe9e1d983a70601) (w 0x2fba022c11b0089 0x10dc5df4bef80ce 0x33fe47f841699fb 0x33262118cc90c91))))) (q (q (q (q (w 0x259e0a284eb12cd 0x339a685c17f04e1 0xdcc2944ce78a82 0x1b2a68ac2011a1b) (w 0xfda365c00701b6 0x36c1fd4d19862a 0xbf417b4315862a 0x2444589be85fb)) (q (w 0x346448a49bf8886 0x346e21b88669a33 0x2452116c12f0459 0x55c5aa4d1d870e) (w 0x311e623847518aa 0x2602572c17f15c9 0x18243694c558982 0x16842cd87468c13))) (q (q (w 0x1c4421187249a43 0x1342d44d258e82 0x1bf462886d29a57 0x16744d446d38026) (w 0x1bfc37a8707096a 0x4c38086b90df2 0x166c2ce87449353 0x20fe009883e8b37)) (q (w 0x314600980cb07b9 0xd7c696c7630c82 0x1b6c65b872e9a5f 0x1ab461f861e9a6b) (w 0x1e8230fc6db0e52 0x74c0924d3f8026 0x1e2c0658b929a83 0x35162118d438c92)))) (q (q (q (w 0x4c06082851555 0x24ea6a4c3071a8f 0xdf44d84d4b8106 0x5a46a4437d8026) (w 0x317404187549363 0xb4420b47558026 0x285437d4c5d859e 0x230600988c09a93)) (q (w 0x280c21e833919fd 0x1c2c6a2872899ff 0x31426a2c4010196 0x3324394468f8d1e) (w 0x73c3d686cc9a9b 0x354619c897e9a9f 0x354e1998cd70d41 0xe4c2408417024a))) (q (q (w 0x13742b58a530ada 0x74452981249aab 0x355e26e86a103a6 0x105c6acc3930ad5) (w 0x1f143ab8bf29ab7 0x245c6aa882097e7 0x18c69d48219a8a 0x208438c4d3b800a)) (q (w 0x3041be48218e62 0x91c30d437d850a 0x35761b982049aab 0x218625a88610845) (w 0x1f4646387d10845 0x148a6afc0130eed 0x192421a85bd195e 0x32c18384230cc6))))))) (q (q (q (q (q (q (w 0x32be009868e8cc7 0x1d32410c82102d5 0x2d7c3954d219a42 0x358626e883696bf) (w 0x1b6a6a2cd450e31 0x35126b1c0131a96 0x32ac6a44d6587ea 0x317420d83d7003a)) (q (w 0x359e410838d1aca 0x1c6248ec3071239 0x17bc3f88d69972a 0x35840e786cd035a) (w 0x8f417a823a9ac3 0x1cac2ce8d6285eb 0x358417a87190d5a 0x12a4256815f1a92))) (q (q (w 0x359c1e78d4519fe 0x317420b8a8d0672 0xe346b285970756 0x1b0a17ac7311042) (w 0x205400986951586 0x2e4a410c0130d36 0x4c3d087f11866 0x207463487008f43)) (q (w 0x1e9e17587a6903b 0x2aaa634c11d0581 0x30fc0b480c104f2 0x351600987290d7e) (w 0x35263948c3f12e9 0x358603880630a51 0x20546a44d638772 0x10046b2c0130d36)))) (q (q (q (w 0x2eae0098baa9acf 0x14dc20c4d6b904e 0x280e501843d0672 0x82638c80130411) (w 0x25fa542c2cf1509 0x150c092497f8982 0x4c4c286be9adb 0x35be23f816a930b)) (q (w 0x1ca438c86630e15 0xbd43fe82088cc7 0x1cc0b482608413 0xf74324878b0b7a) (w 0x1ce00982550196 0x30cc61a87c904c1 0xd7c039871d02d2 0x10fc291852103be))) (q (q (w 0x100418586cd133e 0x21045d540738026 0x1c32039c0731757 0x1c7a6b8c70f0b42) (w 0x14822d0c7230b42 0x166421f88c31aba 0x27dc21f4d5d962a 0xb44167852113ef)) (q (w 0xc2c33186cc9ae7 0x21046b34d758802 0x1c726bbcd751acf 0x148c21a8d7716ba) (w 0x18f46ae82050d9a 0xdcc6ba81291082 0x163425989df1ae6 0x82417a80730552))))) (q (q (q (q (w 0x1a82039c01304aa 0x2d7626f8a9d171a 0x7a46aecb8f0589 0x82417a80730a86) (w 0x35d6420883e9ae7 0x20826bbc3b900fe 0xd7c38588eb1082 0x20866b984011aee)) (q (w 0x1c224fbc9f71ac5 0x31423d0ccaf0f42 0x1e846b885a11a86 0xda436645a186be) (w 0x2054628871886d3 0x4bc1b481b10bd2 0x27a436687270db6 0x1a3c38447a18616))) (q (q (w 0x21043474caf8026 0x32bc475868f8026 0xd7c28c87a11082 0x150412a840113ee) (w 0xbd441089df082a 0x252409247a180e6 0x1c62475c9e9076e 0x1fc475835f1a5a)) (q (w 0x2104595894f0cc2 0x277c3d0863d0b32 0x160c0f485431042 0xbd4104840100e6) (w 0x16844aa40738026 0x10044bc8a851406 0xb522d0c2f500e6 0x130426e8a0d1412)))) (q (q (q (w 0x1e86009893a8cc3 0x21041dc807f1672 0x105420982a90cc2 0x1cc17a82090b42) (w 0x23ae3238c509043 0x20841af868f0e31 0x105420982a90cc2 0x82403984010b42)) (q (w 0x2e94281407385ea 0x18c1dd845308ba 0x23fc6738cb3040a 0x165c0e786a10832) (w 0x150c5ae84188b43 0x198c330c5410b06 0x10042d0868f8d9a 0x34ec29445a184aa))) (q (q (w 0x9542d0843f00e2 0x73c34745a1950a 0xe2420c86a11332 0x165c10484010b42) (w 0x16860398a8505ea 0x1684347ca0312fd 0x16865d58a8505ea 0x1492410c2a9101d)) (q (w 0x51c0318a9d0b06 0xeec2338015013e 0x742cb847705d2 0x18c4f683ba9277) (w 0x148403885290b06 0x165c4ef893b087e 0x192435782ee9277 0x314469689df13d2)))))) (q (q (q (q (q (w 0xda4331835f0a32 0x2084366801d1276 0x82417a84010db6 0x1c6412a85a100e6) (w 0x2ce44208d648d5f 0x35b2357c4010d5e 0x33442c681d303a2 0x1ab249dc4c11043)) (q (w 0x210400986db1a96 0xbd4154893b1242 0xaa4357893b1672 0x168610482f50b42) (w 0x106447f8c4b087d 0x1abe2cb81cf0d42 0x2a142c1866111a1 0x100435786cd0cc6))) (q (q (w 0x1a3c17a859704aa 0x16845d58a8505ea 0xc722d0c0730412 0xaa44a781cf1746) (w 0x1b341b48c4c863b 0x8242d08597063a 0x24ea039c2f500e6 0x1cc38c431d8552)) (q (w 0x168410482f5063a 0x2104646870a80e7 0x1ff40398b3900e6 0x351437d407385ea) (w 0x2a145018d508413 0x1cac42c8726863b 0x94c6b28a0b16ca 0xf0439786fb0d5a)))) (q (q (q (w 0x10541e48013104e 0xbd40398d6b13be 0x2d422d0c7190802 0x19a40a7812503a2) (w 0x176c45285431162 0x9cc140827d0c8a 0xce40608aab0846 0x1afc1b48c3f064e)) (q (w 0x1c2c3948a850832 0x15c4200830b0d9a 0xbd42d08073071a 0x7213ec01309e6) (w 0x10641eb86a1039e 0xe3413e8597150a 0x49213ec5a100e6 0x187c21f894f19c6))) (q (q (w 0xa061548401133e 0x211c6a48b691a9d 0xbfc4a982810b2e 0x105439483c905aa) (w 0x1cc1c6840104fa 0x9f66b382f50b42 0xa0654a84150639 0x1ddc1c186870429)) (q (w 0x1c9c3ae83270eea 0x10045018419130a 0xe341e085710a16 0xa0439588410e5e) (w 0x4c17a807304fa 0x19b450b858c842b 0x1d743ba87770a56 0xaa44ef8b650e4e))))) (q (q (q (q (w 0xa04420872b042a 0x1cc1e0827d0e5e 0x1c6400982f50b42 0x10fc1d18b14842b) (w 0x9740ef88110a4a 0x19240b485bd0d9a 0x30fc06084231556 0x14ec38587290d7e)) (q (w 0x176c13984010026 0x85417a853b071a 0xbd44ef871900e6 0x9f603982150796) (w 0x97c2928b810c0d 0x2124092815f0432 0x1ee426e8481095a 0x4c06082730a76))) (q (q (w 0xa044c782be8503 0x1bec06085c70c1e 0x4c139853b0d7e 0xce4199871907b2) (w 0xe3420084190bb6 0x1cc10a82f50a76 0x8541e589df04fa 0x1a5a039c2f500e6)) (q (w 0x168c38342158026 0x255a13ec8170e9a 0x1ada140c92d03fe 0xbd637286ed06ca) (w 0x32a218ec59b1a41 0x1b9c37986b718da 0x7ec0b981248707 0x3e446e826f07b3)))) (q (q (q (w 0x248c23c86e901da 0x137c5c2459b89be 0x171e5078aa88b43 0x20c4330c0130fbd) (w 0x1a1e03986e88cc7 0x4c3878cb70da9 0x4c69a86fa8d1f 0x9bc1ec826c8d2f)) (q (w 0x1a5c0a08a2287b3 0x3322357c9b70d0e 0x1a5c0ff886f0176 0x1f3438587290df6) (w 0x100437489b70d9a 0x2172357c6af00e6 0x27447646d58f5e 0xcc06b4707828a))) (q (q (w 0x1c62387c79f14c2 0x1a5439446af8d5e 0x138c62e8b028e9b 0x1abc21f88ff082e) (w 0x1b9434a86ec8eef 0x1d3434786f48fbf 0x10fc4bb835f04fa 0x1ddc3ef843f0502)) (q (w 0x100413e897706be 0x1abc21f88ff00e6 0x105c64c86a08d1f 0x23fc271868715f2) (w 0x1d3634786af087e 0x4c39387990db5 0x1b3435787cd0eef 0x26b411d47998e9a)))))))) (q (q (q (q (q (q (q (w 0x1f7c5268a6c8fbf 0x1a1c3cc81ff120a 0x1abc21f868f0e9a 0x166c3f3468f8e32) (w 0x10fc6598a51024a 0xe241c988ff0a4a 0x73c27186a1082e 0x7ec092459b80e6)) (q (w 0x137c52886530d46 0x1e4c1ee46a18526 0x1a6c34f88150fae 0x25dc1af83510d9a) (w 0xa4c350843f11fe 0x1a3c2cd84010d0e 0x1ab2350c0130836 0x1abe00986db113a))) (q (q (w 0x4bc0418d0304dd 0x1c9c36d86ad01da 0x4c49f829317e6 0x166c4db86e90d9a) (w 0x1a3c20d86a100e6 0x26dc3748293195a 0x106c039859b0d42 0x23b22cdc7190d1e)) (q (w 0x28bc09e868f8762 0x13b409c83808d43 0xbcc0a184688703 0x35c2e3474d89da) (w 0x13b45b340d7941e 0x1e665af87308f27 0x24123f3c9370249 0x5aa40bc1ff0fbe)))) (q (q (q (w 0x4c65b459b8b36 0xce4199880a9063 0x271c09b8cb490b3 0x13a44bd8125039a) (w 0x1c0441886de90df 0x195c11746df8e8a 0x1c9c36d87f712ba 0x9f434e868b0b6e)) (q (w 0x9f636f872f0026 0x9f43fd82930bc5 0x10d40ef81fb10de 0x23fc1c68a2f0a4a) (w 0x216420b83890726 0x106c0c084e919fe 0x255213ec6870b36 0x2e6a32bc389071a))) (q (q (w 0x9b41388297094a 0x1d1600989ae8dbf 0xd44437c7770d99 0x227613e859b19fe) (w 0x12b40c2888b0f29 0x1294077879e91a3 0xce419988d10dbe 0x106c32b84170502)) (q (w 0x7fc2cd8cff18ba 0xe241c98a2e8503 0xa041d8823a8caf 0x33fc32b8957145e) (w 0x9f444e81ff0b36 0x14642b5427d8d0e 0x201c398428192aa 0x25e436687770dbf))))) (q (q (q (q (w 0x1dde2cd8cff16ee 0x201e20b83c71ab1 0x1aba3b3c1fb0ecd 0x201c42c801d0f9a) (w 0x166c13e80730dd2 0x3b43ab40738eee 0x355c6ad4757943a 0x20dc5318d40913b)) (q (w 0x165c3ab889d0746 0x201c42c886e8eaf 0x1cc34387570dbe 0x33fc13e841b0eee) (w 0x13746a940738b36 0x27453e84ae8eaf 0xa063ca8281151e 0x12943cf80ef11e1))) (q (q (w 0x106c2cc8281102e 0x105c199833918ba 0x9f467f80730cae 0x165c46840ef8b36) (w 0x105c19c833301de 0x1cc2cd86870cae 0x20c009861280e7 0x9f63c5866481df)) (q (w 0x296c140c7fb1695 0x1a1c34b859911ce 0x267c0b5441780e6 0x13c452d8d5c8837) (w 0x1cc14a8599087e 0x1a1c34b84170836 0xa544158a86882f 0x1296009890c8837)))) (q (q (q (w 0x1a5a1fac3f5082d 0x105e0398687007a 0xa022cdc295101d 0x105c00e859b0946) (w 0x1cc3438697052a 0x2e3c5a5428187ea 0xa0416388dd03f6 0x1cc3438697052a)) (q (w 0x105c42086ae882f 0x1a5c3438281127e 0x178c0fd87fa8503 0x165c14a8181150e) (w 0x146c2508c44882f 0x105c00e803c8b37 0xfd403986870d2e 0x7ec3fc403d8502))) (q (q (w 0xa540c08a870bc6 0xa5446e82c6882f 0xc040ac801a8c27 0x160c29083a30762) (w 0x27fc027859b1302 0x49416382eb01da 0x105430981fb0f5e 0x105c14a8a1113be)) (q (w 0x165c140803d06b2 0x1cc343869707ea 0xa061c68d58807b 0xa740b5864d0249) (w 0x1a1c14085db0532 0xa06039803d0a76 0x1ef2175c4dd1a61 0x35bc2b343598746)))))) (q (q (q (q (q (w 0x277c29d8415078e 0xf6039803d0502 0x7a453087b10f3d 0x2cac140cd15125a) (w 0xcc3cf43f58b32 0x116c511403394c2 0x1c1c00480330b0e 0x1a1c2cc81ff00e6)) (q (w 0xcc0044417807a 0x13c4496865103d2 0x16640ff8417087e 0xfd601e868707ea) (w 0x34544df845901d1 0x1c1df83730122 0xf42cc83f5000a 0x337c44588ec81d3))) (q (q (w 0x161c35043f58282 0x105e0ff8803198e 0x1b543ca809b01bd 0x1c1c1fa8c65082e) (w 0xfd632b84190672 0x3a41fa843f0501 0x3a601e868700e6 0xa0614f8bf90e1d)) (q (w 0xf4039868701d2 0x1bd43b0810c81d3 0x4c3a943f58026 0x1bec2ea8032882f) (w 0x1e5403f809d0012 0x2f3c009881d077e 0x1a1c074897903fe 0xccc4684033807a)))) (q (q (q (w 0xf432b84190672 0x1a1c01982810b2e 0xce01e807301d2 0x184c0ff8bd90835) (w 0x1a1c0ff80730066 0x1f7c3fe4033807a 0x1a1c29d81ff145e 0xce039803d0066)) (q (w 0x8fc328809b0011 0x1ce009810c807b 0x43a074c0130735 0x4c1ef410d8026) (w 0xa0600983dc821f 0xe821cdc013073d 0x4c1ce439f8026 0xe8600983e0873b))) (q (q (w 0x26421a1c0130685 0x4c49343bf8026 0xf7e009861687bb 0x1dea1f0c0130ce1) (w 0x4c2ca44598026 0x166e009869c8b2b 0x1a7a2eac0130d35 0x4c1ed46138026)) (q (w 0x185e009893287b7 0x1df2326c0131585 0x4c52146518026 0x19c600987748caf) (w 0x30d2343c0131281 0x4c35346978026 0x1a6600986988d37 0x252a34ec0131555))))) (q (q (q (q (w 0x4c46d469f8026 0x1a9e0098c3c8d43 0x15f2357c0131929 0x4c676457d8026) (w 0x1c3e00989cc8dab 0x33021e2c0130789 0x4c03c47538026 0x1dd60098a7a80f3)) (q (w 0x1e8a349c0130d25 0x4c31e47778026 0x4e009810a8c7b 0x712085ca5517f5) (w 0x7f411a8009001e 0x165c60585dc8ef7 0x1e8e6948d3e8efb 0x19223d8c3070685))) (q (q (w 0x21400947bd9032 0x192e32580e88fbf 0x492403c04f0035 0x1a6c368481783ee) (w 0x20762038d468d37 0xd5400cc01917ed 0x216609785f89057 0x21be09787e50735)) (q (w 0x21d63d688751459 0x299a44ec1d109a1 0xd0a3e0c53b0f82 0x1a72316c2d90c5a) (w 0xbd4373469d8182 0x23463f88c6a85eb 0x22244ac821914e9 0x2376008814c91b7)))) (q (q (q (w 0x22dc12d857316c5 0x5a43d685e90f8e 0x18fc3264573886e 0x4465a463f84be) (w 0x702476c9c70382 0x3122486c9c71972 0x228a491c0730ec6 0x2ff40508125051e)) (q (w 0x24f45ee823b0472 0x2f9c60849278ca6 0x2de42b549338302 0x24ee03f8c6a926f) (w 0x250669d84310771 0x2b7a4a4c0bd0219 0x2394635494b89c6 0x25fe5bc8c8e91cb))) (q (q (w 0x261600180070141 0x84006815103cd 0x4340d781ad00a6 0x84c3c585f118d6) (w 0x8626f891e801b 0x82029c54512d1 0x1d2a0f3c989033e 0x3415f4213896a)) (q (w 0x1652006c6150582 0x1fbc2ea474b8f16 0x263e0478c5a923f 0xe4410d80ad00f5) (w 0x9b401481050206 0x2646069800704de 0xf924d6c2730429 0x165c2648cd70336))))))) (q (q (q (q (q (q (w 0x4e03f801287cb 0x1e324d7c995147d 0x2a9c37c49b7827e 0x273602688aa937f) (w 0x27de56880470011 0xc82501c1fd1819 0xe82504c1fd04d2 0x2f224f0c51713c2)) (q (w 0x283611e823b027e 0x329415980f907f5 0x29840ff843f159e 0xd3c2738322942f) (w 0xb5c3d84a1d86aa 0x270452e87fc8f63 0x12961b184a49383 0x18d4119885f073d))) (q (q (w 0x38242fc5970b6e 0x17b44e181b70366 0xd8c3da40e18432 0x8a41ce4a2f86be) (w 0x16f431a82b904ba 0x193432486430c2a 0x7407086db145e 0x100413987150222)) (q (w 0x1afc38c80c10432 0x187a070c56b0782 0xcc11d84410952 0x38421887f30756) (w 0x25f454682d50676 0x49438c82190ad6 0x10043f689df0dd2 0x16342c58c890a5e)))) (q (q (q (w 0x21c44c487cd0a0a 0x1cac2cb85010902 0x38641386fb0b4a 0x8a621883650e15) (w 0x144433f878b1369 0x1c64114871506c6 0x10043f686ad086e 0x164400e86bf0e52)) (q (w 0x66c0e4884f066a 0xb54220872d0326 0x151c2a2853b024a 0x1c9c24080e10a56) (w 0x14144c4850110e2 0x1cac3e688270b2e 0x15a2070c6fb0b4a 0x2abc09242298902))) (q (q (w 0x1f7a15cca31149a 0xb6415586e911b2 0x444393858f147a 0xf041e38715191e) (w 0xae43568c630ad6 0x169439584cf099a 0x1bec41387cd01c2 0xf043af87148677)) (q (w 0x11842b683cb0e4e 0x14ec0ab82d50886 0x120411485070a8a 0x13042cb833b024a) (w 0x133c26682b90d5a 0x38437d85a50e56 0x24ba19dc8270f9a 0x8a429d872d1712))))) (q (q (q (q (w 0x10c438a86ad0902 0x2ef2114c42f0e32 0x21dc15589230fb2 0xf0421f858f147a) (w 0x1c642b58c8f0222 0x318c3568715010a 0x10c42178229024a 0x130415c833b0e16)) (q (w 0x169439584cf099a 0x3843e688270df6 0x8a60af88e481c3 0x12fa15cc6410741) (w 0x384469433b8b4e 0x12fe070859886cb 0x169e09281771295 0x1bea320cc530e51))) (q (q (w 0xd94321c72b0b4a 0x1936297812486cb 0x1f345a98c9d0b19 0x9e4060863e8fb3) (w 0x9e639686bf06c6 0xbe231fc4810fb1 0xbe643d82d51312 0x9e613c869d0d71)) (q (w 0x1ae624b84370e59 0x1ba439481690e4e 0x1644454864c8fb3 0x772427c7cd0fbf) (w 0x318c2b741dd8242 0x21ee0ef82608adf 0x1f341e384150411 0x100438c882706ca)))) (q (q (q (w 0x23661b2870a8413 0x7be1b381ef13c1 0x5b60b681650675 0x1f62066c0cd03dd) (w 0x7be3948255185a 0x18dc396853b0ba5 0x209c1e087cd0e32 0x1b2a19dc71511b2)) (q (w 0x28821b3c189006e 0x209a2e9c53b0b06 0x174c2b446378ad2 0x209c1b287cd01c2) (w 0x8f2365c64309ba 0x9bc52080bb0026 0x137408f815706ce 0x1c9c38a82d909c6))) (q (q (w 0x38446c864309be 0x2ec61d810c8027 0x64c135826f03be 0x10dc2c38013024a) (w 0x14ac29d872d1442 0x1f340708b530c6e 0x1c9c41383c106ca 0x190c26e872909be)) (q (w 0x14ec31b40138d96 0x142400986e903de 0xbfc1e5833b0d96 0x209c3e682cf05a2) (w 0x1ca426f87271656 0x12fc27186cd09ba 0x13e431b40138c86 0x190c3e687ed0b16)))))) (q (q (q (q (q (w 0xf1c1048a2883df 0x209c3e681ef0676 0x1ca426f87271656 0x190c27186cd09ba) (w 0x26f436d41ef8dd2 0x30dc33c850903be 0x159416a872d099a 0x7bc29585450a76)) (q (w 0x1c9c41387cd0dd2 0x1b3426e872909be 0x4c32184bf09c6 0x10dc183865e83df) (w 0x1e4005886286cf 0x2ec06c8009029e 0xc542c8885d1912 0x78c1b387190fda))) (q (q (w 0x1ca446c80e103da 0x4bc3e684cd09ba 0x138c36684df0e4e 0x21a428940d98c86) (w 0x26f436d812f01b2 0x1c9c21b84e30d9a 0x190c26e872909be 0x1fb4637859081b3)) (q (w 0x125418183070e32 0x77c289867b114a 0x133421b850901b2 0x14ec2b282d50e5a) (w 0x1f34070852b0a8a 0x137c39388d9104e 0x190c25f84dd0e52 0x18da06cc1ef0026)))) (q (q (q (w 0x14220f6c64309fa 0xc5632188270c7e 0xb5419d838d1a39 0x7b418a84cd078e) (w 0x38400981ef01b2 0x2cac41383650f9a 0x137439484df0e4e 0x9e2009c643097e)) (q (w 0x82418387150512 0x1034374871902d2 0xb541398401082a 0xbfc2c6858b062a) (w 0x236441385090aca 0x1b3426e87291656 0x12cc47b864309c6 0x3663e684bf0026))) (q (q (w 0x7be09781eb1141 0x5a40f78c730db5 0x1cb421b86cd0dd2 0x19dc28942098e4e) (w 0xf2c44d427983be 0xc0c38c835f0e2a 0x126c5df851110f2 0x17ac45b88650d16)) (q (w 0x1b6c09781ab0bd2 0x23640708279137a 0x10dc29584e30d9a 0x3640f6853b0e5a) (w 0x137c39388270f9a 0x190c25f84dd0e52 0x78c19786688357 0x10dc27985710a26))))) (q (q (q (q (w 0x1b340b187270e5a 0x29fc092814f0db6 0x14ec10481ab02be 0x138c26e87290a56) (w 0x7b42a3864309be 0x209c25f801301b2 0x1b6c09788690f9a 0x137c27186cd0e4e)) (q (w 0x8f2009c4bf0c86 0x1e2c0d781271276 0x77c289867f0be2 0x1cb421b8013137a) (w 0x3640f6852b0a76 0x138c39387290d9a 0x1f3425f84df09ba 0x1822009c643104e))) (q (q (w 0x18cc07440d9823a 0x6ae228843e823b 0x78e26684c11229 0x14220f6c43703dd) (w 0x1f3420685910336 0x15145b083768413 0x1ff43e642798b16 0x213a18ac8270026)) (q (w 0x12a462a833305d6 0x209c1b287cd09ba 0x196432e815285d7 0x156c182867b059a) (w 0x219c08e88bd0a22 0x142208ec43705b2 0x102451941539986 0x190c4138305881a)))) (q (q (q (w 0x2882197c7cd0026 0xb3c16887c112f2 0xcbc3e6836501c2 0xcee3218013104e) (w 0x1514267820905a9 0x1f3451c8567024a 0x190c0098827149a 0x1ee426685d28413)) (q (w 0x25a402984751312 0xc0c05d881e80a7 0x336a1b3c3f711c6 0x2ec08643778982) (w 0x196c1fd878b071b 0x10dc31684490606 0x1cb422083770e52 0x824235836714d2))) (q (q (w 0x14c39382d90676 0x190c00983650732 0x1f3419780e1104e 0xb5c181834280a7) (w 0x1fc05d83bd07f6 0x1e2c3e18c6b021a 0x15aa104c67f0cf6 0x188c394433b8026)) (q (w 0x1c9c220837706be 0x15b4549847f076e 0x4c104864306ca 0x14ec396852b01c2) (w 0xcbc02987150676 0x2932029c8270f9a 0x82641386430026 0xcbe3e68c6315d5))))))))) (q (q (q (q (q (q (q (q (w 0x1f3419785330249 0x5b2197c2090c86 0x33424a849b0662 0x207c21b88b705ba) (w 0x32c39685c91992 0x1ba418383150d2e 0x15c44ee8a3d0e52 0x14c38c84f30f9a)) (q (w 0x190c23a8727065e 0x9e44aa40cd904e 0xc1c21b862d0e2a 0x1cb422082eb0e52) (w 0x33409284cf12d6 0x11ac23f84750e4e 0x4c1b287cd01c2 0x1c6410488270c86))) (q (q (w 0x279c38a40cd80a6 0xb5c1d0816d86c6 0x1cb438c80e1103e 0x209c00980cd1036) (w 0x4342e488150f9a 0x9e6029832f1076 0xc1c39484dd146d 0x162c2a282790606)) (q (w 0x209c32187cd099e 0x49213cc0530e32 0x4c06682790ade 0x209a066c209104e) (w 0x1d5c6a642798676 0x190c4ef82d51076 0x151420080530e32 0x9e42a38125019a)))) (q (q (q (w 0xb7610487cd104e 0x10d4181816d07b5 0x2c8417589ed19ae 0x1c6400980e109ba) (w 0x1514295840100a6 0x151c09280cd0b06 0x9e429d872d0412 0x209c16e847f0f9a)) (q (w 0x2cbc0a940e18c86 0x151c09285870026 0x190c16e847f0412 0x2ec41387cd04f2) (w 0x1ca466480cb0dd2 0x1c64066840101c2 0xae45ca401380a6 0x4c46c40538196))) (q (q (w 0x185a066c83f0027 0x1a3435f40e18176 0x54e00986fb0dd2 0x1b6c356883b0ea9) (w 0x233a0b6c0130df6 0x166a104c4e30392 0x4d4579427990a2 0xb762dc86128573)) (q (w 0xdf2175c15b0911 0x17940b84315880e 0x63c012832b061a 0x98412e8c510742) (w 0x19fc33e85bd0c8e 0x15f20b8c0cb0a2e 0x1fec0e1418f880e 0x165c688430d8b2e))))) (q (q (q (q (w 0xcbe48f857a8657 0x1f8a198c0131a7d 0x165219dc595024e 0x2ec2e7400d801a) (w 0xe84212843886cb 0xb6c40a84050806 0xc1c31785d50d2a 0x88410c852485b7)) (q (w 0x182c60c82c486cf 0x2df4026437797be 0xdda1bec83d026a 0xd8c16d43db851e) (w 0xad400982c085b7 0x101e47086128583 0x1f2204c29b02cd 0x71c2f14395872a))) (q (q (w 0x247221cc1730522 0x741ea427d84fa 0x12265a7820888a3 0xcba25fcadb1299) (w 0x2b52197c4b50b3a 0xfc41bc44f98efe 0x9b4294899b00d2 0x2faa2adc1fb10ee)) (q (w 0x6fa2b3c1a3033e 0x23740df456f93e2 0x2c142ca457b8382 0x174e22a856c8afb) (w 0x2cca2f2c14315a1 0x1632304c1230a8e 0x178a14cc299124a 0x249464746238372)))) (q (q (q (w 0x18ce57f880e8c5b 0x1846280846b0c21 0x2a4a31bc01d022d 0xd5231fcc8f1576) (w 0x166a1aac4631546 0xc1c20344638d16 0x14a45f78c02880f 0x1a41bc464384da)) (q (w 0x16621bcc38907d6 0x118c225465f803a 0x9ac0c0843e88c7 0x19de14982c48cd3) (w 0x1e233cc3070741 0x10f4089467b817a 0xfdc06e83f88d1b 0x1c5c02885e281bb))) (q (q (w 0x14ac1af836312e2 0x10dc42885130a2e 0x1c7c009873b0b36 0x36c01a8b7b1822) (w 0x77c5ee87430882 0x2c04135879f0012 0x2b2c0a08735026a 0x10dc32b4051827e)) (q (w 0x1440b98bfa87ef 0x14609a8c89026a 0x1d1a365c13517f5 0xa6c38086c5077e) (w 0x1b2e02886cb0522 0x1d5e365813f1595 0x1b141bb83bf0e01 0x1b2c09f87570f9e)))))) (q (q (q (q (q (w 0x303a028c0510e8e 0x26b438043bf97ca 0x14411e46cb8026 0x166c4288a7680a3) (w 0x4c3a24757982a 0x1f0603f80cc8eff 0x4c30b47cd80a2 0xa3c3ff81248fb3)) (q (w 0x2ec11c81350fb2 0x9c6028807f04e2 0x1f8e31e82950639 0x1c0240fc5970d96) (w 0x6fc3fd8013082e 0x9c40f98235103e 0x9c6028807f04e6 0x8d40e2802d0ef5))) (q (q (w 0x6f43fd87d88ef7 0x207e13780bb005a 0x6f43fd80130ead 0x13a440f8059001e) (w 0x7cc11a877b09da 0x9ac3cf826f03be 0x9c6028807f04e2 0x504563843f1209)) (q (w 0x1d5e0bf81811446 0x1b2c147883d0249 0x332365c27102e6 0x6e40da8af30fc6) (w 0x9c4028807f0d96 0xf40488b8a8d97 0x6e400780590012 0x33201ec05102fe)))) (q (q (q (w 0x70c11c81f30ff6 0x1b2c01e805100fe 0xefc066403d84e2 0x1b2c01e813f0012) (w 0x9c4028817f00fe 0x1c5c16d871e807b 0x2741908747063a 0x16413182690a9e)) (q (w 0x8e438681fd03e6 0xf42cb84ef0376 0x5fc39d87570e86 0x144138818102e6) (w 0x6e603f883e807b 0xefc0ddc2210249 0x2411c8135174e 0xf45ef805100b2))) (q (q (w 0x182c13181bc80b3 0x8e40f98bdd0ff6 0x2f7c02c8015001e 0x175202cc7cd00a2) (w 0x26ac38f42718026 0x2f8457986c51a32 0x27fc3fd82930e8e 0x19f4432864704e2)) (q (w 0x304c39d84370a26 0x1640bf87350882 0x9940f981df0e86 0x19ac295870d0472) (w 0xeb41c042db9446 0x2ac08b431d92c6 0x33414982cb0703 0xb6c2b5856902b6))))) (q (q (q (q (w 0x14403f88ad063a 0xb6e01e805902fe 0xb6c5ee8bdf0199 0xb6e11c805100fe) (w 0x1fc16d817f103d 0x8e40f9805900a2 0x2e9c492812480a3 0x14409a87cd17be)) (q (w 0xf601e805902fe 0x14637882470dc5 0x16635e89750d6d 0x246216dcb5f168d) (w 0x184a18ec1a30b12 0xb143fb43bf985e 0xb1c1b082ca8a9f 0x16262ce8d3e86c3))) (q (q (w 0x90c13b80c30219 0x8543c5808b0482 0x4c2ca883f0e8a 0x60c60840c3856a) (w 0x2ec5c942438636 0x2d24535818884ef 0x20c3d0431b84de 0x1af66708cd08cd7)) (q (w 0x3ba362c08318d5 0x55c3c640ef848a 0x1b2e0c084e90382 0x1b3a378c0671a71) (w 0x288c15846cf89ce 0x4945b88135022a 0x1c5e3b08b928e1b 0xc419f83c71a2d)))) (q (q (q (w 0x13426a84bf0142 0x2ddc47384ef001e 0x3e415c81bf037a 0x2dc43fd870d01ea) (w 0x33d415882af16fe 0x49409a823d00c6 0x6fc27781e08063 0xc40ff8abd02b6)) (q (w 0xc6092813519ea 0xf403f859d107d 0x2af40ac823d0902 0x3e636f883e81eb) (w 0x2f1c025470d80fe 0x29ac5ef82910326 0x1c7e00781f3024a 0x1d94025802d13fd))) (q (q (w 0x1c7c49e807f01f2 0xc2025c1ff001e 0x182c5a5826301ea 0x1c7c08f804b0396) (w 0x271a018c1f303fe 0x12e0f98cf5192e 0x114207ac4e9166d 0x24f4444471f8756)) (q (w 0x7cc18680cc8e6b 0x2f245d8823500fe 0x1c543af86ac8e77 0x16143ce47438e4e) (w 0x282c43886170312 0x2ef23a3c01303b2 0x172c0af863515b2 0x45c3668c6b11ca))))))) (q (q (q (q (q (q (w 0x1d1c3abc295058e 0x47c0ae83c10b2e 0x45a3a3c2ff0ad2 0x2d2c4e781d7025a) (w 0x4b614e8a4f1a46 0xf9c1918c070865 0x2ec3ec43238cc6 0x1b3419185911a12)) (q (w 0x2c2c14e812d0026 0x11043a381250647 0x7fc17f8465157a 0x2745d8823500fe) (w 0x25439d8597002e 0xc8a1f3c1f31792 0x121423d81250882 0xf9c2b5856d0aa2))) (q (q (w 0x2745d8807f03fe 0x254168873b0b2e 0x10aa191c1f31792 0x214c16343e78026) (w 0x10aa2a8c2950636 0x249c2a886638dbe 0x1cec04a807f07ce 0x2f2404e843303fe)) (q (w 0x56c09243e78682 0x2c2c5a58b890e8f 0x249c31a86df0736 0x10ac63580130b96) (w 0x25403f81f305b2 0x1c540ff809d0882 0x165c1f3809d0e4e 0x1544066439b9792)))) (q (q (q (w 0x154641a872687cf 0x26e45c4815b03ad 0xb1c06f80ed0eae 0x1b7c14a8b4b0636) (w 0x1fc0fe8013124e 0x1cec5e4809d012a 0x1c2a18dc3c503fe 0xe6c18d8757885e)) (q (w 0xe6e1cd87568637 0x4c2cd86351779 0x15142b588c50782 0x10cc22086cf12fa) (w 0xc6c191807f0e62 0x2f2404e839b03fe 0x120435281248737 0x1b3e36f83c48d4b))) (q (q (w 0xe6c2b88abd0d4a 0x7fc22081f30636 0x37a18dc73b0d9a 0x28ec50d87ed13be) (w 0x1a9664381108737 0x1cb438a84210e31 0x1d5e36786cc8843 0x110c09284750736)) (q (w 0xc6c234846508fa 0x7fc2cb873b0646 0x5c11a81f303fa 0x257c1bd431b9792) (w 0x1b7c30b432397c2 0xc8c1fc80bb00fe 0x1a940ff81fd03e6 0xc6c5e48095013a))))) (q (q (q (q (w 0xe6c49387d88737 0x1a9419183f90176 0x1fc0f981fd03fe 0xc6c5e48095013a) (w 0x22ec24e858a8647 0xffa1cdc3f907f6 0x161c1bd826f094e 0xdee1cd897d0222)) (q (w 0x4442c183ed147d 0x1644509858e8737 0xdec13282690736 0x7fc2cc832307ce) (w 0x27404a807f03fa 0x9965e481a90636 0x1fec2778a090379 0x1b340f981ff0f1a))) (q (q (w 0x2745d882350b32 0xc8e132831b1792 0x166427780e10641 0x27403f81fd03fe) (w 0x1b343c680130636 0x2ec411a82650646 0x307c0de40e19792 0x219454f41bd8ff6)) (q (w 0x31ac49785c90782 0x1c54356871906c6 0x38403f81df0e5a 0x2f2404a809d03fe) (w 0x9964df86f681c3 0x33603f8a4f0199 0x282025c17f0095 0x1f0218dc3c71462)))) (q (q (q (w 0x7cc066863f0e6a 0x8d4070804b03fe 0x1c84435871c8097 0x1b1c43586c2819b) (w 0x1c6a066c0cd017e 0x219406686c1017e 0x33600982710c2e 0xc8639685510841)) (q (w 0x4c395879909ed 0xc40de86cc8647 0xdee3e0823503e6 0xe6e082801d00f5) (w 0x121427889df0b32 0x26421f3c56d12c6 0xf9c18d8421882a 0x47c0148b330a8a))) (q (q (w 0x2844069817904de 0x61451f40298006 0x176c2b2846509e2 0xb4c20683330672) (w 0x131c23284f087cf 0xf9c2c785910aca 0xb3c169871f0b32 0xf9e001831b075a)) (q (w 0x74050842d0199 0x56c2788b4b0b32 0x77c269812512c6 0x1fc0f981fd03fe) (w 0xdec0d480e10006 0x15b42b5852b0096 0x36c53580cc890b 0xb54137819f08f6)))))) (q (q (q (q (q (w 0x77c2428b1f09ae 0x15ac2a2852b00fe 0x7cc01483e70ada 0x384025837b0352) (w 0x3360ff81fd046a 0x28ec26387730249 0x15142b68591019a 0x7cc01483e70ad6)) (q (w 0x384025837b0352 0x3360ff81fd046a 0x1c62242c185135d 0x36c38587291992) (w 0x1214200826f0176 0x8d41f3856b0b06 0xdec0d48029019a 0x3840fe81f30096))) (q (q (w 0x4c2be40cd83fe 0x9a40bc815b1696 0xf9c2b680cd02be 0x7cc0fe81ff0052) (w 0xdec0d480e1046a 0x198c38540298096 0xa6014804b00fe 0x13dc3808d37057d)) (q (w 0x17343a885b90c1e 0xdee025870c819b 0x31ac3a8886d0df5 0x1fc1bd82950026) (w 0x1b32014c02904e6 0x12c3ab437b878a 0x7cc11a8031037a 0x15b45b6859887cf)))) (q (q (q (w 0x1644055801d150a 0x33ec0eb80db022e 0xb1c5a58179114e 0x108408b4179852a) (w 0x56c2b68ab70636 0x2d2c0018179023e 0x6f41f38295058e 0x8d40f981fd0062)) (q (w 0xa6014804b01c2 0xc600180db0631 0x19ca025c0290f81 0x3862cb818510fe) (w 0x8f20bcc01306f5 0x30744b741bd8096 0x4c1e241fd837a 0x49461081fc8633))) (q (q (w 0x7f602581f303fe 0xf9e5ef86530ead 0x29ac0cf812d11d1 0xa4408f81f303fe) (w 0x4b61f38bdf003a 0x28d403f80291ae9 0x7cc14a8125129e 0xd441e24029825a)) (q (w 0x1b32210c02907cf 0x4921bbc42106ee 0x72c6784421929e 0xdec0f98597024a) (w 0xd44096837704c6 0x6045f143778052 0xa40fe8376890b 0xf6c62f4029825a))))) (q (q (q (q (w 0xdde4518008825b 0x210c147890f030a 0x27ca1edc12d024a 0xd841ed813d0f56) (w 0x4b400e823b131a 0xd8601482390ffe 0xa541bbc80306ed 0xa411d898d06c2)) (q (w 0x26341bb823a86c3 0xd441bd43778052 0xd840968377052a 0xa601482390ffe) (w 0x165c5ea8ae90065 0x14841f1868486c3 0x72c15c437791fe 0xb7616e8b4687b7))) (q (q (w 0x16c11185831625 0x241c11d811700c2 0x8ea02dc00903ea 0x31ec28241f583ee) (w 0x12761a88d3e87c7 0x1fc428285890e55 0x68c39886bf1292 0x165c1628b7b1366)) (q (w 0x129e01486e9038e 0xd422bec58f0e61 0x245c37440af815e 0x176e38c80290b13) (w 0x10fc1f78ac9158d 0xfbe2cb887706ce 0x154422788190cb5 0x244c356463f8e4e)))) (q (q (q (w 0x12ac63f815f1386 0xfbc39684410c7e 0x1c2c38a80bd05b2 0x1ba42cb842f085a) (w 0x49c15086bf04e6 0x1fc60d87270bda 0xf6c09282190476 0x20721f7c4a70052)) (q (w 0x12ac254815f0606 0x2c3c59f463f8b2e 0xc5434946638b2e 0xfbc38c866306a2) (w 0x88439886bf1836 0xa8c15082190bda 0xf6c09286e904e6 0x1b7a1f7c4a70052))) (q (q (w 0x8ec03f883f156a 0x6e411d466383ee 0x16342a3821d1046 0x2eec16d872e8ce7) (w 0x8f411d81b312de 0x1b7c35085b90372 0x1c9c22086730e62 0xb6e331872b0b2e)) (q (w 0x87403f858d01f1 0xb1416d8c1b0692 0xf6c09283ef101e 0x23d409240f9894e) (w 0x129c2cb81cf1962 0x27408b800902d6 0x26e219809b0132 0x1b7c13982a10bad)))))))) (q (q (q (q (q (q (q (w 0xb6e5d182c50e62 0x224c0fb84431795 0xfbe0a08c1b126e 0x6e43978aaf0dbd) (w 0x11c1f78727168e 0x1e5c48380ab0012 0xf6c09280f90966 0x31ac2e685b9094e)) (q (w 0x4121f7c72b00fe 0x18426d8ab90672 0x45c050805b00ea 0x57c43d405b930a) (w 0x18609f8ad1131a 0xb6c16183ef00b5 0x10c43f780f90966 0x1c64065809b00c2))) (q (q (w 0x1fc63585c90f8e 0x1ba425383db024a 0x28bc4ed405b8052 0xa8411087310d7e) (w 0x73c659880f1746 0x26c218871500b6 0x129c1ed81250e32 0x1fc63585c9102a)) (q (w 0x34fc2b5835080b7 0xa8411081170156 0x5ac0e7880f1746 0x31ac3f8805b085e) (w 0x1fc25383db024a 0x2d1c2dc86a080b7 0x20bc59f87270e5e 0x1cc439585ed0442)))) (q (q (q (w 0x313c61882cb058e 0x49407c84b30352 0xb72030c4a707b6 0x1cac5d9872f1046) (w 0xd24659821d0e4e 0x494030805b0476 0x129c07c84b307b6 0x1861c0856a80b7)) (q (w 0xb3c16984510ad9 0x347c11c84db02b2 0x742cb80a100c6 0x211c26d407580b6) (w 0x2af429e83d5059e 0x8f40ac856d0ad2 0x16c00e859700ea 0x12dc3744075824a))) (q (q (w 0x246c367409b8e52 0x1b342cb823d02b2 0x347c38640f980b6 0x4942cb807501f2) (w 0x3e6386823c80eb 0x165c03a813b1a3e 0x74c07c4075824a 0x1d6092807502ae)) (q (w 0x4941d58a4d0e19 0x16c3ab407580ea 0x1d411e815716aa 0x2dfa03ac1250b2e) (w 0xe601c815714de 0x1c640f887c915c1 0x1ba435687150d7e 0xb2c02d863681f3))))) (q (q (q (q (w 0x293c01c82c50552 0xe603a8029024a 0x1c6203ac42f02d5 0xa437480751946) (w 0x146c2bb8a8a83e3 0x8e45bf87310dbe 0x6bc20081270b22 0x20542dc87d712ea)) (q (w 0x12ac2e485cd0606 0x165c3208b9519ae 0x1ba43958193033e 0xb14014805b0d9a) (w 0x1c6216dc03904e6 0x319a16dc2db00ea 0x1fc11c812700b6 0xb6c0f881df0476))) (q (q (w 0xe601c8597133a 0xf12095c4310255 0x16c36680391082 0x199c21e841e83e3) (w 0x1654098835085b7 0x220439482db024a 0x109c3c586e903e2 0x1ab401486cd0072)) (q (w 0x10bc385805b003a 0xf0c3a1842d0e2a 0x10bc385842d003a 0x127216dc05b0072) (w 0x1f144a781170552 0x2e543f881f1024a 0x1ba400e82db0e32 0xb76014805b0072)))) (q (q (q (w 0xb740e880af1a7d 0xb6c38c8b950fe2 0xa437481f10072 0x2be0e880ae8073) (w 0x7c602d80290125 0x1cc438589b10d7d 0x19bc37487190e52 0x49c03f8c5a85b7)) (q (w 0x2d6c10e82390476 0x16c01c86cd0546 0xd4e090835285bb 0x110446d8ab112b5) (w 0x165c1a98c8f0ad2 0x176a1a9c1230242 0xe43b7835306a2 0x7c416e802900b6))) (q (q (w 0x49c03f821e83e3 0x87411c823b0e16 0x10bc01c805b0d9a 0xb1c5d483e686a7) (w 0xe43668c4f0596 0x16c1bd438180b6 0x15ac1e08742878b 0x10b41a98351191e)) (q (w 0xf1402d801d03e2 0xf6e1b486e886a7 0xf6c44f87a511c9 0xd4c16e81170822) (w 0xe40f880290d9a 0x1c2c1c0805b003a 0x1b7a0f8c1f1085e 0x7c401c805b1682)))))) (q (q (q (q (q (w 0x1fac6048bc28073 0x16c2cc42dd89da 0x3b44ca435389de 0xa5454389ff113e) (w 0x2f7c09a8bdc8703 0x28721f3c23d0476 0x24e453989b91762 0xfbe6918157033e)) (q (w 0x107e09281351689 0x1c2a213c53b12e1 0x19c1fc809309ce 0x2dd42c3820b0b32) (w 0x4f41628b3f13e2 0x8f411d813502ae 0x4d463340938242 0x82e049807f024e))) (q (q (w 0x10fc4e084bf07a9 0x2ac17f847d128a 0x30ac0ad87fd0596 0x235432783dc87f3) (w 0xaa41fc86e50d76 0x30ac0ad82c504e6 0x82c11c8b7f03be 0x1b7c090809300fe)) (q (w 0x24e31e88410c7a 0x29d2105c8410c79 0x16641fcc4eb0d06 0x82c049870b1682) (w 0x4a62a38128893b 0x12745bb8b7b024a 0x18f436f820b0126 0x25645a781248127)))) (q (q (q (w 0x24e46980928417 0x12760a58a730f35 0x43c02c82850e49 0x17243e3881504ba) (w 0x18f212ecc330d2e 0x313c092428586a2 0x1c2a253c7c5105a 0x272434c40938126)) (q (w 0x245c38c44bf8c2e 0x16c01c837a8aef 0xd4c385405b8126 0x28d21a9c37b0127) (w 0x26f4025823d07de 0xb14014870b1342 0xd4c420805b052a 0xd4e3ab80938126))) (q (q (w 0x7f4096c12d0471 0x24c142835317be 0x4b2049c05b0052 0x12e5ef83e70096) (w 0x1c2a096c1bd0471 0x1662049c09309c2 0xa602d80930052 0x298432183eb0065)) (q (w 0x241414e84cf0b22 0x2562019c1ff1336 0x7fc185899f023e 0x8ec03f841680b7) (w 0x1bd402d86a304e6 0x16644bc830b09c2 0x16e0ff80290026 0x228a049c35f01d1))))) (q (q (q (q (w 0x24120deca03032a 0x280c03281bd18f2 0x1f6a0dec795000e 0x2fe458d4353895e) (w 0x1cc2e4818f0e12 0x9cc00986bb0e22 0x7fc14d8d010176 0x63e0148123053a)) (q (w 0x63c27784eb12b1 0x63e0ff811f00fe 0x17b4461845b0295 0x221bdc1210442) (w 0x105c37a43e7837a 0x329421f894507df 0xa400983e701b6 0x1e54139807f037a))) (q (q (w 0xfd21f3c1ff0b32 0xfd6009843f128a 0xecc2c28cdf06a5 0xacc1fa89050a46) (w 0xa40698035005a 0x16c0c7827300fe 0x2ec0ff859906f6 0x243ca83e704ce)) (q (w 0xd3a069c599037a 0x2e2133c0a10766 0x23ec07d840f0636 0x285c652803103d2) (w 0x241429182670132 0x24d40bf843f09e2 0x23c4004802f006e 0x63c0de802901a6)))) (q (q (q (w 0x16641bd805b0f2a 0x13ac1f7402f83fe 0x1fc0148013005e 0x2fe42cc879504e6) (w 0x1fc01487d8805f 0x1e540178a610176 0x1c0c66c86f8805f 0xc637f86fd0dee)) (q (w 0x24a448a838b1441 0x138c2408b56806f 0x2e60e685a080b7 0x24a2069c12314fd) (w 0x215c48a40fb881a 0x16ca0c7c7ed1252 0x24a0dec2d10a8a 0x4ec096409385b2))) (q (q (w 0xc6e15184a284cf 0x32c201cc0390025 0x1394524435389c6 0xdde1b0837686f7) (w 0xafa1c5c4df14a1 0x137465043b38b4a 0xfbe253801287cf 0x1e9a1fac4ed15d9)) (q (w 0x168c128440f859e 0x105e2b3848484a3 0x752189c3130d01 0xb3c6a841d5879e) (w 0x129e271890c88b7 0x1dd2257c06b1281 0x138c5d644e58b3a 0xd56275835489e3))))))) (q (q (w 0x18422a2c61f0e31 0x4c15f45678b46 0x13a40e042bf856a 0x137462a45878302) (w 0x12be03184ae8b47 0x311a057c0af0025 0x167443045a589be 0xdf60e5837c8b3b)) (w 0x16ce277804918f9 0x14922ebc2cf090d 0xa5413688c506f2 0x6f3)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,8590467119),(9,1572993),(12,13356163207),(14,14966702233),(15,9187519004481060266153),(16,136905372786864),(17,9298023808193931911324),(20,12953509966),(23,1094496767792570446),(24,7505090787060779112545626662371378),(25,626471111014292578127358386349),(27,344406966361648646137083206587927961977038),(28,14966775937),(30,1080966727188471920),(34,544755279586764162646475473044),(37,1121502422638190767),(39,13825851535),(40,9150449853946866901047),(41,50033282596923),(44,104580127014836859749089308),(45,136905372328105),(48,1121530458439647383),(55,136904768676044),(56,8966135548799832473746),(57,19193348118),(58,16107954395),(60,3154460698),(64,114852675792886373519163437),(73,12618523262569463603279),(77,8633913929015465730086),(84,9335137998015349399721),(87,1117025213705724033),(88,7969858216743157285012),(89,8228216246803560079508),(92,132506654728361),(97,4362559543),(102,710653753731745931709641490536),(104,9150639005139001606187),(105,9335142475223409205418),(106,13356577678601401155658),(107,8965964399368870273158),(108,1116998272919207993),(110,67103500542408130997485714),(112,76171182131347190804078731),(113,1076465869292830766),(116,1540279456911474758),(119,70373106704409),(122,1058470170803527855),(124,65894353213216140508495922),(125,9335169527061702992077),(126,465519862336850895076083253388),(132,211692274780946454),(133,842273747377684630),(134,2342938),(135,1558296054712582170),(136,1121530462466654360),(137,71032730835103358228185226),(142,175604977469897564060945623318035337723983),(148,9335174029561348759733),(149,14967038065),(150,136901748514982),(152,139104395731117),(169,1441257446358351928),(176,108202698242195238399959087),(179,851283145454321821),(181,1966286),(182,8043645207331847995452),(183,17531121683048928624328710),(184,2332739577330310856690096788619310),(188,12886401198),(199,42041866003515495523680017682936742088),(208,41875144472763757057525538908229812372),(213,131407344902371),(220,1237120),(221,134702859387048),(222,1139547609620979900),(234,9187446939187756105881),(235,1080994214576505000),(236,131954281685166),(237,1094498968963571890),(238,1080969475833340076),(240,138554572914812),(241,626470506403790811523314237646),(243,136905372786861),(244,136355885326525),(246,287236849679589279340117221418),(247,287236849531992808752303956010),(248,132506118004919),(250,133602945179798),(252,846779546430816403),(254,9298280512273448853676),(260,1085470876840091821),(261,616566984318444675869552525480),(265,9298248946939184652395),(266,8590467132),(267,126034796609696959604080660),(271,43433863725078),(276,11476000790),(277,981902378725490711),(278,93696215596106098189680687),(289,1058470171138973835),(296,175929981149225),(302,623987673119892063383504511026),(306,846816881224440323224990384150),(307,1121499123834757255),(312,3408064),(315,19194404943),(316,3039360),(318,86745039752333659015438415),(319,14020088512500382261301),(320,1558296054712647706),(322,138555109916855),(323,1842040971433844776),(324,76473745663672971553325268),(326,37478951172067865624117276),(332,1139540460647653546),(347,1094503917571096749),(348,1004403334030155945),(351,21475369020),(352,21475369016),(358,26374471756),(365,76170960693846115024601135),(366,4685776416824698670783515229126811),(368,35364253437550236529123334),(369,8929066404873044705419),(373,1117024664621465777),(374,69823804979453883109982342),(375,238047421874214),(378,70730204155715732374257722),(380,616566986052672829071034056911),(382,1049465170840576134),(386,9335174030110232371416),(389,16175055023),(390,8228117150570334437518),(393,76473229078273864857125019),(394,8965694149300729634845),(395,8670987648569691291822),(396,12886401071),(397,9335147007963584536757),(398,130307833176253),(400,599233709661055685136707108886),(401,13577938677313427734632),(405,8966176092743834116266),(407,563013732679901244),(408,3506368),(410,1071985919098724522),(413,11208228911),(417,183623744045126),(418,589330187723301517027263463559),(420,127005875363990),(422,71939609680754869359984774),(423,113813011087502),(424,16913465473),(425,1085468127255666827),(426,574474002033427426634769023153),(427,8191286724913870004366),(428,76473745663671322218782898),(432,133605629862103),(434,1269888),(435,133604757184693),(436,128654537875499),(440,977399328853729337),(442,1094498968963309715),(443,1099011914909606109),(444,76473561196225635710099634),(445,1094503917638443174),(446,71938687194924149372166278),(448,76472048338016765945921697),(449,9298140900133431820346),(453,132506654875817),(454,2343067),(458,995394484165582994),(461,37056693037560736136821593521637179532),(462,1540279456911474710),(463,1540278906820018198),(464,1558295504352788506),(466,128655343083563),(467,1044953325211558039),(470,119310837670039),(473,175929444278332),(475,70428415494743934782554318),(479,70375925309487),(481,136353804386393),(482,122608500007040),(483,136903762043084),(484,119311441690777),(492,8965964399368870363290),(493,128655344123947),(494,157234122432534),(495,576491542320398358),(496,4722911466257004249113),(497,596759038545220528325115895981),(498,9335110969819709972653),(499,1085496717511073962),(503,139104395460737),(506,1044962122311000233),(507,4722888963655520280658),(508,5132066196104392248426311368163496),(510,8781713157805120503947),(515,4722852930459380867114),(516,103916399558813),(517,1135039063399309484),(519,999917328266371207),(523,1058470169796796589),(525,76472601740338977031028882),(526,9335110969269954388122),(527,589330187723301519778324537516),(528,1085473625686311084),(529,12765628834750780792858),(530,1558304301049856011),(531,76473745663680669208248497),(532,48384350666777),(533,8590581782),(540,1071962826737049773),(541,4206317070397085155368),(552,8228225255655572308142),(556,576527280542253112),(557,9150670557278187004109),(561,576517933821083686),(562,1089998668676251814),(569,891425031574052344718489354278),(578,1062978719843836079),(580,9187564043223696793773),(582,5111781311226268831380319266767016),(583,74962256325246109491724454),(590,71939572769257270696804519),(593,9335147007963584495797),(594,4722884447410435317786),(595,72846377850447738093035690),(599,8486475169636828995731),(603,3947873480190435123238),(604,71939757254709658328088714),(606,4612194985114302054440),(607,824229104579993626),(616,9187564047073665220781),(626,563013732679901276),(632,8892384588107202551974),(634,106115422855328),(636,508942495779250218),(663,1139543212849340589),(665,1139543211641249949),(667,1139544311555875029),(668,9335174031210683621558),(674,70730204155713533082566715),(676,136903694917813),(678,71335294344913888814252206),(679,1116996073896149049),(680,128658296430691),(685,8966135555948537143477),(686,513466439257718860),(689,1139544311555596466),(691,72846562344876533820694584),(695,5132066197314535787362824251367594),(697,319426313310724146827817795631),(699,14630780987),(701,71939572589096243238879400),(702,134155184078972),(707,1058448728581857422),(708,12483297371),(713,486447588594540586),(714,3539072),(717,3440768),(718,309520072839559989372977274906),(719,9003105606937009897652),(720,132506654736553),(721,76473450479738995181469900),(722,9187564043226314096814),(723,8892389088408227872910),(724,71939720181062681064751242),(725,216055242899462),(726,1040455773166624934),(727,136905574113449),(728,8781442908838840983698),(729,932341891634372743),(730,21139677226),(731,3449143),(732,3481969),(733,19260629030),(734,3547451),(735,10589007627788848300124),(736,1121529914053157045),(737,216057524879400),(738,8043627195683594010770),(739,73449180359629785277874310),(743,1048602),(744,100061396983850),(745,1121523316043743399),(746,3408000),(747,1117024664621465805),(748,18438258805648117498970122),(750,8228094636420488282251),(752,199564514902054),(753,8781496958631842013354),(754,1040445325121503367),(755,132506990665904),(758,103916131229862),(760,3547439),(761,106115020071065),(762,74962256325246109492125894),(763,1445686270402904086),(764,2029367053930761338902),(766,3547447),(767,1089973376687399081),(768,9003074078441485598784),(772,9335174029561348718773),(773,106115489980585),(774,136355885244595),(777,3473536),(778,3547457),(779,8590147606),(780,127005875314838),(781,1441220604597854264),(782,157236001693722),(784,27381104716),(785,71938023085112049773371535),(786,111829918476942290041921591),(787,9187577560622870315190),(788,3984978658960616013862),(789,1103511113872875695),(790,9187564043223696842922),(791,70374046384198),(792,3514703),(793,1085473625619161256),(794,3449175),(796,3514711),(798,14899667072),(799,584378731273534541975605698589),(803,3514715),(805,31435871780660690543067206),(806,9335137999661798162600),(808,4722884455657577693222),(809,132504104689837),(811,576524531696156754),(812,3481959),(815,15973335193),(816,2482304),(820,8486524694388450672815),(821,576510784042360857),(823,138553096110173),(824,544999334170386520),(826,1139547611231699154),(827,106115422879901),(828,12765628834200420999194),(829,32438747480093),(834,9003105606939157643476),(835,576529479565672540),(836,3449209),(837,3449191),(838,601709892007997357696298074250),(839,73450471757835527735664806),(842,4722848418613416312911),(843,157244793782331),(844,576493741612089370),(845,8486340043502843805743),(846,27808651491857247890653213),(847,1288061932712206361),(849,8633923006042299809964),(851,70730203930466475263279151),(853,117657945169943),(855,563012083009732650),(857,1116976274834137143),(860,13356532639856348422186),(862,139104396075177),(866,19193585689),(868,1134992872366907451),(869,1058448728514699406),(873,8486367065094702358550),(874,4722884455657577725994),(875,117659959230487),(879,16913399937),(880,9150620988537844391975),(888,981883135527706767),(899,8966158069546815512711),(903,576493741612023834),(905,1139547609419579561),(907,576504187375288346),(930,8590467128),(931,128105185681580),(933,2351232),(934,1040455773166362759),(935,1094502817254269082),(936,3383583),(937,4722884429816101527578),(938,4722659249834464329753),(940,2941231),(941,76473745663672971284521112),(942,136354877808745),(944,157788509052988),(945,157236270161942),(947,1094478076094881819),(948,93698687838172068329078806),(949,12482994203),(950,1139543762806513837),(951,134705141162158),(952,8781690611216795689130),(955,25841342136342),(956,1292563332980850710),(958,8228090126223656927371),(959,12885434424),(960,8966176069101918003375),(961,1071978770997010503),(962,1089992620221554834),(963,74962256325246109491986630),(964,8707854111270720045196),(965,3547423),(966,1058448728514674830),(967,1360143716006092842),(968,1360189902138351663),(969,1121523315976298665),(970,133603213631638),(971,100617059246215),(972,138554573144173),(975,1094478076094898346),(976,70374851567638),(977,8590680093),(980,76473450479738993235148974),(982,166033436925999),(983,1094477525801844870),(984,1504311684130103375),(985,1062978716488294539),(986,134154512908402),(987,88521223381056),(988,139104396075240),(989,136904768675993),(990,23286988822),(991,9335137999664885547210),(992,1573015),(993,3481935),(995,3416379),(996,2580767),(997,136905507012789),(999,102814874558598),(1000,309519165923766794971609792538),(1001,4464621030325602385964),(1002,76473524208164645364777099),(1003,3481903),(1006,601710798849949524908637053062),(1007,9335137999664952606888),(1008,126456051392551),(1010,23018725414),(1011,842272097640358027),(1012,1139516820342284448),(1014,139103053766856),(1015,3416445),(1016,3514655),(1017,136905573982361),(1018,1121529912374952103),(1019,136352328237113),(1020,869293696008708268),(1021,106114953126063),(1022,139104933011672),(1023,106115422896301),(1024,1139516821147631770),(1025,103366643826827),(1026,842269349062525062),(1027,7600950366763207540871),(1028,8781708627814328426662),(1029,1062978718233223343),(1030,14899863727),(1031,132504104698031),(1032,1139547611231699122),(1033,1094504467595583658),(1034,3416411),(1035,1094475326778867880),(1037,1139547611231748312),(1040,76473524293742386482782396),(1042,1139543212849471664),(1044,1085494517078286505),(1045,8781650092014758379655),(1048,8120705079),(1049,136904768692437),(1051,1085498366912831664),(1052,116560246309013),(1053,14631010331),(1054,8781519474430888452238),(1055,1048598),(1056,16644964481),(1058,4908912643605091533929092813848726),(1059,1085498366644265136),(1060,1071985917487980717),(1061,132507124498537),(1062,8117436682278578372756),(1064,3449203),(1066,1071974922706862215),(1068,3800277004654618165270),(1069,999912928475013255),(1071,8539466439748039542110470267093014),(1074,3416435),(1079,31133086873885328309346326),(1081,24360902698),(1082,481918149437308975),(1084,108202661326189092844003375),(1086,30790016974870),(1087,1071985919098314891),(1089,1058466322848465038),(1090,1966159),(1091,1071985919098216587),(1093,118209782145162),(1094,1135026965348057115),(1095,9335174031210683580598),(1096,131955221282874),(1098,8966135552650069295255),(1099,139102985822269),(1100,11585037213481465954351),(1102,9187564047073665360045),(1103,139102986346675),(1106,3481963),(1107,98967926169768),(1108,139104060407989),(1109,1071960626908471438),(1111,11585073225236054728730),(1112,109411771653779054783848495),(1113,1634839654044090394),(1114,32644945066126123295170586),(1115,3416427),(1116,128105185681579),(1119,132506990731465),(1120,576517380843626538),(1122,1139544860908855483),(1123,14020088508102268911676),(1124,108203104088588605979025455),(1125,8590581786),(1126,121510599164104),(1127,8781496958631842013357),(1128,3514390),(1129,16175055055),(1131,119311240364231),(1135,76473708734137883092770989),(1137,9335052420824927109274),(1138,3154460694),(1141,1932094823784398907),(1142,72846562317888475188551850),(1143,16712106089),(1145,869297544030929050),(1148,824256599484997767),(1150,981886977240703003),(1152,1103514961828012178),(1153,157236001456153),(1154,1094498968359362743),(1155,100617461899411),(1156,70373106745400),(1157,119857237680263),(1159,8633945524040772264110),(1160,1292566082363932698),(1162,70730351792736862400528588),(1163,8590680123),(1166,109412398870107956041179215),(1168,106115489833113),(1172,9335169527061703000269),(1173,76171292834334579537576138),(1174,1099011914909311159),(1176,69521462808054238968660102),(1177,71032730812568866141888668),(1179,1121515066753458342),(1181,2343063),(1183,106115422724249),(1185,139101174210713),(1186,15772401871),(1187,8966176068551625236614),(1188,19193618461),(1191,132504104698025),(1192,1950088878576943126),(1193,1139543212446720173),(1195,623996742240588306150480822446),(1196,1035928531555958952),(1197,71939794188743396533059756),(1198,13208413754460270772294),(1200,15772475614),(1201,136904701575337),(1202,1121529913046130869),(1203,1040455772629557383),(1205,1139547611231781084),(1206,19194413147),(1208,9335151511563211866289),(1209,824256600088977543),(1210,1558296054712582203),(1211,9298276039463033012434),(1212,16175161566),(1213,132506923163821),(1215,9187564043223428407462),(1216,71939794188743398680805580),(1217,12953452605),(1219,851278747542053002),(1221,1441222253865263129),(1222,12282380423),(1223,47832447180838),(1225,1414199006430904349),(1227,1288079527045947421),(1228,76473708761184222754537672),(1229,133605831123122),(1231,16175128798),(1232,15503966415),(1233,1135039612953878729),(1234,9335151511563212128460),(1235,1630397080600928330),(1236,5111761502069282085085689812615227),(1237,12765709907790410670109),(1241,106114617548957),(1243,8670811988390866698375),(1244,1139540462862344379),(1245,8855491099955487432747),(1246,1035928531555983534),(1250,132506923311277),(1251,1085464278964977830),(1253,132504104689824),(1254,71938687176905352681701510),(1256,12953321533),(1257,1139544861915488429),(1258,999920078253801499),(1259,9335174027361318961352),(1260,8892402629447505019053),(1263,139103053611165),(1265,9335137999664952606893),(1266,132506721845423),(1268,1085494518957662409),(1269,9187550532427432255689),(1271,102816283992218),(1272,9335174031211019157671),(1274,1085496717980950733),(1275,7637740269920173834383),(1276,8670960626972128403595),(1277,10588949045255738941466),(1278,1071983720075436198),(1279,1139516821147566234),(1280,19193847863),(1282,8929066404872709161106),(1283,968390481809039495),(1285,1139543212648243401),(1286,842273747377504394),(1287,846779546028187787),(1290,8389140539),(1292,70729097265498520244568235),(1295,130304208887976),(1296,4908922547125590342974219367334092),(1297,133603213631654),(1298,7969948301930314039449),(1299,71939646596776408078729384),(1301,1085496717980852429),(1302,11585037196439035723823),(1304,136903761952921),(1305,1121528812863652044),(1310,1139547609687875765),(1311,1090000867967975594),(1312,8929070911221921120426),(1314,842273746773524627),(1315,842273747780214938),(1317,1139539913106366621),(1318,136905372663977),(1319,139104932995265),(1321,136905506881717),(1322,100617059377302),(1323,9335174031210750632136),(1324,139104597278893),(1325,1139544311555645621),(1327,1441220608355999797),(1329,1121529911972421813),(1330,981886983817609243),(1333,106115422879917),(1334,8966153550553756844200),(1335,9335174031211019157681),(1336,1044962122311327951),(1340,9187564044322335940742),(1344,1139516821281800360),(1345,139101174472872),(1346,121510666248348),(1347,1139516821147631786),(1348,819750800968704143),(1349,13577925168706454691948),(1352,1121529913046393045),(1353,136905372786904),(1355,1288079527045980215),(1356,851282596369686674),(1357,1085498367919268013),(1358,1085497268072095913),(1360,15503941839),(1362,9335174016363987919017),(1363,12618090910408166268950),(1366,71937949244090909535092874),(1367,139104932790453),(1369,1139544311153000629),(1370,1139544312226742453),(1374,1135044011537268916),(1375,131953543487662),(1376,13624508557),(1378,931005870027791523546487750760),(1382,139104395583661),(1384,932341341542989959),(1385,1058448728716075162),(1387,102816485294234),(1389,133605831155925),(1390,864776900630986900),(1393,981904030141407378),(1394,569514986882342018429739950214),(1395,589330491615048968907691212942),(1397,1139544860908757149),(1399,1094478076094881962),(1400,75264524651099022461124785),(1402,139102986313901),(1403,1049465169229701254),(1404,1121529913046163637),(1405,1040428282691272873),(1406,9335169527061702738093),(1407,106115557187752),(1408,103366643761299),(1411,66498447071048940483936394),(1412,19193880605),(1413,9335124487216131694765),(1414,1139539913509036205),(1416,8781492448434943377550),(1418,15503966383),(1419,1896072624640639014),(1420,1085498367852011693),(1422,132506722099376),(1425,71032730812578761746538634),(1426,1058473471284658342),(1427,626468994988108733474065989800),(1428,9335151512113303224497),(1429,16175194339),(1430,1139547611231781052),(1432,106115422920864),(1433,9335151511563211866284),(1434,626471413208682846405227020459),(1436,131956026753114),(1437,76473745672675222737191064),(1438,1085496717980590253),(1439,1121530463741853863),(1441,1067475718978773158),(1442,71939720181063231424790694),(1443,1657391190910009447),(1444,1053939631262097546),(1445,139101174456496),(1446,1121528814205739184),(1447,1121528813870096557),(1448,9150670557825929183400),(1449,1139547610761617589),(1450,1121528814339752105),(1452,1004422028345139366),(1453,1139544862318485692),(1455,131957099831405),(1457,13355929156955920621615),(1461,981896331680506002),(1462,1076488417939357864),(1463,684610371386540119),(1465,106114617442461),(1469,139101174358189),(1470,1071953480082833547),(1471,1089973376687440038),(1473,972895727750684807),(1475,1071984816164249742),(1478,1085473625149415592),(1480,15772377295),(1481,19193782298),(1482,19193880635),(1483,128105386942614),(1484,9150688559029829476539),(1485,9298276039463032750258),(1486,13208386729564038815782),(1487,129207314800782),(1488,130304812941480),(1489,139101174407344),(1490,71939831077705953421156518),(1495,132504104591533),(1496,12282093703),(1497,9187577558970112794774),(1498,8929296117045168758982),(1499,136904768463029),(1500,1121523862846480534),(1501,76171182144862937689718954),(1502,12618662937388286410774),(1503,13355924648408021327914),(1504,623994324130726197704858771626),(1505,981870491076845706),(1506,121506840666264),(1509,74962256293718160435437736),(1510,66497856779740532003995788),(1511,118209782366361),(1512,132506990764208),(1513,6899861494274374975636),(1514,15973703895),(1515,8892402616801242243241),(1516,118210050842771),(1517,1139541010403442861),(1519,106115422871725),(1523,8043694750228364476572),(1524,113643749955257346237980728),(1525,1058449279075877039),(1526,8523418192982236782734),(1527,133605830647955),(1528,1099011914909573335),(1530,6899906535768945041562),(1532,133603213631623),(1533,842273747176325270),(1535,8191349782456284315798),(1536,9335151512112900571313),(1538,132504104591520),(1540,8781492450084345192587),(1546,626472622208523650349258932401),(1547,76171182144862937689759914),(1553,8671010152272834715817),(1554,71939166783244619765596315),(1555,1139513522210095258),(1556,846779546028318867),(1557,139104933011688),(1561,119857236893723),(1564,122610243788823),(1567,119860592730187),(1568,72846340961487379959759016),(1569,1139543212648317098),(1570,1139544861982597307),(1579,1094495120403939478),(1580,1094502817254269129),(1581,3154427926),(1584,118207768879242),(1588,11807033199947460640833),(1589,2342934),(1592,10200997911),(1594,837769598330101899),(1595,134702188298408),(1600,100616455266439),(1601,837770148085809267),(1602,13208337187768711438383),(1604,139100906021032),(1605,1914089222441812010),(1606,70374851731515),(1607,136905574195431),(1608,1085498367852257456),(1609,9187573052624927580329),(1612,132503232192687),(1613,1950127362490720312),(1615,16175054954),(1618,8966135553199758000274),(1619,1035927981732978822),(1620,1288149352678916154),(1621,106114617417881),(1625,1085473625216540847),(1629,136904768585881),(1630,9335142493365619548306),(1631,1139547611231649980),(1634,13872496542763753201720),(1637,1058470171944280203),(1638,265739868960014362),(1639,1139544311153205436),(1640,139104396075184),(1641,11142315362309506523183),(1642,119859250946183),(1644,111829881547431942942285874),(1646,1094477526070583465),(1649,1139544311555612853),(1650,118757524668439),(1652,1094492919233421465),(1653,66498004475291961021104276),(1655,626472622208528154501192302766),(1657,28790415415),(1658,1085468127255675049),(1659,9335137985368885264541),(1660,905332936777318548),(1661,6899906535768945041547),(1662,109412029908202684592807978),(1666,134702188167317),(1667,9335169514413695025309),(1669,842270998598467723),(1670,1094498968694833299),(1671,1441222253865263145),(1673,8781708637711678005421),(1674,1094498968694874259),(1677,35063092001903540909523014),(1679,1121528814339891369),(1682,856730678146176996341057290266),(1683,8892402629997260775591),(1685,589330188461184790776138252422),(1687,950310105017442326),(1689,1139543211641364653),(1694,9335174030110232346781),(1695,3506304),(1706,11806479223652350386231),(1711,3383424),(1712,8966135548799832473751),(1716,19194921019),(1722,16644964374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572502 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cb22edc0db1a15 0x322416a858f0672 0x184629d847d08f6 0x1b6a30fcc890b1d) (w 0xa0c04046379402 0xa0e2f084988103 0x192a2f0c4830a11 0x12cc08e85570ab2)) (q (w 0x28842a8858b06fe 0xd042798729006e 0x3ec38a872705b2 0x49201bc72d06a2) (w 0x164415382c30bc2 0x1614210411d87de 0x2ec12f4557899e 0x18ec08e85bd0faa))) (q (q (w 0x1fc09d8009073e 0xa9c09282390476 0x14742ab859104e6 0x267c39382d906be) (w 0x33941e1411d8052 0x18e4074839f0782 0xaa412d807d0c0e 0x148c2c781df04e6)) (q (w 0xdd418583db023a 0x1ba401b836d19c6 0x1c5439382d906be 0xd444bc843f0052) (w 0x1afa01bc99f0c7a 0xaa425988b50182 0x163c2c586e904e6 0x111c1a1411d918a)))) (q (q (q (w 0x1f0c4528bbf0362 0x30412f86050fae 0xaa437483db0d7e 0x155c2c889b904e6) (w 0x1b346718c3f023a 0x25e41858b2b0e52 0xa1401483410b32 0x1c640f8899f0e4e)) (q (w 0x3044598bbe823b 0x1ba435f85ff06d2 0xa8c14a82a9024a 0x306394802904e6) (w 0x227c1b4c80f1379 0x3044a78125058a 0x1db439685a30aa2 0x1c6408e84411252))) (q (q (w 0x267c14280290682 0xda416240c183e2 0x16442c781e30c1a 0x4764cf80290682) (w 0x63c4228483074d 0xd0407d8915006e 0x49414a899f0052 0x210408e82a3054e)) (q (w 0xdbc01b40fb8072 0x10fc07d837501ba 0x4741548295133e 0xb0c66880391082) (w 0xe442083ef023a 0x3761e2863c806f 0xf141424037806e 0x210201bc03706a2))))) (q (q (q (q (w 0xde01b80dd0182 0x33d45a586bd0315 0x2b345d1812506a6 0x3060f88285039e) (w 0x2bf446f843f0065 0xce14a80290682 0x2c9a06ec84101b9 0x10dc45b8b630966)) (q (w 0x338c0d6872d0bd2 0x25e421f83db0e52 0x4844cf872704aa 0x30436682850546) (w 0x168a07dc0dd03e2 0x116c22084a907da 0x309c53684dd0982 0x3ec37481f3121e))) (q (q (w 0xdc01483410242 0x7c4060899f050a 0x108207dc0dd0e5e 0x267c14282950066) (w 0xce07d80dd03e2 0x49208eca8516a1 0x7c414280fb0262 0x30fc34e40fb81ba)) (q (w 0x17843f6418f8e32 0xaa418e86bf031e 0x3ec4a781d304e6 0x25e437483db0e52) (w 0x7c414280c10066 0x1cbc01b840101ba 0xa2019c0290682 0xa8c559403786b6)))) (q (q (q (w 0x3761b2826e8183 0x1caa07dcc3311f9 0x26f42844037806e 0x293c16789a309b2) (w 0xa20c7c033006e 0x1fc0968127043e 0x293c32981fd0476 0xca0f1c033006e)) (q (w 0x78c366404b8096 0x25e401b404b8096 0x10fc44a83d483c7 0x2af408f85a1031e) (w 0x2edc1c780ab0416 0x5453c85690ada 0xb1401b8a4f0476 0x26a055c0330596))) (q (q (w 0x9cc0d480ab03be 0x78c0258127058a 0x25e204dc03703e2 0x2ed2055c03703e2) (w 0x137c54985c1075a 0xd0411d89bd15e2 0x74c09280330052 0x112a0c7c03703a2)) (q (w 0x323c23587270aa2 0x205c10e8bb90e5a 0x1a2c055818f046a 0x49c0d481af0bd6) (w 0xdc0e881d3024a 0x205a04dc0330136 0x2ae01b81d103a6 0x9cc51688d10c0d)))))) (q (q (q (q (q (w 0x8e40ef80ab058a 0x12c374823d00fe 0x15cc33040ab8136 0x1cb44bf87270f5a) (w 0x8e40ef80ab16fe 0x293c398804b0dd2 0x327c04d8033006e 0x1b3204dc03703e2)) (q (w 0x2ae01b809b175e 0x18611080610475 0x203c52782b11966 0x26c36681cf0596) (w 0x2ac01b80330096 0xa841be81248097 0xa41a08bb10096 0x26c366880f09c6))) (q (q (w 0x182014c0ab006e 0x20f40928cb30542 0x203c27180ab0052 0x26c36681cf0596) (w 0x8f2014c033006e 0xa418c40338676 0x118a025c6cd006f 0x186393872d0aa2)) (q (w 0x9cc12f83b31375 0x183c16d84d30b22 0x1a5c2e487510f8e 0x1a5a04dc6e91866) (w 0x4c17a86c90ec2 0xa42a240ab856a 0x63e17a866f0df6 0x1b2a055c66f0156)))) (q (q (q (w 0x227c09241e3910e 0x78e0f18b2283e3 0x2cf4092847907e9 0x1a3463a8b9a83fb) (w 0x2f2c0bb8417161a 0x7f621e81fd024a 0x2602105c0e11645 0x305c0e0421f89b6)) (q (w 0x140216dc887050b 0xcd426185051172 0xcd6218870a85eb 0x11e41bd81570b41) (w 0x10b44c084c5024a 0xcee2cb82d30862 0x3840fe804b0409 0x136c18f811f000e))) (q (q (w 0x2a444cd833b1256 0x10c421689810a6e 0xeea19dc59705a6 0x6e600182f70372) (w 0x136c0cc83538226 0xdac29b8a9106a2 0xb4c218842d1302 0x2b6c168833b0b2e)) (q (w 0xd44218835286cb 0x6e40c34353885a 0x6a41a8843106a6 0xd4e0e682b88373) (w 0x14dc0ff81b90d9a 0x266c19d836b1522 0x13140928adb05a2 0x165c169898106ca))))) (q (q (q (q (w 0x6c20dcc42d0862 0xda62ca85f10fc2 0xdee1a8837582be 0x165c089887f04dd) (w 0x78c366837b06fb 0x165c4c084c5024a 0xbdc04f83ba86f7 0xdec13181130006)) (q (w 0x6e403881e3003a 0x12bc1b284c5024a 0x10c42cb89810676 0x2b6c16982d1085a) (w 0xdac548899b0a6e 0x92404183de8373 0x1b6c19dc6ad0e5e 0xdee04b80b486cb))) (q (q (w 0x165c2ee8ca70bc5 0xd4441f43a782fe 0xdec17b83bb00fe 0xd440ef83650862) (w 0xdac29083971522 0x2b6c168899b0a6e 0x9ec065869885a3 0x1cc438c86e90df6)) (q (w 0xa40ff83ad86a2 0x266c0ef8a9105a2 0x3492168c537085a 0x68408043b3911a) (w 0x10b4218818e8343 0x454080418f856a 0xc5434c86bf04e6 0x1c436d8bef0676)))) (q (q (q (w 0x40637480cb0052 0x40437d827b0d31 0x1cc438c86e90196 0xd444cd81df06c2) (w 0xdac29083971522 0x1caa080c537085a 0x1f9c13980b9065e 0x26ac00486bf01ae)) (q (w 0x34fc00e86470e9a 0x1c6438586db0676 0x77c21887310e52 0x14842958a9106a2) (w 0xb4421681b906d6 0x266c08081ff0406 0x165c3ee41018a6e 0xba42fa83ba8373))) (q (q (w 0x165c4d282d50a3a 0xa7c06b42d186c2 0x14842b283ba81af 0x16440cf88ce8677) (w 0x4640598977053a 0x165c3f384391072 0x49400e810106c2 0xfd40ad8afa8167)) (q (w 0x2cc244888486d7 0x740bf836b024a 0x80c00484310e16 0x4c4c586fa8167) (w 0x6e4394417f8872 0xba41a182d5187e 0x183c0bf834d05ae 0x1cc2e687510f86))))))) (q (q (q (q (q (q (w 0x165c09287e71076 0x10c43858101085a 0x1ab404182030012 0x5fe0ff86db0166) (w 0x7c397824910f9 0x2cc356808302fe 0x2ce0ff81df0db6 0x16ec0bfc6c50d59)) (q (w 0x11a409386db0373 0x74366859705e6 0x2ce0ff80b30e9a 0xba614e8bdb0b21) (w 0x165c43f817b0d19 0x22944d3826a85e7 0xe8433786450536 0x2d7c39483070b3a))) (q (q (w 0x1c6438587310e56 0xba42a9847505e6 0x56409289ef0176 0xebc295845f08d2) (w 0x2cc294852306be 0xd8421684310b2e 0x67c19f40b38202 0xd340ba80270b62)) (q (w 0x9e66a8b6b01ca 0x5dc0ca839b0d7d 0xcac265863f066e 0x157448e42f3856e) (w 0xe842018645114a 0xbcc3948c3f0b3a 0x1ba4398872b0196 0xc9c01387190e16)))) (q (q (q (w 0x204423a82d50476 0x10b4218850b13d6 0x2cc222810106c2 0x14ac1b983b106be) (w 0x117c0ac81250a46 0x165c29483af08d2 0x134c4f18786804f 0x1752179c597059e)) (q (w 0xb5440a84771082 0x32c61f82f30742 0x117c38c86e90e52 0x32c33c42f38b2e) (w 0x5641798124864f 0xebc2cb846908be 0xbce218842d06be 0x1642195c4cf13c5))) (q (q (w 0xbcc0fe84c90a9a 0x56409280271736 0x14a41d7845f08d2 0xd8421684310b2e) (w 0xe0a013c0b30202 0x41a0fec66f04ba 0x5040bc42f38236 0xdcc102802908d2)) (q (w 0x165c0598027075e 0x123c11a82d0840b 0x165c26784d30992 0x1dc4025433f823e) (w 0xcfc2c881950336 0xcfe1b085970a76 0xd3623483b50479 0x115c2b643838b2e))))) (q (q (q (q (w 0xcec22f43978752 0xe0c11a83970677 0x4f41a643838b2e 0xe0c2a9833f024a) (w 0x148401381010b2e 0x21041b2433f840a 0x30cc4888696869b 0x11e405a834c8707)) (q (w 0x118429d81df024a 0x134c4f1848e8737 0xb5429d839b023e 0x165c23483a913fa) (w 0x18c02f810106c2 0x9c059833f00e2 0x349a1cdc2050a42 0x13342c8864d08f2))) (q (q (w 0xd321e2c9e905aa 0x16421a6c139003a 0x2c3416884d3139a 0xf141a68125028e) (w 0x10c42cb853b0736 0x14840ef810106c2 0x1c40318007000a 0x9c0598205067e)) (q (w 0xb462cb833a828f 0x1bbc35b80bf0b39 0x1b9437386f30dda 0xcee0bb868c817f) (w 0xd3621885971a55 0x19bc05f809b1351 0x10b4218866f031e 0x213408d409b86c2)))) (q (q (q (w 0x1b3404d803f01fe 0x26e1b0834d003a 0x19bc03c825d14c9 0x57c0ca86cd020a) (w 0x1a3419d8303066e 0x118423a809b056e 0x49416a82d1072e 0x51c4bb801f13d6)) (q (w 0x1c5f7805f00c6 0x14ac19f8071000a 0x9c0ef82050a42 0x10b421885970166) (w 0x1a5a00fc10106c2 0x1ec082869b019a 0x44c00380e110fe 0x67c50f81a5058a))) (q (q (w 0xb3c4c084b30346 0x1b7c2cb811f0916 0x9e366801d08d6 0x2eec0af86df06d1) (w 0x10c42cb86cd004e 0x7c0808361085a 0x1ab433586e8804f 0x10b404dc7190db6)) (q (w 0x15ea05fc6df0167 0x2fa066c12502ee 0x3fe218842d0416 0x51e2cb88b9182d) (w 0x1f2066c5970199 0x1c5a102cd051a1a 0x1edc374827b0196 0x1b7c38c870b0e62)))))) (q (q (q (q (q (w 0x2d405b820504bb 0x40407f8c61056f 0x10c4216820b0c4e 0x51c066815916fa) (w 0x165c00f8565004e 0xcdc25440278c4e 0x2fa07fc597067a 0x10c4216820b0f76)) (q (w 0x1b7c00f8374828f 0x38404d42d18d9a 0x51c00e82d10226 0x1b7c218842d004e) (w 0x51e1ba86cc804f 0x167c070820b0226 0x10b421880270aa6 0x9e36f801f0202))) (q (q (w 0x255c0bd82670249 0x7fc49681130012 0x15e4446426781c2 0x6b42f480790fde) (w 0x12cc43f81050cde 0x256c0c382af01fe 0x1b7c1b08597043e 0x7403d80290d9a)) (q (w 0x7c0138d1504ce 0x57c21684310202 0x205407d805881ff 0x19bc0d685e900f2) (w 0x12e407281050606 0x3fc0ca817d032e 0x1b341b0859702be 0x3454133801d00f6)))) (q (q (q (w 0x10b4080801f004e 0x16fc0f040598862 0x19bc41d810d01f7 0xac25981a3020a) (w 0x44c25884ab10fe 0x7403d80591776 0xd8421684310b2e 0x9c68a86df0202)) (q (w 0x16636f80fa8057 0x1d2a07dc6971951 0xac10580fb0dbe 0x39207fc431085a) (w 0x46c0d0417d90fe 0x4041b0807b01fe 0x82c2cb8d1502fa 0xa40158431085a))) (q (q (w 0xb6c08940ff804e 0x5f652a812502ee 0x9c01580ff0132 0x9e21684310b2e) (w 0x74105817d0b3d 0x15ac1d6402b8b2e 0x77c105859f0052 0x10c421683a30a46)) (q (w 0x3fe013852b0a42 0x1b7c0c381ff06d1 0xeb20bec15f0d9a 0x5f4070859f0052) (w 0x7c2cb8bbb0ad6 0x10b41d1852303be 0x9c29580ff0a42 0x52c11e859e82fb))))) (q (q (q (q (w 0xec400f800301c2 0x9c29580ff0a42 0x7f2070c17d023e 0x335425c81050606) (w 0x261c004817b032e 0x3fc0be80e10226 0xec41b9802b00f6 0x148c29081df06be)) (q (w 0x10c42cb80270a56 0x9e0808361085a 0xae1b982030a51 0x120c1d183af0601) (w 0x1314092810105aa 0x10b421882f51302 0x25da070c597004e 0xb5424180e100de))) (q (q (w 0x260426281250202 0x10c4013859705ea 0x55c5ac4027885a 0x1be2cb8b55149a) (w 0x141a070c1570479 0x25dc1d880e1172e 0xc8a037c59700de 0x11ac63585cd0b72)) (q (w 0xeac1d889770ada 0x1bc014823d00fe 0x12a037c101004e 0x1a3c48240e1826a) (w 0x1be070806e81ff 0x12a070c3010f11 0xb407241138392 0x52e01482f2805b)))) (q (q (q (w 0xfc08d80e5160d 0x6fc025403b8076 0xec0a5819b032a 0xa421683610b2e) (w 0x49468a807b01fe 0x8f404c810100de 0x10b421880aa807f 0x16a40ba81c481cb)) (q (w 0x26401f80e48297 0xfe01380ff047a 0x3fe11a83b10a51 0x154a072c02701c9) (w 0x2d20bac10103aa 0x3940ba85210746 0x3fc68a810100fa 0xc1c02940e5807e))) (q (q (w 0x1c4439286f30e82 0x77c3f983ac80a7 0x5d6014842d0a46 0x1eec28e82fd0775) (w 0x5d42a98bcf079e 0x404218801d027e 0x5d601f80ff003e 0x41c0d0802d1155)) (q (w 0x12c014803b0236 0xd842168597024a 0x5d403d80e500de 0x3fc3ca8d150202) (w 0x10c40b5403b807e 0x22ac037c209007f 0x1b7c04d40e58b2e 0x440a4842d01ca)))))))) (q (q (q (q (q (q (q (w 0x47c00f803b029a 0x1403883a3056e 0x10c400a80e50b3e 0x5240a68011085a) (w 0x40400f803b023e 0x3fc0e484d081ff 0x44072859f0aa6 0x4042cb8149029a)) (q (w 0x4608f803b003e 0xb2072c5970295 0x1e6402c402d97de 0x13c202cc66f01f6) (w 0x164055801d0392 0x44013842d0862 0x16601d859f0a56 0x71c0df81950589))) (q (q (w 0x2fa055c597003a 0x154c0558597113a 0x44080803b0b3e 0x14003804c817f) (w 0x46c0d0807b01ff 0x72412e8102820f 0xb4083819d0336 0x9c00880e5085a)) (q (w 0xd840808059017e 0x13c412e414b8862 0x6fc0ca81970206 0x39401681070296) (w 0xd8421684310b2e 0x1640808011004e 0x17c6864011817e 0xec059402d80f6)))) (q (q (q (w 0x4400e80bf0026 0xa440cb8bcc8023 0x441b0811b11e6 0x9ba02cc101005a) (w 0x17e08f83d9028e 0x17c03dc27302d9 0x1645e984f50026 0x4401d842d003e)) (q (w 0x1b7a02cc101005a 0x185a02fc0130ca6 0x1b6c059c6ad0106 0x16405d805f017f) (w 0xfa02cc0110076 0x740b9857b0392 0x165c08f801100b2 0x102008c03b003e))) (q (q (w 0x3845c180b501e2 0x10600183250006 0x20e407980eb0b8d 0xebc05a8041016e) (w 0x25dc17583a30762 0x7c08083611736 0x9c26a801d085a 0x1eea020c4310022)) (q (w 0x10600880410e8e 0x1c2c3948799080d 0x6fc0af86df0e32 0x9c21885970082) (w 0x157a020c01d085a 0x153c34a86890aea 0x101c131835f0b36 0x2e6c4bb83510e5e))))) (q (q (q (q (w 0x6fc5aa846b02be 0x1cc439481cd0a0e 0x10438c870b024a 0x9c08084310b2e) (w 0x74008803b085a 0x1b7c68f83508083 0x20fc02cc5970026 0x49436d86ad0106)) (q (w 0x106008803b0082 0x1d143fb83710fe9 0x26ac35f86770df6 0x1640ab85d5102a) (w 0x1c2c09287310e52 0x10421684310e32 0x106008803b004e 0x9ec366860b0df5))) (q (q (w 0x101c197816904e6 0x1ca437487990e56 0x1c6438581250e62 0x17e21684310dbe) (w 0x1ba468f80c30df5 0x17c2cb81250db6 0x1042cf852b0aa6 0x404013803b0022)) (q (w 0x73407f81c08023 0x129a013c0070316 0x161412f850302be 0x16f4138880f04e6) (w 0xd7c1d08649102a 0x9e0e6802700e2 0x1f840b480830211 0x9c00e86cd0d5a)))) (q (q (q (w 0x1b6c37480cb060e 0x49438c870b0e52 0x167c21684310b2e 0x165c195801f0022) (w 0x1412013c01106c2 0x442cb84cf0226 0x165c20f804a8077 0x5e2020c0270076)) (q (w 0x1040928029039a 0x2a92013c0270076 0x2e844b5403b8746 0x2e5459c4041997e) (w 0x224401c8d3f0fe2 0x17e3a580fa8073 0x10c421680270071 0x2de1d88d608073))) (q (q (w 0x1cac397875d1589 0x14436840c39082 0x1a2429580c280a3 0x14ec420801f0b36) (w 0x9c00880390b3e 0x1c9c5f4872e81c3 0x2104395859b0d12 0x341467c84ae81cb)) (q (w 0x14a403883bb1286 0x9241af83c10d5a 0x1b6c37483270ce2 0x2dc38c87270e52) (w 0x175440a80e50e56 0x10b4295853b1082 0x14ec00f80e10e5e 0x4401380390b3e)))))) (q (q (q (q (q (w 0x1ba2013c4310e16 0x21043858719191a 0x168a01cc42d0862 0x9c01c80b785ea) (w 0x165c218842d0022 0x223c01d80408073 0xd8401380390cea 0xe8c2b540278022)) (q (w 0x4429d86750073 0x106216816c8077 0x9cc14f807d016a 0xd84496858f118a) (w 0x9c01580110202 0x814058407d8762 0x2c603e83b10202 0x2c414f838d04d9))) (q (q (w 0x440098d3f0fe2 0x2c603e851d004e 0x10b4058893f0835 0x1474013802b0022) (w 0x1ec2e240b180fa 0xac21680110836 0x4c05f407b804e 0x47c266804481c3)) (q (w 0x9b405d80e0808b 0x55c40340e1853e 0x2407082c50396 0x2c403d829f1006) (w 0x9c01584310022 0x1f428e83af0762 0xec403e851d0476 0x135c0c2837c80f7)))) (q (q (q (w 0x1f600182f7059e 0xa7c14a81191449 0x14a43d780268163 0x38405883a681c3) (w 0x7c080801d012e 0x9c03d89050022 0x9cc14f816c812f 0x175c26b40b1885a)) (q (w 0x6241378bc3008a 0x13e43954045823e 0xdf40af80e58df6 0x2c42c88045016e) (w 0x70c0ae80d90d9a 0x441b085971696 0x7c01d8431085a 0x540018101005a))) (q (q (w 0x241404b809f001e 0xb6013802b00f6 0x165c180899903b1 0x4400f803b0202) (w 0x1140e98d74808b 0x56c1da807f0076 0xa54058402d805a 0x3643a286fa808b)) (q (w 0xb418680b18026 0x25c04f8015001e 0x9c03d89050056 0x13345eb402b8076) (w 0x25e3fd82c4805b 0xa540b6409f8162 0x4404f8273053e 0xec0138905085a))))) (q (q (q (q (w 0x4c1b2409f80f6 0x131c50389468163 0x10c4216810106fa 0xd840088591004e) (w 0x1f45a480dc816f 0x2c416281d31082 0x27c0228591016e 0x441b0842d0862)) (q (w 0x241429481df023e 0xeec00f803b004e 0x25a022c07b0056 0x1a24061407d9732) (w 0xd842c8802d0b36 0x165c00f89050a56 0x11400e807d0026 0x9c01d807b0a42))) (q (q (w 0xbda016c1010022 0xa7c1028cf906f6 0xac1dd8045005a 0x7c080807b0a42) (w 0xae01384310022 0xa54016c3ab15b9 0x1484080829f040a 0x44013802b0746)) (q (w 0x9cc14f82950082 0xe8c01389050022 0xe8c07040418056 0x1484102802c808b) (w 0xb601583a30202 0x57400981b501b9 0x6c1e484cd090e 0xb45078045026e)))) (q (q (q (w 0xec00f83cd0c16 0x164401583a90756 0x9c1b080110082 0x135c0e68846805b) (w 0x78c01683d7059e 0x40421684310b2e 0xac08f803b004e 0xd8400880410b22)) (q (w 0x7406c80e4805b 0xdf40af82c50d9a 0x10b42cb884709ae 0x9c482811f0862) (w 0xd8400880410b22 0x741eb82cf0746 0xac01d8101005a 0xdf44038946808b))) (q (q (w 0x1ee0ab811f09ae 0x11403d81d30161 0xb400e83d7059e 0x24140ef80410b22) (w 0xe8c1d583a90a52 0x4408083610056 0xec0138431085a 0xb617481248057)) (q (w 0x2c2020caf50249 0x77c0ff812514d6 0xb600e8041005a 0x7fc2c8819f0af5) (w 0x494174829d02e6 0x9c01d802b005a 0xd842cb801f0022 0x77c00e83648023))))))) (q (q (q (q (q (q (w 0x5aa00fc35103fe 0x494218801f0412 0xd84008851b0c3e 0x9e0378124803f) (w 0x13c1d583a90035 0x10c401a80090ad6 0xf1c2b5402b84de 0x10f40a4802b1a26)) (q (w 0x7fc10181250b2e 0x4428d8027003e 0x1cac13e817e804f 0x1c2c39886db0e52) (w 0x323c01f402b8e32 0x146c00f8027087e 0x179c015401f8022 0x5cc0cc88a7003a))) (q (q (w 0x10b4218801f02f6 0x187c0ff8125086a 0x7e1b080110a36 0x8c2cb8505007d) (w 0xd8428d861f0346 0x49400f82910536 0x8ec0b6401f8022 0xbdc2a983bb079e)) (q (w 0xdcc16782d30a4a 0xd4004831f1786 0xa4414d88491216 0x5ec21e826b04e6) (w 0xba421684310b2e 0x49400f89ef06c2 0xe3c2a940238022 0x117429283bb004f)))) (q (q (q (w 0x37c5e181bf06e6 0x3024135829b0336 0x44216859702e6 0xae4f7836105d2) (w 0xd44015801d0165 0x27bc05d836105d2 0x79c395402b8db6 0x5fc2e488b7123a)) (q (w 0x1ca43858719003a 0xa6c33787d0805b 0x1224135872b04e6 0x10d4015802d02e6) (w 0x4421f89ef0176 0x10c4385842d0e32 0x1b6c1b082e90e62 0x8c00f81250e52))) (q (q (w 0x1f3c16e81788057 0x27bc01580290e0e 0x10fc092801f085a 0x63c00fc0110046) (w 0x2aa011c42d0cde 0x17a015c3cf0ba6 0xac1a8842d003e 0x8c0088125087e)) (q (w 0x332011c1251366 0x4940e38023087a 0x2efa011c0290022 0x35a40b485c9116e) (w 0x1c6438586e90e52 0xa404d402b886a 0x35a458b85ca805b 0x11ac39386e90fc2))))) (q (q (q (q (w 0x1b7c26281d10a06 0x10b40148597005a 0x74366802b087a 0x10d421684310046) (w 0x8e00f8011024a 0xa9c2c8819f0589 0x8e09283610046 0xae65f81a312d5)) (q (w 0xd600982ad00bd 0xb5422a845d0601 0x134c5a185410792 0x8c01a85910b1e) (w 0x10fc00f842d003a 0xd61b08011024a 0x5aa01dc1c902d5 0xeca020c03b0a0a))) (q (q (w 0x172440a87ef0afe 0x1bec07d86e90d92 0x1c8a022c0130cde 0x1b6437386f91aaa) (w 0x357c3078589009f 0xeec1af80530026 0x40c05380ad0ada 0x3fc2d88045020a)) (q (w 0x2d0c0e0845508ba 0x1042598a1f034a 0xec21f83610b2e 0x7c011801d006a) (w 0x10c42168011024a 0x1ca448e870a8083 0x22dc0f0872b009e 0x4c6af82710c1e)))) (q (q (q (w 0x6fc22a85030f76 0xec02081950346 0x10c42cb843f006a 0x440928435085a) (w 0xd600e8023003e 0x7401a8b1902d5 0xd609284310b2e 0x1b6c37d80ef0d59)) (q (w 0x10613d87548077 0x7c21680350135 0x8ea01ac0230026 0xd8452c851b0f82) (w 0x1b9c50a86f8808b 0x4c48b404f8e4a 0x10b4022804f0dd2 0x49400f8023006a))) (q (q (w 0x1284253401f8022 0x8e2cb8bd10a0e 0x7c01f81cd06a6 0xea01ac011087a) (w 0xd401dc01d0026 0xd601a86cd0632 0x4401a8619087d 0x2df40bc4045803e)) (q (w 0xed4445846702b6 0x7c2cb813d008a 0xec0088035087e 0x4421f803f0172) (w 0x10fa01ac01f006a 0x4400f81d30b42 0xa4c016403b806a 0x7c02c8035085a)))))) (q (q (q (q (q (w 0xb441d80be805b 0x16401a8029085a 0x7c0e982c5003e 0xec00f86bd006a) (w 0xb4011801c805b 0x440e9803b087a 0x5ac01a8029003e 0x1fc40bf40118862)) (q (w 0x9cc3b3401f9a7e 0x186c15e810d0dd2 0x4437d87f70047 0x34fc3f88d5f0c1e) (w 0x1e02016c3510e62 0x1ca41af86e906ce 0x20ec2118281062a 0xb42f9866f0d7e))) (q (q (w 0x34fc323801f003a 0x10c438580110db6 0x10b438c873106a2 0x183c3f88022803f) (w 0xa437d8d5f1a7e 0x1bec35682530022 0x1cc400f802919d2 0x7e397801106a2)) (q (w 0x1fdc6af860f02a5 0xa8c1d880130476 0x187c2c785250556 0xd8400f8543113e) (w 0x2aba00fc0110242 0x441b0889f06b2 0x14fc01c85248047 0x1bea016c01f0022)))) (q (q (q (w 0x1b3201ac0130082 0x8cc65984750fc2 0x172c2db809b0dbe 0x1ab404180350ec6) (w 0x1b6c3f985690196 0x77c0fd81f70dd2 0x14fc0118731005a 0x442168719003e)) (q (w 0x1adc14586f28023 0x150c575401f8d92 0xb616c80e88047 0xffa01ac9f70389) (w 0x2201cc3fb0f0a 0x189a01dc9070f2e 0x1dfa01fc53f12ca 0x10dc4ae4041856a))) (q (q (w 0x1bc4135404585b2 0x30cc532404f84de 0x10043de828080a7 0x17e122804080b3) (w 0x17243e38983115d 0x22bc44b862480df 0x281203dc8650f8e 0x1ad203ec0051216)) (q (w 0x184a04bcb091402 0x544225409b8f86 0x1fc44a4409f82aa 0x2ae2098cce814f) (w 0x2e32056c0110b31 0xfac20c40b18716 0x2ce2c785210712 0x166c249868b10f1))))) (q (q (q (q (w 0xb6404d83431182 0x2de3d78ad28137 0x2bba05fc01112f1 0x29bc5a540c3851e) (w 0x3665cf86f8819b 0x4b411c81111979 0x386024834481bb 0x1b8a072c0290f81)) (q (w 0xa437f8013077e 0x1b3407180e081d3 0xa4004834101d2 0x1aa40ef88f881c3) (w 0x1e2c2de890304c2 0x4c2ca815f0052 0x2409f8ad10dc6 0x32c06c40e38052))) (q (q (w 0x2402480e30052 0x12c07080290dc6 0x38602489b681b3 0x36400480e38096) (w 0x1802074c0290dee 0x12cc25284010aea 0x2294000849700ae 0x1bf436a86130612)) (q (w 0x1c0c221850d12ce 0x2c37b8013044a 0xa437c86ff04aa 0x57c5fc82110a56) (w 0xc2005c13f15a2 0x2fe4221896704f2 0x2e01480130016 0x110c4b383f70df9)))) (q (q (q (w 0xa437f80130e06 0x2fe438183630016 0x2e01486f70df2 0xd5c1348017046d) (w 0x1b5418180178072 0x1c0c22189670dfa 0x57c005842f005e 0x12c024813f15a2)) (q (w 0x2406c80e90dfe 0xa400983410dee 0x7cc42d82368017 0xbc00b4031827e) (w 0x2b440248341085e 0x12d439c4017827e 0x12f201cc4990daa 0x1ccc3a08b4714be))) (q (q (w 0xb541bf80390e7e 0x6c13182e7182a 0x57c0148013046e 0x216c2218967025a) (w 0x184c30a866d114a 0x73401e85951abe 0x4c0188125029e 0x70c56881730052)) (q (w 0xbc07084ef0092 0xf200dc13f0682 0x7cc64c8c150426 0x1ac424c8095046e) (w 0x184c1298273114a 0x1cf43a48745042a 0x5c181830f0036 0x57c0148013025a))))))))) (q (q (q (q (q (q (q (q (w 0x12409f81c315a2 0x10bc01780e109de 0x1e4410a40178682 0x4c2ca85f10d9a) (w 0xcc43f8838d0052 0x5e014800b002e 0x1cac394855101a9 0x1400180168037)) (q (w 0xa40098032802f 0x8f409f86cd005f 0xc400a812c8063 0x26340ef83208063) (w 0x283403f83c317f2 0x110a019c7970006 0x12c019896717f2 0x1c5200bc0170062))) (q (q (w 0xc638c872d16de 0x49200bc0e3002d 0x4fc0018017155a 0x3e2019c4ef0092) (w 0x2b041a7401f803e 0xabc66a801f01fa 0x30ac08d81df1106 0x56c2ff82390032)) (q (w 0x1400580290066 0xc00b85a9155a 0x13bc024813f0386 0xa40888cea8067) (w 0x8e410d821d0bda 0x16a400c888319aa 0xcc024813f09de 0x2c00f80170006)))) (q (q (q (w 0x220c11c81df000a 0x13bc00b85a90032 0x3740248003027e 0xcc11c81f7043a) (w 0x4fc640813f000a 0x1ba450a87308033 0x6400e849c803f 0xce640813b028a)) (q (w 0xc002801f0015 0x2cfc10e83f9002e 0x25411d814509c2 0x5c640813b0066) (w 0x19b419140338032 0x11ac10e83f91abe 0xa4009856d0ad6 0x256427084e7002e))) (q (q (w 0x20ca01cc4eb0032 0x7a01ec3d516da 0xbfc2b4821d07f2 0x2c4ac8039007a) (w 0x6400b8003000a 0x7a01cc03309d6 0x48409d8b7f0eb6 0x139c275843f0072)) (q (w 0x5c00180050016 0x5c37440058066 0x4c21785768017 0x20aa005c00b0052) (w 0x1600580051762 0x16002809d005d 0x13bc02488550031 0x2c00286cc8017))))) (q (q (q (q (w 0x32940328794800b 0x2b92005c1ff120a 0x2df200bc003008e 0x62c283800315ee) (w 0x73c5aa857b032a 0x271a001c4e3101e 0x6609f81730392 0x14c422c83850af1)) (q (w 0x183c15d82870c42 0x12aa017cd5f0d22 0x2a2442a40339782 0x110201cc5ad05da) (w 0x73c3fd82850186 0xf60c084e90b0e 0x25b2025c4750005 0xd4408a85950f16))) (q (q (w 0xb2c4f286330902 0xa4c40740578ae2 0x15e1658057022e 0x13a40198c1717d5) (w 0x20c47240338302 0x25600e88d280cb 0x2cc204ec4dd0cbd 0x60407a8a410702)) (q (w 0x73c02b40d58052 0x54007878c80af 0x56238843a801f 0x3664c987c91291) (w 0x2d1206ec54b0b1d 0x12c2070c11f02b2 0x38e2cb81c1068e 0x3a60ad81571649)))) (q (q (q (w 0x185c484825907bd 0x129a075c2b50026 0x39411e40ef89fe 0x3c664d859481cb) (w 0x141a079c52d065d 0x76c39640f981c2 0x30c2a18b3481f7 0x73c0e581c7024a)) (q (w 0x35207ec2951696 0x6dc5f640d5852a 0x11040c084e9006a 0x2c0406a849f02d6) (w 0xa546228b330302 0x187201ac1cf01fa 0x210469f86db0fe2 0x8742a3826d0176))) (q (q (w 0x73c0e58125006a 0xb140148715052a 0x5cc0694035852a 0xd601480fd006a) (w 0x34c06ac1930589 0x352069c2950052 0x13ac0b540d5852a 0x23c11987e101fb)) (q (w 0xa42e585b70db6 0x2ec2cc86cd021a 0x4c40ef819311e6 0x1c5400e87ff1696) (w 0xf843564101806a 0x2cb4420872f0db6 0x1c545a58131033e 0x35413581df0052)))))) (q (q (q (q (q (w 0x34e14a80d30202 0x14ec59985390199 0x293c06982950052 0x45c2088030819b) (w 0x2d2c0ad856d0782 0x33416380d3024a 0x4062a380d5852a 0x35409081d71695)) (q (w 0x293c0808c45006a 0x28f41148a4081ab 0x1b5c01486cd052a 0x3540668029006a) (w 0x290455f8b4a819b 0x1da206ac2950052 0x1ddc2e5815f0b6e 0xde2080c12f18d6))) (q (q (w 0x1b5a081c54303f6 0x40436d41058052 0xa436682950e4e 0x1b6a082c105006a) (w 0x341c01841078052 0x3341e18035022e 0xe2c09240318206 0x41406980310207)) (q (w 0x1ab40438bbc8063 0xc436b8d74820b 0xa541638029019a 0xc401a865e8063) (w 0x1b6c3f0898e8063 0x1c5407e86cd0052 0xa62066c0350062 0x13ec09286a304d2)))) (q (q (q (w 0x3f614a81d309ba 0x34c5a58031019a 0xa42e84031806a 0xc44ff815f0d9a) (w 0x19ea018c715006a 0x1ad436e86d102d2 0xf6c47240cd8d9a 0x272c00940d38d9a)) (q (w 0xb242138a408213 0x1b7c42082950c12 0x4c01483a50212 0x6ac40d411182be) (w 0xce407683c70166 0x2b429d8b2d197e 0xc44ff86091482 0xa436f8841052a))) (q (q (w 0xe94088815f0026 0x74c5e281f08167 0xd4454389ff1696 0x194c052811102be) (w 0x44e00980b3074a 0x494097862d0e4d 0xa4c16281d318b6 0x57c3298113022e)) (q (w 0x4c1d280b30222 0x267c3f04113814a 0x46600980290462 0xf0429480930e29) (w 0x120452681df0f76 0x1f84092870b0466 0x30c469843f0e4e 0x16dc0af8029133e))))) (q (q (q (q (w 0x194c0d4801d0c6a 0x170a049c0130166 0x11cc119865d041e 0x1c9c2a887e1013e) (w 0x24c39684430b4a 0xa4356801d0232 0x13cc39481630352 0x2cc2aa868b0b6e)) (q (w 0x289c39340938026 0x2b414c844309fe 0x2d2c0e980fd024a 0xc44ff81010ca6) (w 0x44c0498351052a 0x6a40148c6b0b96 0x4c1d280b302be 0x110c28c8a628127))) (q (q (w 0xe2c64785a5024a 0x4c32983510052 0x3f60838012813f 0xb5c57c8d1b0e59) (w 0x10fc393812506be 0x12041dc83bd0a56 0x1fcc329809f08d6 0x1ab400e87bb079e)) (q (w 0x2d204fc01306a2 0x3b426681170792 0x4940f882990436 0x2a1c3298b4b03a6) (w 0x1fc04f801313fe 0x24c04787150106 0x1ca408880b301fa 0x24e1d281a902be)))) (q (q (q (w 0x2322059caff0025 0x3b6477878f0eb2 0x1c52088c08f01f9 0x1f2c27e8111015a) (w 0x16dc11980ed0e5a 0x3f43c7812f0bd6 0x49410e8c8f0e4e 0x7440e981df06a2)) (q (w 0x2ca42cc40ed8026 0x6a404186ad003a 0x44e00980290db6 0x2b42218c01144d) (w 0x1ca408980ec822f 0x744092821d0126 0x34a089c01303a6 0x1ca407680310352))) (q (q (w 0x34e08980130126 0x49410e8029022d 0x137c00981d303a2 0x17e4097872701a6) (w 0x1ca407686db0226 0x77c04981a90052 0x280438a40d38026 0x44e06986de81db)) (q (w 0x2d2208bcabf040d 0x18245208901000e 0x109c009802912e2 0xa44208427022e) (w 0x44c06981a90026 0x34e1628012800f 0x315c0764007800e 0x96c30387f10d4e))))))) (q (q (q (q (q (q (w 0x77c00382730126 0x1b6c03180670dd2 0xa541548a99040e 0x1c10c80130052) (w 0x4bc5a7872680cf 0x9cc12a84b70562 0x1c52089c0fd06a2 0x20c0478117813e)) (q (w 0xe2c393885900fe 0x24c0d480130166 0x3f4394800703be 0xa9408187268233) (w 0x1ba425b8113025e 0x4c03380fd0232 0x1c10c827303be 0x16bc09240678e52))) (q (q (w 0x14ec33a8103887e 0xa9c54c820700d6 0xa442086df052a 0x19c035c2190026) (w 0x1f5c3c74007800e 0x19e0f5825b0c0a 0x11d42d287cb0885 0x2c428341138052)) (q (w 0x1fc04181168163 0x1ca40d48c5b1402 0x7b4396411781fa 0x1dc111852b0a7e) (w 0x1ba433d86bf0372 0x4942f787f1022e 0x34c0e981d10f1e 0x1c0498013025e)))) (q (q (q (w 0x45e07e83510e52 0x137c23a81130161 0x4bc3bb40b18026 0x24c1a880b10e4e) (w 0x3f435680830352 0xa8433d86be8227 0x74c08481250dd2 0x42600982c30336)) (q (w 0x1c5405e809f0dd1 0x280408686bf00fe 0x1fc416581150eee 0x29408481b10bde) (w 0x1c9c09781170226 0x1ca41a880fd0162 0x27e04981a90026 0x49416a82a301b9))) (q (q (w 0x29600984cf099a 0x30458e844306a9 0x294092847705ca 0xa41c587df099e) (w 0x1ae2058c4e10026 0x1f7c09284b30182 0x30600981d303a2 0x12cc22687830505)) (q (w 0x304283850508d6 0x17a42f588b70d16 0x2c4393812f0362 0x27c36d87290126) (w 0x1c2c27080130052 0x2a7445481248163 0x2bc052c0a50026 0x1c9c233847908ee))))) (q (q (q (q (w 0x10a4093812f05ae 0x1c5436b83c30eee 0x2c400e84310d5a 0xa436d80930352) (w 0x27c527870b09c2 0x2a0c00940b18026 0x1b6c0f588588183 0x239206ec0130052)) (q (w 0xa436d80830126 0x23aa084c6ad0026 0x226438a860706c6 0x141a01cc7190072) (w 0x1fb423b82e506aa 0x6a401c84e10052 0x1b6c0f5840109c2 0xb8201cc0130052))) (q (q (w 0x126c2898517065a 0x199433f844f092e 0xbbc047808b0cb6 0x1c9c097843701ba) (w 0xa436d81eb0072 0x1a8a01cc70b0026 0x7401c86e90eda 0x6a428584430212)) (q (w 0x2c439480070126 0xe6009809f0182 0x37600980ad0061 0x158c2c18a9b0249) (w 0x42600984e10a46 0x4942a18d2f0a49 0x2a8405786d70e32 0xa446980ad012a)))) (q (q (q (w 0x293c27080dd0dd2 0x1cb4084843f0026 0x1c2c00381a90072 0xe60588401013e) (w 0x4c0e9831d0589 0x4c0e984e10a0a 0x4bc21b8628812b 0x2c404a8038815f)) (q (w 0x253c00940398e16 0x1c543a78c32812b 0x1a2c12f81610176 0x1b6c2f485eb0f8e) (w 0x6c423580130052 0x1c9c09781d30a12 0x9cc01486db153a 0x25414a86e90552))) (q (q (w 0x4c04f80930072 0xa403386da8163 0x2c439640678026 0x9cc54e872700ce) (w 0x24c04a82950dd2 0x97a033c013013e 0xc1c3e3871913aa 0x6c414185e90606)) (q (w 0x24c2cb85230b06 0x12cc3948039000e 0x27c36d812f00ce 0x111421f80130052) (w 0x22c41b687188163 0x19542a088b70a4e 0x11ac24181611332 0x293c01486db0a0e)))))) (q (q (q (q (q (w 0x1c54222801303a6 0xe400380b1015a 0x27c03384b30e52 0xa543748445087e) (w 0x4c04f809504e6 0x2541c58726812b 0x168439340958026 0x12cc04a872d015e)) (q (w 0x1ca404981d300ce 0x19e00980290db6 0x149c1af8111073d 0x11ac4a981250a86) (w 0x76c38a82d902c2 0xc1c31a868b0e32 0x6c4141872d0bd6 0x10fc393812f015e))) (q (q (w 0x1ca401c80070126 0x4c03380290db6 0x10d46204095813e 0x6b42f488b7092e) (w 0x1ca404981a908ee 0x25400980670052 0x2c61838592815f 0x1c643f6876d0149)) (q (w 0xe4049850b0162 0x19c009809f0e52 0x209201cc095015e 0x158c16a812503a2) (w 0x125a052c0131336 0x1cb4052843510e6 0x25426f80af0072 0x19c39480070126)))) (q (q (q (w 0x1dbc2cc4039813e 0x74409284df0b1a 0x1ba204ac0130182 0x163429586a303de) (w 0x6a404a8727086e 0xa436d8729000e 0x49455a872d0126 0x30401c84b303a2)) (q (w 0xe604f801300ce 0xe400980c10589 0x200201cc09f00ce 0xa403c80cd0176) (w 0x1c04981a90026 0x1e650c8a8680cf 0x16d204ac0390dbd 0x194356409f8126))) (q (q (w 0x1afc04980131242 0x1c03c86e9017a 0x7ac66680130352 0x109c39680930dd2) (w 0x6a400380790072 0x1e600982c50026 0x1b6a033c0e700cd 0x1e6009802900f2)) (q (w 0xaa401480670d69 0x40a033c01300f2 0x96a052c8110a76 0x1cb437481eb013e) (w 0x9cc0038093014a 0x1e414a82a3054e 0x2102003c0670026 0x1e04a80070072))))) (q (q (q (q (w 0x21ba01cc12f0fc9 0x1524519406785b2 0x1e44e2812480f3 0xbfc26388cc8127) (w 0x151c2b4858d0b1e 0x2c9204ac0130546 0x19c385409f85f6 0x2a4c46b846480cf)) (q (w 0x3f4093812f0e4e 0xf1c5268092815f 0x25e2049c013000e 0x194c22082c50a9a) (w 0x49429e81d1098a 0x11d4240807905aa 0x4c00381a908fe 0x4c0e889d880f3))) (q (q (w 0x1e42b640b189ba 0x14fc0578c5a80f3 0x1ab40e98087024a 0x159451880b10a0e) (w 0x24c38a8079071e 0x4c07e800709ba 0x6a400e81b880f3 0x1c9c097897901fa)) (q (w 0x140407e800708ea 0x1c03c84c309ba 0x1142043c56900f3 0x2cc4bc82230722) (w 0x8cc0ef81eb0dd2 0x6a4553863b0bfa 0x323c393812f000e 0x49423f80fd00f2)))) (q (q (q (w 0xe6404383c10902 0x196c0ef89508127 0x10d41c3844b0a4a 0xa44bc862708a2) (w 0x1c9c09780070352 0x4c07e8079191e 0x2be043847f08d6 0x24c38c8b9100cd)) (q (w 0x1c1cc80af0e5a 0x1e4647872701fa 0x2cc08040678782 0x1c26e81a912b6) (w 0x1c9c285844101fa 0x1e40438481191e 0x1cb2049c0070986 0x1c541e38093017e))) (q (q (w 0x1142033c00700ce 0xb2049c9790022 0xbe41b1870b0072 0x1c9c07e871508a2) (w 0x1c6439684c30782 0xb4c049844113ea 0x323c0d4808708fe 0x31c2016c00700f2)) (q (w 0x1e407e802d0fe6 0x28c4355402d80ce 0x3f4033802d078e 0x4c4e280790ad6) (w 0x1d1c2b6402d800e 0x131c1e38039955e 0xb436f80070992 0xe601c86de80cf)))))))) (q (q (q (q (w 0x1c4a2802d02d5 0xc0c4ba86e880f3 0x172451f80d5102a 0x10044728c6b02be) (w 0x1c36f81a90b22 0xa401686db0106 0x3a2043c6ad0026 0xe409284410752)) (q (w 0xa9c151829512b6 0x1b7c0098067010e 0x165c0168719000e 0x1e400881a9003a) (w 0x31ac03786e8810f 0xaa414a805300df 0xb436d80830dbe 0xb1435680130052))) (q (q (w 0x74008872d010e 0x1e600981a900f2 0x1c4a043c3130839 0x295c2204093878e) (w 0x24c16784c7010e 0x4c15382a3024a 0x1c4b0802d0dbe 0x6e2043c079085a)) (q (w 0x28fc1f483b71976 0x10341e580390326 0x19c2c88b2d0fda 0x1c9c097808701a6) (w 0x1e421689611722 0x1b7c00980290db6 0x5aa033c007005a 0x6a42208079862e)))) (q (q (q (w 0x274c29d80670062 0xb436f8013000e 0x25841f282c4810f 0x4c00382a7010e) (w 0x19f2043c02d0dbe 0x1c641b1862511d6 0x16443968401010e 0x274c264852b0a76)) (q (w 0x1c5400386db054e 0x19c01886e90052 0x21e01680130dbe 0x23c1b1805900f5) (w 0x16654b85c90196 0x1b6a03dc53914dd 0x1ba4014871500b2 0x4c36f80670062))) (q (w 0x2a5a02cc02d0e32 0x4bc225865b0f16 0x30ac393843508d6 0x1643968539111e) (w 0x1c5400386db0e32 0x19c01886e90052 0x16601680130dbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,616566985978863318833261101231),(2,136903090692231),(3,15704530991),(5,8966135553199758074039),(6,8590467119),(7,1058448728514551943),(8,16309280983),(9,1572993),(10,299615948062358138158036975660),(11,8486434621845811880075),(12,8892172917275381571719),(13,109417084915129658790273098),(14,14966702233),(15,16912957505),(16,136905372786864),(17,1139544311152943261),(19,1135043461982658740),(20,1581239),(21,1139547611231649965),(22,136905371951151),(23,316950433453518803919157264424),(24,139102583791803),(25,9298240006267967332527),(26,1139528366422450351),(27,1499183),(28,9187559531377061101697),(29,824258249356419210),(30,76170997641370311213834382),(31,1121529913650462901),(32,532536),(34,886401642377635721902182555727),(37,616566985978876829632143212719),(39,8043627195683057139855),(40,9150449853955188408377),(41,119859250954267),(43,8892199941072168656987),(44,136903828447279),(45,136905372328105),(47,4362526745),(48,8929278100440655659046),(50,30239724224537),(51,136903627120687),(53,1080992566114410625),(55,58337533777898037659779094),(56,8966135548799832473746),(57,19193348118),(58,16107954395),(60,8855495625552529146030),(61,76473745663680669275308209),(62,73148055709374399720423559),(64,114852675792886373519155245),(67,136900808548399),(74,9335174026811428741249),(75,1288129559455817815),(77,38689574294818503111663663),(78,132506923155609),(79,8671014676765196492966),(82,76473745663677367049404588),(83,28790186013),(84,9335137998015349399721),(85,1139544310683238557),(86,16309403863),(89,103916399558785),(91,73450914353572713774268550),(92,132506654728361),(96,139100905865345),(97,1094480824873951402),(104,9150639005139001606187),(107,9335146978822566682758),(108,68723436568605),(112,71939720392737911536476329),(113,71032730835097308901007530),(114,1499302),(117,292766415130648598),(118,19194888247),(119,72846525437937515333279914),(120,576529476142719032),(121,4612231017211802509372),(122,1058470170803527855),(124,72846562335905072721289385),(125,1017933926738837618),(126,1056822),(127,13825630351),(130,846824134927031063122482487351),(131,1581110),(133,842273747377684630),(134,2342938),(135,1558296054712582170),(142,614091105974039015924878868636),(148,9335174029561348759733),(149,14967038065),(150,136901748514982),(152,139104395731117),(179,851283145454321821),(181,1966286),(183,17531121683048928624328710),(184,2332739577330310856690096788619310),(188,12886401198),(191,19194380343),(221,134702859387048),(222,1139547609620979900),(238,1080969475833340076),(241,589330491430653589613729669289),(244,136355885326525),(250,133602945179798),(252,846779546430816403),(266,8590467132),(267,126034796609696959604080660),(277,981902378725490711),(278,93696215596106098189680687),(289,1058470171138973835),(296,175929981149225),(306,846816881224440323224990384150),(315,19194404943),(319,14020088512500382261301),(323,1842040971433844776),(324,76473745663672971553325268),(326,37478951172067865624117276),(348,1004403334030155945),(351,21475369020),(352,21475369016),(358,26374471756),(369,8929066404873044705419),(386,9335174030110232371416),(389,16175055023),(397,9335147007963584536757),(405,1139543212849594541),(407,563013732679901244),(410,14967038030),(420,127005875363990),(423,113813011087502),(424,16913465473),(425,1085490118025142441),(435,133604757184693),(437,1040455770481967273),(443,1099011914909606109),(449,981870484700749866),(453,132506654875817),(458,995394484165582994),(462,1540279456911474710),(483,136903762043084),(492,8965964399368870363290),(494,157234122432534),(497,596759038545220528325115895981),(499,1085496717511073962),(510,8781713157805120503947),(516,103916399558813),(517,1135039063399309484),(519,999917328266371207),(523,1058470169796796589),(527,589330187723301519778324537516),(530,1558304301049856011),(533,8590581782),(540,1071962826737049773),(552,8228225255655572308142),(578,1062978719843836079),(582,5111781311226268831380319266767016),(583,74962256325246109491724454),(593,9335147007963584495797),(594,4722884447410435317786),(595,72846377850447738093035690),(607,824229104579993626),(626,563013732679901276),(663,1139543212849340589),(665,1139543211641249949),(668,9335174031210683621558),(680,128658296430691),(685,8966135555948537143477),(691,72846562344876533820694584),(695,5132066197314535787362824251367594),(701,71939572589096243238879400),(702,134155184078972),(714,3539072),(717,3440768),(723,8892389088408227872910),(725,216055242899462),(729,932341891634372743),(731,3449143),(734,3547451),(736,1121529914053157045),(737,216057524879400),(743,1048602),(746,3408000),(748,18438258805648117498970122),(749,986391134678147211),(754,1040445325121503367),(760,3547439),(763,1445686270402904086),(766,3547447),(767,1089973376687399081),(772,9335174029561348718773),(773,106115489980585),(776,76473745663676820716421307),(777,3473536),(778,3547457),(779,8590147606),(782,157236001693722),(784,27381104716),(785,71938023085112049773371535),(789,1103511113872875695),(791,70374046384198),(792,3514703),(793,1085473625619161256),(794,3449175),(795,19194626135),(803,3514715),(808,4722884455657577693222),(811,576524531696156754),(812,3481959),(820,8486524694388450672815),(823,138553096110173),(834,9003105606939157643476),(835,576529479565672540),(836,3449209),(837,3449191),(847,1288061932712206361),(855,563012083009732650),(857,1116976274834137143),(862,139104396075177),(866,19193585689),(869,1058448728514699406),(873,8486367065094702358550),(875,117659959230487),(879,16913399937),(880,9150620988537844391975),(903,576493741612023834),(933,2351232),(936,3383583),(937,4722884429816101527578),(942,136354877808745),(949,12482994203),(950,1139543762806513837),(956,1292563332980850710),(958,8228090126223656927371),(965,3547423),(966,1058448728514674830),(967,1360143716006092842),(969,1121523315976298665),(970,133603213631638),(971,100617059246215),(972,138554573144173),(975,1094478076094898346),(976,70374851567638),(977,8590680093),(980,76473450479738993235148974),(983,1094477525801844870),(984,1504311684130103375),(985,1062978716488294539),(986,134154512908402),(987,88521223381056),(988,139104396075240),(989,136904768675993),(991,9335137999664885547210),(997,136905507012789),(999,102814874558598),(1001,4464621030325602385964),(1008,126456051392551),(1012,1139516820342284448),(1014,139103053766856),(1015,3416445),(1016,3514655),(1017,136905573982361),(1019,136352328237113),(1020,869293696008708268),(1022,139104933011672),(1024,1139516821147631770),(1026,842269349062525062),(1028,8781708627814328426662),(1029,1062978718233223343),(1030,14899863727),(1031,132504104698031),(1033,1094504467595583658),(1034,3416411),(1040,76473524293742386482782396),(1044,1085494517078286505),(1048,8120705079),(1051,1085498366912831664),(1053,14631010331),(1055,1048598),(1056,16644964481),(1059,1085498366644265136),(1060,1071985917487980717),(1061,132507124498537),(1064,3449203),(1071,8539466439748039542110470267093014),(1074,3416435),(1082,481918149437308975),(1087,1071985919098314891),(1090,1966159),(1095,9335174031210683580598),(1106,3481963),(1107,98967926169768),(1109,1071960626908471438),(1111,11585073225236054728730),(1115,3416427),(1119,132506990731465),(1123,14020088508102268911676),(1124,108203104088588605979025455),(1125,8590581786),(1137,9335052420824927109274),(1138,3154460694),(1142,72846562317888475188551850),(1155,100617461899411),(1156,70373106745400),(1160,1292566082363932698),(1163,8590680123),(1176,69521462808054238968660102),(1177,71032730812568866141888668),(1179,1121515066753458342),(1181,2343063),(1183,106115422724249),(1188,19193618461),(1193,1139543212446720173),(1197,71939794188743396533059756),(1200,15772475614),(1201,136904701575337),(1202,1121529913046130869),(1209,824256600088977543),(1213,132506923163821),(1225,1414199006430904349),(1227,1288079527045947421),(1231,16175128798),(1232,15503966415),(1241,106114617548957),(1251,1085464278964977830),(1256,12953321533),(1259,9335174027361318961352),(1263,139103053611165),(1268,1085494518957662409),(1272,9335174031211019157671),(1276,8670960626972128403595),(1277,10588949045255738941466),(1280,19193847863),(1282,8929066404872709161106),(1285,1139543212648243401),(1297,133603213631654),(1301,1085496717980852429),(1304,136903761952921),(1314,842273746773524627),(1315,842273747780214938),(1317,1139539913106366621),(1318,136905372663977),(1319,139104932995265),(1321,136905506881717),(1322,100617059377302),(1324,139104597278893),(1325,1139544311555645621),(1329,1121529911972421813),(1335,9335174031211019157681),(1336,1044962122311327951),(1344,1139516821281800360),(1345,139101174472872),(1349,13577925168706454691948),(1355,1288079527045980215),(1358,1085497268072095913),(1367,139104932790453),(1382,139104395583661),(1384,932341341542989959),(1385,1058448728716075162),(1387,102816485294234),(1393,981904030141407378),(1395,589330491615048968907691212942),(1404,1121529913046163637),(1406,9335169527061702738093),(1407,106115557187752),(1413,9335124487216131694765),(1414,1139539913509036205),(1416,8781492448434943377550),(1418,15503966383),(1420,1085498367852011693),(1425,71032730812578761746538634),(1429,16175194339),(1430,1139547611231781052),(1433,9335151511563211866284),(1437,76473745672675222737191064),(1438,1085496717980590253),(1439,1121530463741853863),(1443,1657391190910009447),(1445,139101174456496),(1446,1121528814205739184),(1447,1121528813870096557),(1449,1139547610761617589),(1450,1121528814339752105),(1453,1139544862318485692),(1465,106114617442461),(1469,139101174358189),(1475,1071984816164249742),(1481,19193782298),(1482,19193880635),(1485,9298276039463032750258),(1486,13208386729564038815782),(1490,71939831077705953421156518),(1497,9187577558970112794774),(1503,13355924648408021327914),(1505,981870491076845706),(1514,15973703895),(1516,118210050842771),(1519,106115422871725),(1523,8043694750228364476572),(1525,1058449279075877039),(1528,1099011914909573335),(1530,6899906535768945041562),(1533,842273747176325270),(1535,8191349782456284315798),(1538,132504104591520),(1547,76171182144862937689759914),(1553,8671010152272834715817),(1554,71939166783244619765596315),(1556,846779546028318867),(1557,139104933011688),(1564,122610243788823),(1569,1139543212648317098),(1580,1094502817254269129),(1581,3154427926),(1588,11807033199947460640833),(1589,2342934),(1595,134702188298408),(1601,837770148085809267),(1602,13208337187768711438383),(1605,1914089222441812010),(1608,1085498367852257456),(1609,9187573052624927580329),(1621,106114617417881),(1629,136904768585881),(1634,13872496542763753201720),(1637,1058470171944280203),(1640,139104396075184),(1641,11142315362309506523183),(1644,111829881547431942942285874),(1646,1094477526070583465),(1655,626472622208528154501192302766),(1657,28790415415),(1659,9335137985368885264541),(1661,6899906535768945041547),(1662,109412029908202684592807978),(1671,1441222253865263145),(1689,1139543211641364653),(1694,9335174030110232346781),(1695,3506304),(1711,3383424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572502 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1afc3c580bd0c39 0x4bc22582a90cb6 0x1c9c21a846b058a 0x14e44478c2b00f6) (w 0xa438a86db000e 0x1b7c03380310dd2 0x1c5203dc02d0026 0xa403380938c6e)) (q (w 0x8cc2fd87f10026 0x1cb40f58715011e 0x19c01886e900f6 0xa401686db0dbe) (w 0x6a403c40af8026 0x1b7c0338031000e 0x110402c802d0026 0x11ec04f407980f6))) (q (q (w 0x6f401c845100f7 0x19c0d48013058a 0x25840578127010e 0xb436f800700f2) (w 0x2cec2b4403980b2 0x2a0c4b1847d00f6 0x7405781270072 0x1b7c033807912c2)) (q (w 0x1c0d48013005a 0x282c04e83d6805b 0x16445ad83930352 0x210405480c10982) (w 0xb41a88013000e 0x741de87148073 0x2394356807f011e 0xa436d81a900ca)))) (q (q (q (w 0x1ee43df84530072 0xb5419984ad02be 0x3042c88b5b0726 0x130426e80130152) (w 0x1c01683511082 0x1c1a884c1117e 0x1c6201cc02d1082 0x205405d83ed021e)) (q (w 0x31dc4ad85e91002 0x10040e881d30f1e 0x6a42c88cd116b6 0x130400980290db6) (w 0x310c0af80390e4e 0x210426e87bf0606 0x166003802d06a2 0x4c02c82950f51))) (q (q (w 0xd4442080070352 0x1af45414059805a 0xb4420800706a2 0x16422088210026) (w 0x21041a884c10072 0x1e0098007005a 0x1c366880f1081 0x1824092402d8026)) (q (w 0x1c36681c70c16 0xb14009802d149e 0xf1c55740398026 0xb404a8aae80b3) (w 0x4c30581250072 0x10a016c0070d9a 0x12b42c880f70666 0x5dc26481a70f66))))) (q (q (q (q (w 0x13a401687e9038e 0x4c00386cd0072 0xe66688840805b 0x1ba415480a70d7d) (w 0x10e009802d052a 0x1cb40af85390add 0x10c30388af04be 0x1b6c37486bf017a)) (q (w 0x9cc0148039149e 0x4c01682950552 0x1fe400386cd09d2 0xa8c15380070d9a) (w 0x1b3201cc013005a 0xa8c15380070ff2 0x302021c013005a 0x10c42084e301f2))) (q (q (w 0xa5401c80070d9a 0x1ab2021c013005a 0x187434f87150fe6 0x1fc442885130a56) (w 0x9cc45786070c06 0x10dc0f582a90d7e 0x1b3422187930e4e 0x2943968729000e)) (q (w 0x293c03582a7024a 0xe401682a30086 0xaa435f80bd0026 0x1ba407e8013005a) (w 0xb6009802d052a 0xd4201ccb9b0e59 0x148c3964043805a 0x138c01488ec80cb)))) (q (q (q (w 0x4c00386cd039e 0x1b340e780430042 0x27ea033c013000e 0x1b7a035c949017a) (w 0x1b7a033c02d00ce 0x30140094079805a 0x6ea03dc0070d9a 0x10c162856b149a)) (q (w 0x1c3668079039e 0x33cc30340878026 0x19c0af81eb04b6 0x2d54059409581fa) (w 0x1b342718013039e 0x21a04ec043000e 0x1e44078067032a 0x21e00386cd0026))) (q (q (w 0x1b340098195101d 0x49204fc067000e 0x141c162848106ce 0x211c1ea8387013e) (w 0x27e02180870026 0x1ba405e891107b9 0xb1435f8273013a 0x27c07e8115011e)) (q (w 0x19c0af807900f6 0x1b7a033c0130e2a 0x1c3668079839e 0x1b7a03dc02d0026) (w 0x1b3403d806709c6 0x1b7a033c02d000e 0x1b3403380110616 0xa033c02d000e)))))) (q (q (q (q (q (w 0xa41e380211922 0x138c162809d010e 0x10c00980070d9a 0xc04a87148007) (w 0xb14139809d0dd2 0x1b7c033872d0026 0x1b340168079005a 0x1d2c001c013000e)) (q (w 0x4e0018214800f 0x173a010c003107d 0x23c010402d8006 0x19e00187a28087) (w 0x1a1a03cc0030575 0x1ee00184050976 0xfa043c8130e59 0x131c02c403f887a))) (q (q (w 0x1660948b530062 0x1cb204ac36f0e59 0x7ec396409d83ee 0x29629f872c813f) (w 0x1cb2053c5430e59 0x1ebc39640a9887a 0x2c62858442815f 0x1cb2059c51b0e59)) (q (w 0x14ec39640bf8a3e 0x32e00185608183 0x1602066c00309ed 0x7fc39640d38006) (w 0x376100872c81ab 0x18ba074c50b0881 0xc6af40f78006 0x3f6001859481f3)))) (q (q (q (w 0x1752080c0030b35 0xc69f41038006 0x43e00186128213 0x1cb2088c0030c2d) (w 0x294c39641138d0a 0x46657c872c822f 0x194208dc50b05c5 0xc32b41298006)) (q (w 0x4ee5f8872c825f 0x1cb209ec50b15f9 0x288c39641458f3e 0x526596872c828f) (w 0x1cb20a5cc2b0e59 0x1c4396415194c6 0x54e52d872c80e3 0x1cb20aacc590e59))) (q (q (w 0x259439641598ffa 0x58600188ca82bb 0x10aa0b1cc930e59 0xc38741698006) (w 0x5d60018d0e82db 0x1cb20bdc0030ea5 0x142c3b6417d8946 0x61e4f8872c830b)) (q (w 0x33ba0c4c50b0bfd 0xc3d0418b8a16 0x65e0018c68831f 0x1cb20ccc3d90e59) (w 0xc252419d94de 0x686144872c833f 0x1cb20d1c55b0e59 0xc54541a58f96))))) (q (q (q (q (w 0x6ae2e0872c834f 0x12fa0d6c3770e59 0x184439641b18006 0x6de3ca872c836b) (w 0x1820dcc50b1409 0x202030c0030a16 0xac39640818006 0x35e06b872c8057)) (q (w 0x1cb203ec50b00f9 0xc48440238046 0x6f600189168377 0x1cb2008c0110e59) (w 0x2b439641c199ba 0x2ae055872c815b 0x1cb2006c0030019 0xc04d40c38186))) (q (q (w 0x2de05b872c8137 0x1cb2017c003005d 0xc078400b8016 0x3c628581048007) (w 0x1cb2082c31b0e59 0xfc39641c583ea 0x7e00f86fa807f 0x1bea0e9c60f0581)) (q (w 0x10dc64541d58026 0x11b45ce41d7821e 0x1bac46486d083b3 0x1b5c01041db8dda) (w 0x326064810c83c3 0x74a0d6c0a90359 0x2a401941d38ea2 0x7b633680cc83cf)))) (q (q (q (w 0x159a0f7c1550a01 0x2cac39786fb0fee 0x7440cd858d0a56 0x133c1128b2b0a0a) (w 0x7ce41886fa83e3 0x23c62d88bf0dc1 0x7440e486cd03e6 0x1c9a0fac4cf044a)) (q (w 0x1b34394870b0136 0x334427084e309be 0x133c38a81f50a0a 0x17dc0cb409b8fda) (w 0x1b4c004840f0d66 0x1b34453826f01b6 0x138c0f481df00e2 0x1fc03189530a12))) (q (q (w 0x7bc09d80fb13d2 0x4404a8bff02aa 0x8943f681f10136 0x1034267811f0246) (w 0x1bec3fb807880c7 0x9cc07e8615044a 0x133c0318591054e 0x1c626f852e80c7)) (q (w 0x10340cd8b4d13ad 0x133c031802b0292 0x1ab402f86fa8057 0x61420683051462) (w 0x89c289405f8056 0x1e602f832a80c7 0x145405d835f11c5 0x1b340ed81eb02f6))))))) (q (q (q (q (q (q (w 0x11fc03c859709c6 0x1a2c295822508d6 0x3a4621810110a2 0x9cc52c8b4f032a) (w 0x17c69984cf0b22 0x16440cd85090056 0x6ea02fc4cf00be 0x1cca028c6e300a2)) (q (w 0x21d406886ff045a 0x16f402881eb04b6 0x62c36680fd0bfa 0x61411280e9159a) (w 0x17c09e829d04e6 0x17c09e80710056 0x34f4299402b8056 0x40431a80f080a3))) (q (q (w 0xf041e38a310e2a 0x524299841500a2 0x146156802b099e 0x17e02882ad0279) (w 0x5d41208cd30519 0x18542f882bf0582 0x1c1439f873701fa 0x15c456686cd03e6)) (q (w 0x1c602880e7031a 0x2ac03888bf19ed 0x1c626782ad00be 0x20c43458c850df9) (w 0x1374280846b0202 0x43a03cc435010e 0x1404235844b0cb2 0x10d403c87370dc2)))) (q (q (q (w 0x229c3668c43010e 0x1c426e8cd10392 0x14408f8123044a 0x14609884cf00be) (w 0x133c08f811d0b21 0xac15381d1149e 0x1fbc081402b80a2 0x12d40eb4051918e)) (q (w 0x1c640686cc80bf 0x10203cc07f0041 0x72c540408784a6 0x2565bd82cb058e) (w 0x1ba204dc0f90cd9 0x11ac14781a500d6 0x9cc35f80cd024a 0xb1c5b981cb038e))) (q (q (w 0x1b6c3cc809b0596 0x1ae04a872b0052 0x1abc5a380150199 0x14ac040832f04ae) (w 0x1a4413f866d00ca 0x1f4c066401581f2 0x95c0b2832f0a62 0x19b400a8435092e)) (q (w 0x1cbc13f8103116e 0x1e6407c86910e62 0x1cac03580950dd2 0x2dcc35f40158e52) (w 0x1cc400a80819326 0x25437480fd0b7a 0x540ef8080802b 0x3f42de87310dd2))))) (q (q (q (q (w 0x10d42474015812a 0x13b40af81b3092e 0x2d1c09287270186 0x1cbc39581cb038e) (w 0x1e6400a82cb0103 0x40c45b80f90cda 0x56394806b012a 0x1cc400a89d101e5)) (q (w 0x1cac035872f012a 0x12a00acc050e52 0x2d54407850715fe 0x12e0e784e30052) (w 0x280438c8bd50e29 0x42407087f100ae 0x1b6c3988507091a 0x12c01481cf09c6))) (q (q (w 0x5ec056871480af 0x42405e87f10c3a 0x2d2c15486e90d7e 0x1ae13980290db6) (w 0x141c02b8195094d 0xa40e784e300d6 0x7ac01c4057901e 0x271c06c845503be)) (q (w 0x1cc428386e90d7e 0xac5ef89b3032a 0x138c01486db0246 0x15c407804b039e) (w 0x3640f580648057 0x5b2025c9c708aa 0x1afc05e804b02be 0x1ba410c82a10442)))) (q (q (q (w 0x141c1c58aff024a 0x73c27186db0e62 0x15c40782730052 0x4e45d2404b8056) (w 0xa8c5a58125153a 0x203c02b802b0096 0x1c52015c1cf09c6 0x1b6c5ea80438086)) (q (w 0xa4c39880510cde 0x1cac1628b4b04e6 0x12e01487290056 0x1764197852b034d) (w 0x46400d805f004a 0x2d1c066872f08de 0x10fc12a87310f32 0x3e4336820d0e4e))) (q (q (w 0x1ca43958103116e 0x7640318cc48037 0x414397852b0aa2 0x214400d80591666) (w 0x49408086890d16 0x2f7c02581cb0586 0x1cac00a86db0352 0xa439387290056)) (q (w 0x3cc3c9872e8037 0x2c4162827315fe 0x1cc400d872b0e52 0x4407640258056) (w 0x4243f880250b32 0x202012c0290db6 0x71c0e58125034a 0x12e39580cd08d6)))))) (q (q (q (q (q (w 0x12c0588a7101d9 0x94066816b08d6 0x40c3f8866d116e 0xa436d810901f2) (w 0x1e6400d87290e56 0x4ac58a40258056 0x1cac00d8025006a 0x252435f401b8056)) (q (w 0x8404186ad0f6e 0x1b6c15a81090fe2 0x5400d86e90052 0x13bc015816a802b) (w 0x6d421f4015802a 0x9657f8bea8037 0x54c585836b0249 0x2a427681e70302))) (q (q (w 0xd60e681c28057 0x7e2025c7cf0565 0x4e401a4051852e 0x59c0cc403589da) (w 0x166008843280af 0x17e3c686cb0299 0x1b2c5888ad70249 0x2022031c4e90302)) (q (w 0x6c07040658b2e 0x52c1e8811302b6 0x442cb81590182 0x139420186208037) (w 0x1cac394828700f6 0x53c0ea86fb0e62 0x56c2b4852b0e32 0x107a035c1cd0396)))) (q (q (q (w 0x165c09a823901aa 0x24a03dc11f0242 0x44040c1090fe2 0x7400d806b00f6) (w 0x28c418889308037 0x70c2b6813707a6 0x58c02c8597170e 0x2da035c01d0036)) (q (w 0x47c0908beb0096 0x2e5415c86d080f7 0x1c5408487f11402 0x1ee008871900f6) (w 0x1fbc29580d30e61 0x202c2e48b3f0966 0xac4337809700ca 0xb1438a811504e6))) (q (q (w 0x48403d80290596 0x6c0b18719023e 0xd1c00880470092 0x7402c806b00b6) (w 0x277c1c186e880d7 0x12842c6858b04e6 0x6fc03281a102be 0x3040c383d107a6)) (q (w 0x165c02d806b02b2 0x7400d81630022 0x2dc025826a80b7 0xcc02480470166) (w 0x15a400f86cb0302 0x7340e5815b033a 0x16400d816300b6 0x6e08f8121003a))))) (q (q (q (q (w 0xa400fc01103c2 0x12609a8178808f 0x11c06e80a1047a 0x16400280110036) (w 0x12411c4005803e 0x1600f8047000a 0x1cac3cc835d005d 0x53c39886fb0fee)) (q (w 0x1b2c1a381e28037 0x165c07a8417024a 0x49200fc0110346 0x9bc588880500a2) (w 0x11e1158020805f 0x582024c5971631 0x1c2c35f86e9017a 0x214010404b885e))) (q (q (w 0x2c8c43f811a80b7 0x2ecc00e406b8b2e 0x4600881a280f7 0x21608487f10c6d) (w 0x2efc24a819102dd 0x143c1174093860e 0x85a04ac2470196 0x93429a806d03ca)) (q (w 0x16ac16685c304ea 0x1ca036c1330bbe 0xb6407b407383a6 0x26e0c183fc812f) (w 0x2860c9819b04dd 0x4b464183ab126d 0x10c402c81410692 0x6f437440ab885a)))) (q (q (q (w 0x2de21680ad8e32 0x2f6092817317e9 0x2f2043c0870e5d 0x291c01b86cd0572) (w 0x2dc21680bb1076 0x188c01740bd805a 0x165c09c81430812 0x1ca43d88468805f)) (q (w 0x165c01780650162 0x1ca42a88092805f 0x2ec01780e900d6 0x43404580890d7e) (w 0x954366802100ce 0x32408788a50c62 0x1c6436d81090fe2 0x1b1400e86ac805f))) (q (q (w 0x4243f8802f0352 0x10c402c80bd0db6 0xbe05b8335085a 0x1b6a033c08302d1) (w 0x743568067006e 0x1ca201bc3350d9a 0x9cc2ec893319fa 0x43c0098cfb114a)) (q (w 0x4d409f81b30012 0x2ac09680e90e4e 0x164127824b17b2 0xbc05b82550862) (w 0xa437d80370352 0x1c6419a80070192 0xa437d8041085a 0x10601486fb010e)))))))) (q (q (q (q (q (q (q (w 0x26408582770141 0xcd400380410d5a 0xde01b802f016e 0x1fcc0ad821d114d) (w 0x9cc3dd826f04da 0x1bec41880130e5e 0xb405d883b127e 0xdc36d802f016e)) (q (w 0x4243f8817f085a 0x119a009c0370db6 0x63a016c15702b6 0x314088402f811e) (w 0x1b6c07586e8806f 0x16c35640418df6 0x10a02dc0130e2a 0x7a021c6db0026))) (q (q (w 0xa6c0cc401f8152 0xe7202bc05700cf 0x1a242db8635012a 0x1c52035ca010b96) (w 0x1b2c09240838026 0xd22043c0f5068e 0x16c00e8c6b00fe 0x20c08487f10c6e)) (q (w 0x22e3b587188113 0x6e2049c0b902d5 0x1aa031c06301fe 0x18d4132406b811e) (w 0x23c500806b0b96 0x2c3460b80e280d7 0x21241a388aa812b 0x172c21a885e8133)))) (q (q (q (w 0x23c1b18a9702e2 0x33c02840a983d6 0x3d41f9806280a3 0x24452a40638302) (w 0x16c01d80090b4e 0x332c02d8797009a 0x3a402d801d010a 0x22400987150866)) (q (w 0x492055c70b110a 0x62402d8009120e 0x492058c05b0f2e 0x90c05840b78312) (w 0x2240748b3d0156 0x21a058c05b003a 0x2ac12180b10076 0x7404480e9167a))) (q (q (w 0xbc36d40b180b6 0x10bc38c802f8dd2 0x2f605880ab0106 0x2d41e0806b0db5) (w 0x1f4007872f00ee 0xd1c077805f1976 0x60407a8485010e 0x2cf404180b1017a)) (q (w 0x2ac21780131456 0x224074805b003a 0x165c0bb8094801f 0xec04380b680bf) (w 0x20a035c24300b6 0x3c02f806b005e 0x7404480e90156 0x10bc009804700b6))))) (q (q (q (q (w 0x2ac007805f00d6 0x16c00e808901d2 0x21c0ee80e280d7 0x3c02f806b0302) (w 0x3a402d801d0156 0x212c226400f8112 0x17e0e4859705b2 0xb64094812701c9)) (q (w 0x22438587290e4e 0x1ae0098715001e 0x1004139827b0af9 0x14440cf81b10a56) (w 0x40c1b1808b10ca 0x1bec37485510e32 0x22438a806b085e 0x22035c00f0026))) (q (q (w 0x42c52280190efa 0x6602d801d1276 0x8440008055006d 0xd8c66c8425025e) (w 0xb7c385842f0e32 0x64093812905b2 0x40c3f8864710ca 0x1ca439385510212)) (q (w 0x89403582550e2a 0x600780130112 0x20200ccc390041 0x320a000c0130002) (w 0x11ac11c8569043a 0x4a4224872f024e 0x4c38a82d9008a 0x10bc0de8718806f)))) (q (q (q (w 0x1a2c37480370e16 0x49c09640378202 0xb6402281290e5e 0x15649d823e808b) (w 0x49c0308b3f0eb9 0x4bc0ef852b00aa 0x10bc38c836319b2 0x154401b80450e16)) (q (w 0x1c5439487270e56 0x40c43281090fe2 0x22400081010d16 0x6021800f0026) (w 0x23c037400f820e 0x4c0008715001e 0x2e4012804b00a6 0x402d8cab039e))) (q (q (w 0xbe0178714804b 0x6a400780a90dd1 0x4c38a84330682 0x2f9c573834e801f) (w 0x32ac092828f009e 0x165c0c084391846 0x1c6201bc00100b6 0x4c2198037001e)) (q (w 0x3e01280750922 0x4014802f008d 0x2f7c00040258026 0x40078014805f) (w 0x12a007c05b003a 0x7400080251956 0x21c00a402580b6 0x407486330242)))))) (q (q (q (q (q (w 0xbe02d801d005e 0x3a401880330029 0x10cc017805b003a 0x4c000800f004a) (w 0xa40318014805f 0x10bc02d801d01d2 0x40078025005e 0x50404e82388003)) (q (w 0x40d5400f8002 0xbe0e483e2804b 0xce00080790389 0xaac05381ad02f9) (w 0x20a201bc0010046 0x51a01ac0350696 0x16ca022c0010282 0xb62cb82f1005a))) (q (q (w 0x11e000812100ad 0x5440288ae3022d 0x5a027c0010026 0x1a403c80df17f6) (w 0x10fc3158ad30f6a 0x4840918011013e 0x26421f40518002 0x4c2cb800b028a)) (q (w 0x37a005c1730002 0x15ec050819b1852 0x4940b9800b002e 0x702029c0510b2e) (w 0x14c02c40558002 0x2b402d801d0002 0x27c14b866880a7 0x492008c0010022)))) (q (q (q (w 0x265a02bc00100ce 0x11436d86bf000e 0x16c00e8719015a 0x1ca003c0130e2a) (w 0x11c02780bb0fee 0x11436d808f0df6 0x1c5402d801d015a 0x1792023c0070026)) (q (w 0x15c09287cf02e6 0x2b402d801d008e 0x11e003800100b2 0x1cbc01580d70035) (w 0x11c0028035005a 0x16c00e8045000e 0x1e0008059015a 0x14c00dc0550109))) (q (q (w 0x1c056805b003a 0x1872015c0130e2a 0x49c0ef808f0ef2 0x2c568826b0db6) (w 0x2ec3e781730536 0x402c8057024a 0x2b400880130e2a 0xac00d805b003a)) (q (w 0x2b402d801d000e 0x7a003c0130e2a 0x24fc02d400b8002 0x1c00580148023) (w 0x2e02d801d015a 0x1743da80270169 0x10fc5698bc300d2 0x16cc00480af0072))))) (q (q (q (q (w 0x14c02880050396 0x402c800b002e 0x4400980310052 0x16c00e80ad000e) (w 0x102003c04b000b 0x3c36d808f0fee 0x4c38a805b003a 0x3e423581ec8017)) (q (w 0x15a401b872b0f32 0x2c01f80a5004a 0xba003c0070002 0x5ac02d801d0b2e) (w 0x1c002842f024a 0x1e0098715010a 0x1a005c35302d5 0x10bc02d801d0126))) (q (q (w 0x25ec0b54007800a 0x16c00e8033024a 0x740058005085e 0x2e002842f00b6) (w 0x8c52586bd0249 0x14000804b0822 0x3e002842f02d6 0x1bec37487f70005)) (q (w 0xe005800f0e62 0x60c2b483e70915 0xec05283d31462 0x740008121022e) (w 0x332a005c05b000a 0x124004807b0166 0x295411d812501ba 0x743cb80050002)))) (q (q (q (w 0x1c005807900b6 0x4c38a80850006 0x17c194806c8007 0x9443958097018e) (w 0x740d4835b1726 0x234081872f00b6 0x10bc38587270042 0x185408487f1000a)) (q (w 0x634080868b01fa 0x1fc52a81c5024a 0x7437d86e90042 0x894009871500b6) (w 0x2e0218001000e 0x494093805f0e55 0x1a2c52a823d06b6 0x1c2c010810100fe))) (q (q (w 0x74000815d0e4e 0x10fc009871500b6 0x1c002842f0006 0x6436d40038016) (w 0x6da001c0050006 0x176c4b980090122 0x16c00e800101aa 0x4c0018081000a)) (q (w 0x2b5c1f887b48007 0x14000809f0c56 0x1e02d801d0302 0xc02d8cab0039) (w 0x2d2004c0050096 0x27e41ca840b106e 0x28c665809b017e 0x309409b8ad3009a))))))) (q (q (q (w 0x24fc0e580ff00ca 0x1c0c08125007a 0x1421780010b2e 0x4c01880890052) (w 0x16c00e800317be 0x16c00e80150012 0xe4cf80018006 0x1636680010615)) (q (w 0x1c2003c0011341 0x1c0b540018002 0x14000816a800f 0x6ba002c00d0003) (w 0x2607e85f10fc2 0x1a002c0050df5 0x2400040038006 0x280290006))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h48 h55 h59 h61 h79 h92 h95 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2572502 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,Z2329,Z3591⟩,⟨(R u15 Z513 15),Z1508,Z2691,Z3848⟩,⟨Z720,(R (R Z1850 u68 68) u104 104),(R (R Z2906 u104 104) u128 128),Z4075⟩,⟨Z1064,(R u34 Z2119 34),Z3203,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R u63 Z2394 63),Z3641⟩,⟨(R Z560 u79 79),Z1538,Z2733,Z3885⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z4130⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),(R u63 Z3269 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1395,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩,⟨Z628,(R (R (R Z1631 u16 16) u24 24) u31 31),Z2781,Z3955⟩,⟨Z961,Z1958,Z2997,Z4161⟩,⟨(R Z1179 u95 95),Z2223,Z3357,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R Z2642 u123 123),Z3805⟩,⟨(R Z667 u79 79),(R (R Z1768 u33 33) u36 36),(R u127 Z2840 127),Z4048⟩,⟨Z1025,Z2065,(R Z3094 u59 59),Z1025⟩,⟨Z1236,(R Z2302 u61 61),Z3517,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1285 u81 81),Z2361,Z3596⟩,⟨(R u15 Z524 15),Z1515,(R Z2695 u114 114),Z3860⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z1872,(R (R Z2911 u104 104) u128 128),Z4104⟩,⟨(R Z1072 u81 81),(R u98 Z2148 98),Z3223,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1344,(R u63 (R u15 Z2401 15) 63),Z3665⟩,⟨Z595,Z1542,(R Z2747 u125 125),Z3925⟩,⟨Z922,(R u40 (R u34 Z1906 34) 40),(R (R Z2964 u123 123) u125 125),(R (R Z4136 u48 48) u112 112)⟩,⟨Z1129,Z2201,Z3318,Z1129⟩⟩,⟨⟨Z345,Z1404,(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u15 Z633 15),(R (R Z1656 u95 95) u128 128),Z2788,Z3960⟩,⟨(R Z965 u81 81),Z2000,Z3007,Z4165⟩,⟨Z1212,Z2253,Z3462,Z1212⟩⟩,⟨⟨(R u65 Z450 65),Z1490,(R Z2646 u123 123),Z3817⟩,⟨(R (R Z693 u6 6) u16 16),Z1780,(R u127 Z2847 127),(R (R Z4056 u48 48) u112 112)⟩,⟨Z1038,Z2091,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1038⟩,⟨Z1247,Z2307,Z3538,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1297 18),Z2365,Z3616⟩,⟨Z541,Z1528,Z2700,Z3873⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),Z1881,(R (R Z2933 u59 59) u61 61),Z4113⟩,⟨(R u18 Z1083 18),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),(R u127 Z2425 127),Z3686⟩,⟨(R Z613 u68 68),Z1551,(R Z2752 u125 125),Z3937⟩,⟨Z936,(R u34 Z1922 34),Z2977,(R (R Z4140 u48 48) u112 112)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2209,Z3325,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1412,Z2621,Z3774⟩,⟨Z651,(R u98 Z1736 98),Z2795,Z4034⟩,⟨(R u18 Z972 18),(R Z2007 u104 104),(R Z3016 u114 114),(R u18 Z972 18)⟩,⟨Z1223,Z2265,Z3467,Z1223⟩⟩,⟨⟨Z478,(R (R Z1499 u95 95) u125 125),Z2665,Z3830⟩,⟨Z708,Z1791,Z2855,Z4063⟩,⟨(R Z1046 u17 17),Z2103,Z3177,(R Z1046 u17 17)⟩,⟨(R Z1256 u17 17),Z2315,Z3543,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1319 82),(R Z2377 u112 112),Z3632⟩,⟨Z548,Z1533,(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1893,Z2946,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z1109 82),Z2170,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z244,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3722⟩,⟨(R (R Z617 u68 68) u92 92),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2762,Z3946⟩,⟨Z950,(R u98 Z1948 98),(R Z2991 u50 50),Z4157⟩,⟨Z1167,(R Z2219 u123 123),Z3335,Z1167⟩⟩,⟨⟨Z429,Z1453,Z2632,Z3789⟩,⟨Z663,Z1763,(R Z2804 u114 114),Z4040⟩,⟨(R u82 Z1000 82),(R u40 (R u8 Z2015 8) 40),Z3083,(R u82 Z1000 82)⟩,⟨(R Z1232 u72 72),Z2276,Z3493,(R Z1232 u72 72)⟩⟩,⟨⟨Z498,Z1503,Z2680,Z3837⟩,⟨Z713,(R Z1796 u97 97),Z2886,Z4069⟩,⟨Z1057,(R Z2112 u97 97),(R Z3198 u61 61),Z1057⟩,⟨Z1267,(R Z2325 u125 125),Z3575,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,Z2335,Z3593⟩,⟨(R u15 Z518 15),Z1509,Z2692,Z3849⟩,⟨Z721,Z1852,(R Z2907 u128 128),Z4076⟩,⟨Z1065,(R u34 Z2125 34),Z3220,Z1065⟩⟩,⟨⟨(R u1 Z212 1),(R Z1337 u92 92),(R u63 Z2396 63),Z3644⟩,⟨(R Z564 u79 79),Z1539,Z2736,Z3886⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),Z4131⟩,⟨(R u82 Z1120 82),Z2197,(R u63 Z3271 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1399,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3737⟩,⟨(R u15 Z630 15),Z1646,Z2782,Z3956⟩,⟨Z962,(R (R Z1984 u7 7) u55 55),Z2998,Z4162⟩,⟨(R Z1180 u95 95),Z2233,Z3408,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1478,Z2643,Z3806⟩,⟨(R Z668 u79 79),Z1777,(R u127 Z2841 127),Z4050⟩,⟨Z1027,Z2076,(R Z3096 u59 59),Z1027⟩,⟨Z1239,Z2303,Z3524,Z1239⟩⟩⟩,⟨⟨⟨Z88,(R Z1286 u81 81),Z2362,Z3602⟩,⟨(R u15 Z529 15),Z1516,(R Z2696 u114 114),Z3861⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),(R Z1874 u33 33),Z2912,(R (R Z4105 u48 48) u112 112)⟩,⟨(R Z1074 u81 81),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1349,(R u63 (R u15 Z2402 15) 63),Z3670⟩,⟨Z598,Z1545,(R Z2748 u125 125),Z3929⟩,⟨Z924,(R u34 Z1910 34),Z2965,(R (R Z4137 u48 48) u112 112)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2203,Z3319,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1406,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u15 Z634 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2789,Z4019⟩,⟨(R Z966 u81 81),Z2002,Z3010,Z4166⟩,⟨Z1213,Z2257,Z3463,Z1213⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2647,Z3823⟩,⟨Z698,Z1781,(R u127 Z2849 127),Z4059⟩,⟨Z1039,Z2093,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1039⟩,⟨Z1248,Z2309,Z3539,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1299 18),Z2374,Z3618⟩,⟨Z542,Z1529,Z2719,Z3874⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1886,(R (R Z2934 u59 59) u61 61),Z4114⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),(R u63 Z3235 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),(R (R Z2430 u79 79) u112 112),Z3718⟩,⟨(R Z614 u92 92),Z1552,Z2753,Z3938⟩,⟨(R Z938 u17 17),(R u98 Z1936 98),Z2978,Z4153⟩,⟨Z1156,Z2211,Z3328,Z1156⟩⟩,⟨⟨(R u1 Z417 1),Z1413,Z2623,Z3784⟩,⟨Z652,(R u98 Z1739 98),Z2799,Z4035⟩,⟨(R u18 Z974 18),(R Z2008 u104 104),(R Z3017 u114 114),(R u18 Z974 18)⟩,⟨Z1226,Z2269,Z3488,Z1226⟩⟩,⟨⟨Z486,Z1500,(R (R Z2673 u36 36) u50 50),Z3832⟩,⟨Z709,Z1792,Z2859,Z4064⟩,⟨Z1051,Z2106,Z3192,Z1051⟩,⟨Z1262,Z2317,Z3559,Z1262⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u82 Z1322 82),(R Z2378 u112 112),Z3633⟩,⟨Z554,Z1534,(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z1894,Z2947,Z4127⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),(R u63 Z3265 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z281,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3724⟩,⟨Z618,(R (R Z1628 u24 24) u31 31),Z2767,Z3949⟩,⟨Z951,(R u98 Z1949 98),Z2992,Z4158⟩,⟨Z1168,(R Z2220 u123 123),Z3337,Z1168⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1469 u31 31) u61 61),Z2633,Z3792⟩,⟨Z664,Z1764,(R Z2805 u114 114),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u82 Z1009 82),(R u40 (R u8 Z2021 8) 40),Z3088,(R u82 Z1009 82)⟩,⟨(R Z1233 u72 72),(R Z2297 u61 61),Z3495,(R Z1233 u72 72)⟩⟩,⟨⟨(R Z509 u66 66),Z1504,Z2681,Z3839⟩,⟨Z716,(R u98 Z1827 98),Z2889,(R (R Z4070 u48 48) u112 112)⟩,⟨Z1058,(R Z2114 u97 97),(R Z3199 u61 61),Z1058⟩,⟨Z1268,(R Z2326 u125 125),Z3578,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),Z2337,Z3594⟩,⟨(R u15 Z519 15),Z1510,Z2693,Z3854⟩,⟨Z722,Z1855,(R (R Z2909 u104 104) u128 128),Z4077⟩,⟨Z1069,(R u34 Z2128 34),Z3221,Z1069⟩⟩,⟨⟨(R u1 Z213 1),Z1341,(R u63 (R u15 Z2398 15) 63),Z3651⟩,⟨Z565,Z1540,Z2739,Z3923⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1904 u97 97),(R (R Z2961 u123 123) u125 125),Z4132⟩,⟨(R u82 Z1121 82),Z2198,(R u63 Z3273 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1400,Z2594,Z3738⟩,⟨(R u15 Z631 15),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2783,Z3957⟩,⟨Z963,Z1996,Z3003,Z4163⟩,⟨(R Z1181 u95 95),(R (R Z2249 u36 36) u48 48),Z3452,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),Z1479,(R Z2644 u123 123),Z3809⟩,⟨(R Z670 u79 79),Z1778,(R u127 Z2843 127),Z4053⟩,⟨Z1032,Z2077,Z3111,Z1032⟩,⟨Z1241,Z2304,Z3525,Z1241⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,Z2363,Z3613⟩,⟨(R u15 Z530 15),Z1525,(R Z2697 u114 114),Z3866⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R Z1875 u33 33),Z2921,Z4110⟩,⟨Z1076,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128),Z1076⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),(R u127 Z2420 127),Z3683⟩,⟨Z604,Z1546,(R Z2750 u125 125),(R (R Z3931 u48 48) u112 112)⟩,⟨Z934,(R u34 Z1911 34),Z2966,(R (R Z4138 u48 48) u112 112)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2205,Z3321,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1407,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z637,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z2793,(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z967 u81 81),(R Z2005 u104 104),(R Z3013 u114 114),Z4167⟩,⟨Z1215,Z2258,Z3464,Z1215⟩⟩,⟨⟨Z469,(R (R Z1496 u95 95) u125 125),Z2652,Z3826⟩,⟨Z701,Z1789,(R u127 Z2850 127),Z4060⟩,⟨Z1043,Z2096,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1043⟩,⟨Z1251,Z2311,Z3540,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1303 18),Z2375,Z3619⟩,⟨Z546,Z1530,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨Z815,Z1887,(R (R Z2935 u59 59) u61 61),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2488,Z3719⟩,⟨(R (R Z615 u68 68) u92 92),Z1606,Z2755,Z3944⟩,⟨Z948,(R u98 Z1937 98),Z2981,Z4154⟩,⟨Z1158,Z2214,Z3331,Z1158⟩⟩,⟨⟨(R u1 Z420 1),Z1447,Z2624,Z3786⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2801 u114 114),Z4038⟩,⟨(R u18 Z985 18),(R Z2009 u104 104),Z3071,(R u18 Z985 18)⟩,⟨(R Z1229 u72 72),(R Z2271 u112 112),Z3489,(R Z1229 u72 72)⟩⟩,⟨⟨Z491,Z1501,Z2678,Z3833⟩,⟨Z711,(R Z1794 u97 97),(R u40 Z2873 40),Z4067⟩,⟨Z1052,Z2109,Z3194,Z1052⟩,⟨Z1264,Z2320,Z3564,Z1264⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R u82 Z1323 82),(R Z2379 u112 112),Z3635⟩,⟨Z558,Z1535,Z2729,Z3883⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1898,Z2948,Z4128⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),(R u63 Z3266 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z282,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2525,Z3726⟩,⟨(R u15 Z621 15),(R (R Z1629 u16 16) u31 31),Z2768,Z3951⟩,⟨Z952,(R u98 Z1950 98),Z2994,Z4159⟩,⟨(R Z1176 u95 95),(R Z2221 u123 123),Z3339,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),Z2636,Z3794⟩,⟨(R Z665 u79 79),Z1765,(R u127 Z2834 127),Z4045⟩,⟨(R (R Z1021 u68 68) u92 92),(R u40 (R u8 Z2027 8) 40),(R Z3092 u59 59),(R (R Z1021 u68 68) u92 92)⟩,⟨(R Z1234 u72 72),(R Z2299 u61 61),Z3496,(R Z1234 u72 72)⟩⟩,⟨⟨(R Z510 u66 66),Z1506,Z2682,Z3840⟩,⟨Z718,(R u98 Z1828 98),Z2892,Z4073⟩,⟨Z1059,(R Z2115 u97 97),(R Z3200 u61 61),Z1059⟩,⟨Z1273,(R Z2327 u125 125),Z3579,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1283 u81 81),Z2339,Z3595⟩,⟨Z522,Z1513,(R Z2694 u114 114),Z3858⟩,⟨Z723,Z1866,(R (R Z2910 u104 104) u128 128),Z4078⟩,⟨(R Z1070 u81 81),(R u98 Z2145 98),Z3222,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),Z1343,(R u63 Z2399 63),Z3663⟩,⟨Z592,Z1541,Z2742,Z3924⟩,⟨Z917,Z1905,(R Z2963 u125 125),(R (R Z4135 u48 48) u112 112)⟩,⟨Z1126,Z2200,Z3317,Z1126⟩⟩,⟨⟨Z342,Z1401,Z2610,Z3739⟩,⟨(R u15 Z632 15),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2787,Z3958⟩,⟨(R Z964 u81 81),Z1999,Z3004,Z4164⟩,⟨Z1210,Z2252,Z3460,Z1210⟩⟩,⟨⟨(R u65 Z449 65),Z1481,(R Z2645 u123 123),Z3810⟩,⟨Z671,Z1779,(R u127 Z2846 127),Z4055⟩,⟨Z1037,Z2083,(R (R Z3118 u123 123) u128 128),Z1037⟩,⟨Z1245,Z2306,Z3536,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1290 18),Z2364,Z3614⟩,⟨(R u15 Z531 15),Z1527,(R Z2699 u114 114),Z3868⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),Z1880,Z2922,Z4112⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),(R u127 Z2422 127),Z3684⟩,⟨(R (R Z612 u68 68) u92 92),Z1548,(R Z2751 u125 125),Z3934⟩,⟨Z935,(R u40 (R u34 Z1917 34) 40),Z2971,(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2207,Z3323,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z1411,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨Z650,(R u98 Z1735 98),Z2794,Z4032⟩,⟨Z970,(R Z2006 u104 104),(R Z3015 u114 114),Z970⟩,⟨Z1217,Z2259,Z3465,Z1217⟩⟩,⟨⟨Z472,(R (R Z1497 u95 95) u125 125),Z2654,Z3829⟩,⟨Z707,Z1790,(R u127 Z2852 127),Z4061⟩,⟨(R Z1044 u17 17),Z2102,(R (R Z3123 u92 92) u128 128),(R Z1044 u17 17)⟩,⟨Z1254,Z2313,Z3542,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1311,(R Z2376 u112 112),Z3620⟩,⟨Z547,Z1532,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1892,(R (R Z2938 u59 59) u61 61),Z4120⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),(R u127 Z3260 127),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1388 u92 92) u95 95),Z2499,Z3721⟩,⟨(R (R Z616 u68 68) u92 92),Z1619,Z2757,Z3945⟩,⟨Z949,(R u98 Z1938 98),(R Z2990 u50 50),Z4156⟩,⟨Z1161,(R Z2217 u123 123),Z3333,Z1161⟩⟩,⟨⟨(R u1 Z423 1),Z1452,Z2630,Z3787⟩,⟨Z654,Z1746,(R Z2802 u114 114),Z4039⟩,⟨(R u82 Z997 82),Z2010,Z3082,(R u82 Z997 82)⟩,⟨(R Z1231 u72 72),(R Z2275 u112 112),Z3491,(R Z1231 u72 72)⟩⟩,⟨⟨Z497,Z1502,Z2679,Z3835⟩,⟨Z712,(R Z1795 u97 97),(R (R Z2881 u24 24) u55 55),Z4068⟩,⟨Z1053,(R Z2111 u97 97),Z3197,Z1053⟩,⟨Z1265,(R Z2323 u125 125),Z3572,Z1265⟩⟩⟩,⟨⟨⟨Z194,(R u82 Z1331 82),Z2382,Z3639⟩,⟨(R Z559 u79 79),Z1536,Z2732,Z3884⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),Z2958,Z4129⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),(R u63 Z3268 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z293,(R (R Z1393 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩,⟨(R u15 Z622 15),(R (R (R Z1630 u16 16) u24 24) u31 31),(R Z2779 u50 50),(R (R Z3952 u48 48) u112 112)⟩,⟨Z960,(R Z1955 u104 104),Z2995,Z4160⟩,⟨(R Z1177 u95 95),(R Z2222 u123 123),Z3341,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R Z2641 u123 123),Z3803⟩,⟨(R Z666 u79 79),Z1766,(R u127 Z2837 127),Z4046⟩,⟨Z1023,Z2064,(R Z3093 u59 59),Z1023⟩,⟨Z1235,(R Z2300 u61 61),Z3500,Z1235⟩⟩,⟨⟨Z512,Z1507,Z2690,Z3841⟩,⟨Z719,(R u98 Z1839 98),Z2898,Z4074⟩,⟨Z1063,Z2117,(R Z3201 u61 61),Z1063⟩,⟨Z1274,(R Z2328 u125 125),Z3589,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
