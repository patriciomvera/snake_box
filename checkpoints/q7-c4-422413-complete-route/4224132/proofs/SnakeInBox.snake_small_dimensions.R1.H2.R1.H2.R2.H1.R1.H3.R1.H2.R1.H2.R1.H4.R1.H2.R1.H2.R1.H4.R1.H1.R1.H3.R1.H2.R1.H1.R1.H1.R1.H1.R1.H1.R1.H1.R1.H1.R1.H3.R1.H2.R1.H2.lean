import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2570162 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446929) (lf 118211594469526) (lf 117657408552976)) (node (lf 7674638256168252850316) (lf 94298575369917379513745432) (lf 53332488683600) (lf 16912449571)) (node (lf 3959660571) (lf 581699) (lf 1990771) (lf 133055269191766)) (node (lf 1876141) (lf 5369315342) (lf 3260675) (lf 1876141))) (node (node (lf 13355786375) (lf 102816485367955) (lf 119311441764505) (lf 117657945423896)) (node (lf 14161240211) (lf 103366643826842) (lf 1941733) (lf 102266795671606)) (node (lf 120409073868939) (lf 6912925767) (lf 66528306159701) (lf 16912449632)) (node (lf 1384489) (lf 1728595) (lf 3309867) (lf 1384489))) (node (node (lf 5033287691) (lf 12685058227) (lf 121510733439179) (lf 117658213859356)) (node (lf 5838659603) (lf 68723839311901) (lf 66528037642281) (lf 12483035194)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 9298262528114529304756) (lf 16643981424)) (node (lf 10994520700901422022666) (lf 981902380739747986) (lf 3211591) (lf 10994520700901422022666))) (node (node (lf 139279) (lf 12282282134) (lf 53332555702301) (lf 12886237248)) (node (lf 963870385950048390) (lf 139100905971869) (lf 1941613) (lf 133053792796736)) (node (lf 352291) (lf 7315497035) (lf 68726792364093) (lf 352291)) (node (lf 26941189349391) (lf 14564368533) (lf 3244397) (lf 26941189349391)))) (node (node (node (lf 1204363) (lf 97318323159184) (lf 66526963769431) (lf 9664593936)) (node (lf 1812127763) (lf 33539064487979) (lf 6510280784) (lf 12885426222)) (node (lf 6107127827) (lf 630857) (lf 63779392602162) (lf 14630559834)) (node (lf 30239724216359) (lf 7583965261) (lf 3211543) (lf 30239724216359))) (node (node (lf 11208417415) (lf 133602945163411) (lf 136903762026649) (lf 10201382936)) (node (lf 99516339658901) (lf 1548349) (lf 57731273252903) (lf 12214599734)) (node (lf 981886983818403978) (lf 118210990497927) (lf 68727597867061) (lf 1876080)) (node (lf 7046897705) (lf 50033618214931) (lf 3309875) (lf 7046897705))) (node (node (lf 13624254603) (lf 16443220149) (lf 120960977551514) (lf 15369207836)) (node (lf 5838921751) (lf 106115557187757) (lf 136355080077512) (lf 12483166266)) (node (lf 1812127759) (lf 8560262142083443769480) (lf 66528305946681) (lf 138555109113976)) (node (lf 12550758539) (lf 5973385299) (lf 3162451) (lf 12550758539))) (node (node (lf 3154239499) (lf 35737953558569) (lf 121510733455517) (lf 14631067738)) (node (lf 84122774184073) (lf 1581121) (lf 13429788191944442740780) (lf 786499)) (node (lf 1400995) (lf 14027432139) (lf 68726725247036) (lf 1400995)) (node (lf 26391433494542) (lf 1761367) (lf 3309941) (lf 26391433494542)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 66526963769429) (lf 85772107743256)) (node (lf 5570256915) (lf 32989308665898) (lf 133056209641634) (lf 786478)) (node (lf 50031738707987) (lf 1876169) (lf 134706483585203) (lf 136354072559706)) (node (lf 56628540203047) (lf 7583965201) (lf 3227941) (lf 56628540203047))) (node (node (lf 92918464454791) (lf 8929043885775664726162) (lf 1794139) (lf 138548666662936)) (node (lf 1237015) (lf 68723839311931) (lf 56631426072614) (lf 12214730806)) (node (lf 103914386186389) (lf 5436416071) (lf 139104933028083) (lf 16644874360)) (node (lf 11879653513) (lf 102158438020455122562727954) (lf 3326269) (lf 11879653513))) (node (node (lf 13624500363) (lf 31339772698647) (lf 53332555817045) (lf 138548935098396)) (node (lf 118207768879251) (lf 139100906021045) (lf 1941675) (lf 12885450816)) (node (lf 1745010702) (lf 12175256454401242972170) (lf 66528238829624) (lf 1745010702)) (node (lf 7315267629) (lf 7852466261) (lf 3162467) (lf 7315267629))) (node (node (lf 385039) (lf 66524279136281) (lf 139103053717661) (lf 835619)) (node (lf 720660063086346376) (lf 4362567728) (lf 1135037413527748780) (lf 16643981379)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 139104597409980) (lf 10773348927599370633250)) (node (lf 62125695688749) (lf 48384350765078) (lf 3219847) (lf 62125695688749)))) (node (node (node (lf 2617434119) (lf 92487031319405306755432466) (lf 53332287234073) (lf 100065759117336)) (node (lf 10403111059) (lf 103916399648939) (lf 893029) (lf 917550)) (node (lf 102814874558603) (lf 125358554317000) (lf 134156727763122) (lf 835680)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 3309863) (lf 88859811084653856798556166))) (node (node (lf 900812294652502150) (lf 4094074931) (lf 50583642456138) (lf 100066027552796)) (node (lf 3691192343) (lf 68723570860077) (lf 62129454243881) (lf 105565599039546)) (node (lf 121506572181645) (lf 7047094345) (lf 139104933028053) (lf 16241279078)) (node (lf 1400875) (lf 133605361377491) (lf 3227973) (lf 1400875))) (node (node (lf 112710479093899) (lf 30239925518358) (lf 68725718605853) (lf 12215148598)) (node (lf 118209782145171) (lf 139101174472885) (lf 1859755) (lf 12885729344)) (node (lf 106113677861009) (lf 119860459298954) (lf 16712106200) (lf 106113677861009)) (node (lf 11879686285) (lf 16443416787) (lf 3178857) (lf 11879686285))) (node (node (lf 360314359609671688) (lf 35737953443865) (lf 1135028616763703452) (lf 16241279011)) (node (lf 972865490711117960) (lf 12953551024) (lf 62129655578704) (lf 14362124374)) (node (lf 1417385) (lf 8707854109071898132620) (lf 3162371) (lf 1417385)) (node (lf 62126769446959) (lf 118211661586583) (lf 9664053264) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 91882494582086001678942224) (lf 1777753) (lf 119856431841296)) (node (lf 7674638256168252850312) (lf 94300641405253634983526424) (lf 53332488683600) (lf 16912769148)) (node (lf 6107144219) (lf 614467) (lf 63228563054643) (lf 136353804124246)) (node (lf 1876149) (lf 5369282574) (lf 3293443) (lf 1876149))) (node (node (lf 10134610055) (lf 133603213615283) (lf 136903762043081) (lf 119856968712216)) (node (lf 14161436819) (lf 103366643761306) (lf 2007269) (lf 105565330604086)) (node (lf 837755303000948874) (lf 5839052807) (lf 66528306159669) (lf 835685)) (node (lf 3288670247) (lf 50033618231379) (lf 3211569) (lf 3288670247))) (node (node (lf 2885902347) (lf 12148170901) (lf 121510733373595) (lf 119857237147676)) (node (lf 47832446984211) (lf 95507501207548606221221916) (lf 108807751456828358694338600) (lf 12483076154)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 9298276040562678857908) (lf 16912449648)) (node (lf 102815948431499) (lf 1089988771796639890) (lf 3162443) (lf 102815948431499))) (node (node (lf 3154255887) (lf 100617260679318) (lf 68725987057693) (lf 14362001443)) (node (lf 1253401) (lf 139100905906333) (lf 68727060930637) (lf 136352327729216)) (node (lf 417827) (lf 6241787981) (lf 68727262249052) (lf 417827)) (node (lf 26941189316623) (lf 16443482325) (lf 3309933) (lf 26941189316623)))) (node (node (node (lf 1335435) (lf 1466419) (lf 53332287348761) (lf 133050571571216)) (node (lf 3422740499) (lf 33539064487963) (lf 1859683) (lf 548910)) (node (lf 3959644171) (lf 11953940565911115726914) (lf 63228495937586) (lf 15369715802)) (node (lf 56628003282983) (lf 6510223433) (lf 3244315) (lf 56628003282983))) (node (node (lf 13355901063) (lf 133603213598867) (lf 136903761928345) (lf 10201464856)) (node (lf 117108525703317) (lf 35738222026805) (lf 57181517660230) (lf 12214640694)) (node (lf 981886983751221386) (lf 13423403142) (lf 112434528969722038816768052) (lf 16241279077)) (node (lf 11879653543) (lf 63227757748243) (lf 3211577) (lf 11879653543))) (node (node (lf 10403045515) (lf 1499191) (lf 990912328639266970) (lf 10469818396)) (node (lf 47832446984199) (lf 106115557187741) (lf 128108407095464) (lf 133053390143546)) (node (lf 213014) (lf 1663051) (lf 66527500640313) (lf 213014)) (node (lf 3288703019) (lf 6241820755) (lf 3342675) (lf 3288703019))) (node (node (lf 3154239495) (lf 35737953558553) (lf 139103053766861) (lf 786467)) (node (lf 119307280507029) (lf 35738222010417) (lf 16980484301) (lf 1876035)) (node (lf 1466531) (lf 14832738507) (lf 139104664395965) (lf 1466531)) (node (lf 25841342136334) (lf 48934106587159) (lf 3342709) (lf 25841342136334)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 53332287332377) (lf 10200834072)) (node (lf 5570453523) (lf 32989308665882) (lf 1876069) (lf 827438)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 133605898215603) (lf 138553095848026)) (node (lf 56628003266567) (lf 62128917192781) (lf 3260709) (lf 56628003266567))) (node (node (lf 92919001325703) (lf 8929061900174174208146) (lf 51133398278219) (lf 10469269532)) (node (lf 1677910035) (lf 33539064504349) (lf 1908841) (lf 133053121708086)) (node (lf 121508719730843) (lf 5973286983) (lf 136905641320661) (lf 16912449637)) (node (lf 15637815465) (lf 120410953392339) (lf 3350935) (lf 15637815465))) (node (node (lf 7453250302387237781643) (lf 30790016974886) (lf 53332555817037) (lf 376867)) (node (lf 100615582834823) (lf 139100906021037) (lf 15906660555) (lf 117660629778496)) (node (lf 88521223381137) (lf 14698520779) (lf 66527433523256) (lf 88521223381137)) (node (lf 7315365933) (lf 7852499029) (lf 3260771) (lf 7315365933))) (node (node (lf 9664848010) (lf 35737953542169) (lf 139103053652125) (lf 1335398)) (node (lf 972865490711134356) (lf 4362534960) (lf 62129722695761) (lf 16912449603)) (node (lf 1384611) (lf 14027432077) (lf 139104597278908) (lf 1384611)) (node (lf 35737416622121) (lf 48384350666774) (lf 83572547584016) (lf 35737416622121)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 66526963769369) (lf 102264782405656)) (node (lf 12013723795) (lf 103916399648923) (lf 958565) (lf 16241279022)) (node (lf 120407060603019) (lf 1630279) (lf 133605831098546) (lf 917600)) (node (lf 100616656707719) (lf 62128917192721) (lf 3326247) (lf 100616656707719))) (node (node (lf 1138699) (lf 4094107701) (lf 50583642456090) (lf 102265050841116)) (node (lf 5838675991) (lf 68723570860061) (lf 66527500755017) (lf 12482797626)) (node (lf 121508719730837) (lf 7047159881) (lf 139104933028021) (lf 16643981414)) (node (lf 32438747504683) (lf 120410953375891) (lf 3260741) (lf 32438747504683))) (node (node (lf 918828892453707914) (lf 100617260679318) (lf 68725987057749) (lf 12482723875)) (node (lf 118209782145159) (lf 106115557073053) (lf 1663147) (lf 15369502784)) (node (lf 88521156264080) (lf 1679437) (lf 16712007896) (lf 88521156264080)) (node (lf 15906250925) (lf 14295916693) (lf 3309929) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 66524816023593) (lf 1135028616763637916) (lf 16241680498)) (node (lf 1269787) (lf 12953551008) (lf 62129655578672) (lf 15369683030)) (node (lf 1482921) (lf 5436432399) (lf 3187075) (lf 1482921)) (node (lf 62125695688721) (lf 118761685926086) (lf 100065222246416) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 106114751766673) (lf 53332287348821) (lf 9664462864)) (node (lf 7674638256168252833928) (lf 94300641436780481642561560) (lf 6510313560) (lf 12214255662)) (node (lf 50031738724379) (lf 680003) (lf 63779392733266) (lf 138552827412566)) (node (lf 1026919682631073954) (lf 4966629390) (lf 3326211) (lf 1026919682631073954))) (node (node (lf 11208351879) (lf 102816619585683) (lf 119311441666201) (lf 10201333784)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 57731273482311) (lf 117659958689846)) (node (lf 981870491076804746) (lf 6912794631) (lf 68727329415221) (lf 1876070)) (node (lf 3825541159) (lf 63227757764691) (lf 3162419) (lf 3825541159))) (node (node (lf 5033385995) (lf 16443154611) (lf 120960977617098) (lf 10469769244)) (node (lf 3691175943) (lf 95509714816837451367415836) (lf 108807751488355205353373736) (lf 15369453626)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 2039929) (lf 136355683172466)) (node (lf 12550774955) (lf 1089990970819895442) (lf 3244363) (lf 12550774955))) (node (node (lf 3154239499) (lf 35737953558581) (lf 105181121517887267174711324) (lf 14362632278)) (node (lf 48929945346057) (lf 9298023808194401697964) (lf 68727060930605) (lf 138551351017536)) (node (lf 811043) (lf 7315529805) (lf 68727262249020) (lf 811043)) (node (lf 26391433527334) (lf 14832803989) (lf 3285391) (lf 26391433527334)))) (node (node (node (lf 1335443) (lf 32439284441139) (lf 66526426882121) (lf 136349106503696)) (node (lf 5570224147) (lf 33539064422427) (lf 13060754226330580041762) (lf 14362001454)) (node (lf 6107127819) (lf 1679561) (lf 134706483716307) (lf 14630568026)) (node (lf 56628540153895) (lf 7584096337) (lf 3178789) (lf 56628540153895))) (node (node (lf 13356032135) (lf 6863008549520194945170) (lf 977398781112287384) (lf 133051108442136)) (node (lf 954862087250813074) (lf 35738222026797) (lf 57181517660198) (lf 15369420854)) (node (lf 1286173) (lf 14362927238) (lf 112434676543674628493180980) (lf 16242221170)) (node (lf 11342766217) (lf 63228026183699) (lf 3277113) (lf 11342766217))) (node (node (lf 11476885643) (lf 31339772796967) (lf 120410617757850) (lf 10469900316)) (node (lf 84023517546404981246148614) (lf 139101174472891) (lf 1941731) (lf 136351925076026)) (node (lf 213006) (lf 6107537483) (lf 66528238960728) (lf 213006)) (node (lf 4094009387) (lf 7852433491) (lf 3244381) (lf 4094009387))) (node (node (lf 122887) (lf 66524816023607) (lf 121510733389981) (lf 1335392)) (node (lf 119307817394327) (lf 35738154893360) (lf 16980484269) (lf 917571)) (node (lf 1859747) (lf 15906480331) (lf 139104127525053) (lf 1859747)) (node (lf 1450033) (lf 48934106488855) (lf 3252619) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 63225610002451) (lf 66526426865689) (lf 10939990040)) (node (lf 10134659219) (lf 32989308600346) (lf 827491) (lf 1876014)) (node (lf 102814874558611) (lf 1876173) (lf 134156727894226) (lf 827488)) (node (lf 56628540137479) (lf 53331750395921) (lf 3309861) (lf 56628540137479))) (node (node (lf 92919001391241) (lf 1482805) (lf 51133398278171) (lf 10940022812)) (node (lf 30238247673875) (lf 68723570860085) (lf 66528037642343) (lf 136351656640566)) (node (lf 121506840682645) (lf 7047028807) (lf 136905641320629) (lf 16913309820)) (node (lf 15637749897) (lf 133605092925651) (lf 3178821) (lf 15637749897))) (node (node (lf 86321394720907) (lf 30790016974870) (lf 68725987057755) (lf 1335342)) (node (lf 118207768879239) (lf 139100906021021) (lf 15906463915) (lf 119859653066816)) (node (lf 106113677893785) (lf 13758980235) (lf 136905574121688) (lf 106113677893785)) (node (lf 11879686315) (lf 14564368595) (lf 3309923) (lf 11879686315))) (node (node (lf 9664848006) (lf 66524816023605) (lf 1135028616763703500) (lf 917539)) (node (lf 972861642219094152) (lf 106115557105825) (lf 62129722695729) (lf 119861129461846)) (node (lf 1417379) (lf 15906611405) (lf 139104060407996) (lf 1417379)) (node (lf 62125695688745) (lf 47834259308566) (lf 85771570872336) (lf 62125695688745)))) (node (node (node (lf 9597689991) (lf 100617462112403) (lf 66526426767385) (lf 105563317338136)) (node (lf 14161207443) (lf 103916399583387) (lf 1876195) (lf 16643981358)) (node (lf 120409073885339) (lf 5839069255) (lf 2007157) (lf 16241279072)) (node (lf 92370185240710) (lf 14027423888) (lf 3162411) (lf 92370185240710))) (node (node (lf 1812062219) (lf 7852204085) (lf 50583642390554) (lf 105563585773596)) (node (lf 47832447000599) (lf 68723839311925) (lf 66527500754985) (lf 117660227125306)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 9298276040563618513076) (lf 16912449638)) (node (lf 32438747488267) (lf 133605092909203) (lf 3293509) (lf 32438747488267))) (node (node (lf 1140973575) (lf 12282380454) (lf 53332555767837) (lf 12483584058)) (node (lf 819738705199775878) (lf 139101174472877) (lf 15235375275) (lf 12885737536)) (node (lf 105563922071704) (lf 5436448843) (lf 2072701) (lf 105563922071704)) (node (lf 12684992653) (lf 14832836821) (lf 3342697) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 66524816023577) (lf 1135028616360984732) (lf 16643981347)) (node (lf 1946378259) (lf 106115489988768) (lf 62129655382064) (lf 14362132566)) (node (lf 1876137) (lf 5436399631) (lf 3195139) (lf 1876137)) (node (lf 62126769446957) (lf 118761685926038) (lf 102264245534736) (lf 62126769446957))))) (node (node (node (node (lf 1335431) (lf 106114751733905) (lf 53332287348809) (lf 9664512016)) (node (lf 1204243) (lf 1531963) (lf 6510313552) (lf 12482723886)) (node (lf 3959644179) (lf 811075) (lf 63779392733234) (lf 14630518874)) (node (lf 1368103) (lf 6510223437) (lf 3350935) (lf 1368103))) (node (node (lf 13355835527) (lf 133603213631667) (lf 136903762043033) (lf 15369175064)) (node (lf 86321931657363) (lf 102816283967642) (lf 57731273482279) (lf 119858981978166)) (node (lf 981886983818403986) (lf 98531217821732469624815622) (lf 68727597867093) (lf 917605)) (node (lf 3825606697) (lf 63228026216531) (lf 3277107) (lf 3825606697))) (node (node (lf 10403029131) (lf 12685058197) (lf 120960977617050) (lf 10469810204)) (node (lf 5838659591) (lf 106115557187765) (lf 136904835670185) (lf 12483084346)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 66528306077785) (lf 138554706460786)) (node (lf 11611234443) (lf 1744981) (lf 3342667) (lf 11611234443))) (node (node (lf 122891) (lf 66524279136309) (lf 139103053766869) (lf 14630469667)) (node (lf 48932092846103) (lf 9298010295745849426076) (lf 13429734148748914294828) (lf 14362001475)) (node (lf 1368227) (lf 7315628109) (lf 68727262117948) (lf 1368227)) (node (lf 26391433527310) (lf 16443416725) (lf 3277173) (lf 26391433527310)))) (node (node (node (lf 89070240874630) (lf 63225878454323) (lf 66526426882073) (lf 138548129792016)) (node (lf 3422773267) (lf 32439015923739) (lf 13060808269526108487714) (lf 14630469678)) (node (lf 6107389979) (lf 1745097) (lf 134706483716275) (lf 14630649946)) (node (lf 30239724199943) (lf 6510223377) (lf 3195173) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 8929061901273753084066) (lf 1117012018828214424) (lf 136349643374616)) (node (lf 954862087519248530) (lf 35738222026781) (lf 57181517430822) (lf 12214648886)) (node (lf 121506840682651) (lf 1646665) (lf 112434676557187076642734132) (lf 16643981413)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3277117) (lf 15637749927))) (node (node (lf 13624369291) (lf 31339772796951) (lf 1810525) (lf 136349911810076)) (node (lf 100615582834835) (lf 103916399665309) (lf 1941707) (lf 138550948364346)) (node (lf 180238) (lf 6107521035) (lf 66528238960696) (lf 180238)) (node (lf 4094042157) (lf 6241853525) (lf 3318163) (lf 4094042157))) (node (node (lf 3154239495) (lf 66524279136297) (lf 139103053766813) (lf 1876003)) (node (lf 119307280507017) (lf 4362567736) (lf 15906480301) (lf 16241279043)) (node (lf 368681) (lf 13758980237) (lf 139104597410012) (lf 368681)) (node (lf 35737416622125) (lf 48384350765126) (lf 3187075) (lf 35737416622125)))) (node (node (node (lf 4764852231) (lf 92487031301390908245950482) (lf 66526963769417) (lf 10200924184)) (node (lf 12013707411) (lf 32438948806682) (lf 860261) (lf 835630)) (node (lf 120407060603027) (lf 1876181) (lf 134156727894194) (lf 1876064)) (node (lf 88858040197222780681601030) (lf 62128917192777) (lf 3326245) (lf 88858040197222780681601030))) (node (node (lf 110511187435657) (lf 3825639475) (lf 51133398212635) (lf 10469359644)) (node (lf 1677910023) (lf 33539064438813) (lf 62129454243913) (lf 138550679928886)) (node (lf 103914386137229) (lf 5973352521) (lf 139104664576213) (lf 917606)) (node (lf 1044931881915957384) (lf 133605361361107) (lf 3195205) (lf 1044931881915957384))) (node (node (lf 95118293049483) (lf 30790016876566) (lf 53332555816989) (lf 12214255651)) (node (lf 118209782161559) (lf 106115557138589) (lf 1859787) (lf 12885688384)) (node (lf 106113677893777) (lf 14698504331) (lf 16712106216) (lf 106113677893777)) (node (lf 12685025453) (lf 14832804051) (lf 3342691) (lf 12685025453))) (node (node (lf 1187857) (lf 66524279119897) (lf 995415378645057692) (lf 1335408)) (node (lf 972865490711134344) (lf 106115489988768) (lf 62129454063665) (lf 14362083414)) (node (lf 1482915) (lf 14832738445) (lf 1139544861982818492) (lf 1482915)) (node (lf 35737416622097) (lf 119311441748119) (lf 10939924496) (lf 35737416622097)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 136903762043093) (lf 10201096216)) (node (lf 12013756563) (lf 103366643826858) (lf 1908965) (lf 16912449582)) (node (lf 120409073868947) (lf 6912811079) (lf 68727597867123) (lf 16643981408)) (node (lf 100066766635142) (lf 14027391120) (lf 3244331) (lf 100066766635142))) (node (node (lf 2885804043) (lf 7852236853) (lf 50033282596890) (lf 10469531676)) (node (lf 3691175955) (lf 68723839311917) (lf 66528037642313) (lf 119859250413626)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 9150688575524852891828) (lf 16241279088)) (node (lf 10994466657705893576714) (lf 133605361344659) (lf 3342661) (lf 10994466657705893576714))) (node (node (lf 3154255887) (lf 12282380438) (lf 68725987057741) (lf 12885426211)) (node (lf 963853893275631750) (lf 139101174472861) (lf 129757540335786) (lf 12885819456)) (node (lf 319523) (lf 6241755211) (lf 68727329366109) (lf 319523)) (node (lf 15906349229) (lf 16443449557) (lf 3178861) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 66524279021593) (lf 53332555800657) (lf 16644333688)) (node (lf 1946378251) (lf 12953452704) (lf 62129386946608) (lf 14362214486)) (node (lf 1482925) (lf 5369315398) (lf 3227907) (lf 1482925)) (node (lf 62126769446953) (lf 118761685827734) (lf 105562780467216) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2e30281fb0d21 0x1a223a6c49909d1 0x17fa3a7c1fb0402 0x17e63a785f903f2) (w 0x13a23a7c38d06fd 0x126427c84ff03a2 0xc0418384aa8ea3 0x57c0b284ac8ea7)) (q (w 0x1d5e1a083188eab 0x1c7a3acc05f03cd 0x18a23adc719096a 0x1d7e25a875d8836) (w 0x1d0438d841b0c55 0x1d8e087814a8ec3 0x1c623b2c7110d9a 0xa823aec73b0eba))) (q (q (w 0x43c360476781f6 0x1dae1a0842e8ed3 0x15323b6c4250631 0x43c363476f896a) (w 0x8a412f47718e1a 0x17b42f04773819e 0x13a618584e90b72 0xbca3bac19103c9)) (q (w 0x115c326477783f2 0xabc32647798e1e 0x1df6067825e8ef7 0x5323bfc0d507fd) (w 0x152c27f4781821e 0x1e1617984890f07 0x1e1e0b5822b001d 0x85c2c685ef0b49)))) (q (q (q (w 0x9b412945a582e2 0xbb615882ec8f13 0x1e2e29482b50ac9 0x53a3b3c2a90ecd) (w 0x109c2ad478d8172 0x1e4629885188f1f 0x3a3c9c665001d 0x3a3cac1170236)) (q (w 0x1a0c00746698cd2 0x1986330800e8f2f 0x3a336c66d001d 0x161c2df465d8cba) (w 0x1db23ccc5970616 0x24093476d8842 0x82c14941278252 0x1284251856e8253))) (q (q (w 0x196632c800e8f37 0x1b4c352826d0e05 0x1e7e23583188f3b 0x1aa435284090d69) (w 0x1e8e0d781848f43 0x1aa436b826d0e3d 0x16ac2f8858e8f4b 0x19940c247a782e2)) (q (w 0x16d418546658df6 0x128425185708f53 0x1cd434181848f57 0x5c42c385968d07) (w 0x165e29885588b0f 0xb2417c81d5053d 0x128c29a87a28f5b 0x1e8e0b385590ab6))))) (q (q (q (q (w 0x1ebe24e84a30a2d 0xa7a3d8c2cd0541 0x98a3d9c2a1009a 0x3a3dac16702d6) (w 0x4ec05747b7813e 0x972123c24707ca 0x25412347b98482 0xac41578650812b)) (q (w 0x1eee25a84ae848f 0xa0e39787a70505 0x3a3d3c655001d 0x90c05747b58f6a) (w 0x1ef6236813e8487 0x1efe32281030e0d 0x1f0624e84a30a29 0x155a0cec1670339))) (q (q (w 0x97a3e1c49f0946 0x1a723e2c0cf044a 0x1c1a3e3c68d0812 0x1f26322872108b2) (w 0x1f2e35381910e19 0x16343e6c5ef0af1 0x2ba3e7c1710002 0x82c12d40af87c2)) (q (w 0x15ec2bc800084b7 0x15e628f850887c3 0x18ba2bdc3d708f9 0xbe23e8c26b04da) (w 0x9b434447d385ce 0x6440f547d58d0a 0x1f660c884b08faf 0x12460b6849d0921)))) (q (q (q (w 0x15ba24ec26d05e5 0xabc17747db8a3a 0x1e7e233879e8fbb 0xeec22647df888a) (w 0x9142b947e1823e 0x1f9608f84468fc7 0xf0a3f3c2130525 0x13842ba47e987b2)) (q (w 0x1fb60c882528fd7 0x17223f7c3e30ae9 0x17bc2e145c98bde 0x1fc616685728b87) (w 0x18223f9c1ed09f9 0x7de0fc869903ee 0x11323fac2710dc5 0xb420047f78772))) (q (q (w 0xf7418c47f98052 0x1ff60d9855a8ff7 0xbfa30ac615001d 0x1f342da47ff83da) (w 0xbea2dac30b0002 0x8443e747cd8482 0x9242a14801841a 0x5cc00748038ad6)) (q (w 0x2016113826282e7 0xa8a403c227054d 0x1e640b848098592 0xbfc0eb82fa8f33) (w 0x11e4189847a9017 0x11ee1cd848888f3 0xff2406c22704bd 0xd4c224480f8772)))))) (q (q (q (q (q (w 0x1db43bf481188d6 0x100419e83fc8eff 0x20562b9869e9027 0x205e1b8837700fd) (w 0x2066226836b088d 0x146a40dc0bb0295 0x147c2a8481d844e 0x208622a8438903f)) (q (w 0x208e1a6834f0b69 0x14fa412c1011035 0xbea413c2450a22 0x43c21e482982aa) (w 0xea41d185b49057 0x12ac25c81968747 0x1840a6482d8962 0x20c6080814a905f))) (q (q (w 0x20ce25a841b0aa5 0x214040801d0071 0xe6038814c803b 0x13e2040c2270a2d) (w 0x13e225bc4b7072e 0x11542b14835871a 0x20de28e85370d3e 0xfca41cc1030295)) (q (w 0x3240a5483b8192 0x201a41fc0fb107b 0xe2c24448418392 0x211610382fe9087) (w 0x211e244838d0d31 0x672424c44f0909 0xc841f9484b8356 0x213e2318484909b)))) (q (q (q (w 0x18da428c7630d0d 0x115422b869f05aa 0x205622a881510a7 0x121242ac19b04c1) (w 0x113c40a485788aa 0x21661658828902b 0xe1c2dfc5bf0615 0x208c2cd837f0b66)) (q (w 0xea425e84bb032e 0x122c1f784ab0962 0x194c34588370a2a 0x65e19083c70d26) (w 0x52a1d4c0f30c2d 0x20ec34243c781f6 0x20ee25a84aa8b37 0x35c30b485b8d32))) (q (q (w 0x217e25a883490bb 0x26c06e822710a1 0x2c41ef84210a32 0x1562430c40107f6) (w 0x133428a48638806 0x166a433c53310cb 0x1b40a8459b8642 0x13840878197018e)) (q (w 0x166c12582270d0e 0x65e27088370a32 0x65a41bc1c90f0d 0x1a4434e868d0f8e) (w 0x1a3c195886110ce 0xcac1fd48618d2e 0x1a1c15d829290cf 0x82c04f800f0242))))) (q (q (q (q (w 0x19543ca863701f6 0x119c1f1869f0a32 0x119e430844d088a 0x14cc0cbc1970d39) (w 0x1a4426985150f2b 0x1a42430c68f0d2e 0x145429988610f8e 0x111a430c68d09a6)) (q (w 0x219c43083570f6e 0x145428d83df07c6 0x119e23384d30caa 0xff2269c8570d21) (w 0x134a32ac3fb0056 0x1a42269c6550806 0x1a3443286970f2a 0x1e56347846709a6))) (q (q (w 0x134c3e385330ab1 0x1e54348840308ce 0x217c34e44d38d1e 0x195420f86910f2b) (w 0x166e2cd86968f6f 0x10a430b80bb10a1 0x166c11381970ab2 0x1edc34685190d22)) (q (w 0x1a5c23386990a6e 0x15643e3419789c2 0x1edc34881970806 0x138423386990a6e) (w 0x1a3c269869f0d2e 0x11141f18864832f 0x219a0cbc4cf032e 0x218c24044678caa)))) (q (q (q (w 0x134e28e8562899f 0x13e22cdc69f0a2a 0xe34267869d096a 0x1a5c34c859b0a1e) (w 0x13ac270869f08aa 0x166e34a81970632 0x14623dbc38d090d 0x138422a859b09a6)) (q (w 0x65c18c84eb0d3e 0xa40ce459b8d2a 0x218612e825f10a3 0x97412f817b10a1) (w 0x166e2cd869090a3 0x21962ad84b309f1 0xdb42cd84450d1d 0x1a540cb831906ea))) (q (q (w 0xe3426984ce832f 0x1a7c22a869909c2 0xf642ac44cf89d6 0x1a54267831907aa) (w 0x138441a44cf832e 0x1a44267869d096a 0xfba267c6970d32 0x100c43244d38642)) (q (w 0x13841c6832107de 0x1a6434b81970742 0x133c34783b90d1a 0x1a643ca8691032e) (w 0x65e34b84e10d22 0xc2a267c09d04bd 0xe34240459b8b72 0x1e5622a84808b73))))))) (q (q (q (q (q (q (w 0x21242b74867871a 0x65c433869f0a62 0x219e23384030d32 0x1202434c5310add) (w 0x113c233838d0806 0x219c3478353088a 0x1a4434c86950632 0x21ae22a848690cf)) (q (w 0x113c436c4030909 0x208c06183f490df 0x123c25881950746 0xc2c2de85cf0baa) (w 0x1d3c2038405069e 0x6561c683210902 0xd6c34986530d16 0x1a5c34c86950632))) (q (q (w 0xe8e22a868d0d0a 0xe8c347883f1031 0x1a1434686950632 0xe8e43385010d22) (w 0x1e7c34781950d21 0xe8c34f8869089e 0x1a4c329868b0d0a 0x1a5418c835b0a02)) (q (w 0x65c34c88670d1a 0x5425841958d2e 0x17542cc848f105a 0x101418585bd0b9e) (w 0x1a2c2408383080e 0xe3419086930ca6 0xe8e0d784ca802b 0x1a641ad85010029)))) (q (q (q (w 0x1154346824b0d2e 0x11142278014905b 0x1404416868f06a6 0x1a3434a831906b6) (w 0x92c34b869910ce 0x1a4200ac691032a 0x113c0cac4030b72 0x1a7c29888690ab2)) (q (w 0x560cb8699002a 0x11122dec5bd0615 0x1154347882d86a6 0x119c2018485089e) (w 0x20fe34a83190d22 0x12ac28e848b0a29 0x150a433c4b50ede 0x21c628a851b048a))) (q (q (w 0x215a439c7f904c1 0x5434888758f8e 0x1f1c2424877907e 0xd4c222844f0d22) (w 0xc6441f88770d1e 0x1a5a41fc0150d2a 0x1f6a433c69910ce 0x100c240876f089e)) (q (w 0x65c3488467071a 0x1a5c34c80150d3a 0x219a3edc83f0d3e 0x1a7434b87c70642) (w 0x543ed86910d1a 0x1f6e1c6886a802b 0x12aa41fc1d109d1 0x14d42ac44ab8642))))) (q (q (q (q (w 0x21a43ca869e8a6b 0x15641c6840307ba 0x1a4429981970d32 0xf742224795802a) (w 0x21de26b855910cf 0x1a3a43cc1210899 0x14cc28a879510ee 0x32412a4533802a)) (q (w 0x21de3b786988f2b 0xf7c299846710e9 0x21d600a85370d3e 0x1a5a42dc85b0d2d) (w 0x1d3c34c487790ee 0xd2c233868d0642 0x1a5c43a868f088a 0x1a4400a83e307be))) (q (q (w 0x111442b868e90eb 0x100c28a869109ae 0x541ee856f0d3e 0x12aa00ac19710ea) (w 0x119c34c868d096a 0x122c299869d0d2e 0x5600a88750a2a 0x1a243ea827d10b9)) (q (w 0x217c2af876e8957 0x15bc34f4533890a 0x217622784550fab 0x121a42fc7db0d31) (w 0xb2c1504875889e 0x21f6190874e90f7 0xe0a43fc2b10521 0x9ac17948818636)))) (q (q (q (w 0x90e04b82429107 0x67a119c16b0465 0x128c29f419f82ce 0x150625185408a7f) (w 0x14f2118c16b0461 0x5ac117453d8946 0x8b60b5822c845f 0x13222a1c4a30a85)) (q (w 0x127c26544c9893e 0x13c625084f08997 0x200a413c4a3104d 0x5840df480387c6) (w 0x14b624d852c837f 0xd42193c301064d 0x5840e043518606 0x130e24b84c28383))) (q (q (w 0x14ba262c4970989 0x126c295452f8936 0x8660b182188a57 0x139a10bc163042d) (w 0xc141d844e78932 0xebe18283ae8763 0x12320ccc15f0331 0x594247448d82ca)) (q (w 0x21560698854891f 0xa0a2d2c1630b49 0xc0c41142838cfa 0x160e2c180009047) (w 0x22c2c5850001 0x15fc000457d8afa 0x62c080008aff 0x5c22c0c58d02e1)))))) (q (q (q (q (q (w 0x16440b8458d8b1e 0x16462c981708b1f 0xc2a0b8c59502e1 0x16ec18545938b6e) (w 0x16562f785d08617 0x15f22cec5ef0b39 0x17c42c6457d8be2 0x164e2f885928b1b)) (q (w 0x163a2bfc5ed0afd 0x17b42cd458f8bda 0x16de2f285d28b37 0x1642000c5e50001) (w 0x179418545918bca 0x160e2e785828617 0x16c22ddc5cf0b79 0x16cc2c245b18b66))) (q (q (w 0x59e0b3800e8b0b 0x3a0bbc177001d 0x5a4007416d82da 0x5ae0b5800e82d3) (w 0x3a0bac175001d 0x19ec00745b38ce6 0x173e33b800e8b7b 0x3a2e8c635001d)) (q (w 0x17dc00745d38cfe 0x1e0038184801f 0x612005c00b0309 0xc1c246400d801a) (w 0x1236183848e830b 0x12320c2c4950309 0xf64413448d892a 0x17962518802891f)))) (q (q (q (w 0x13ec2b282eb0a9d 0x2c003816a8bdb 0x17c619b87988bdf 0x17de25d84bd0f31) (w 0x18d6150804d0249 0x19ce2b387670875 0x146a33bc5830b51 0x161233dc51707b2)) (q (w 0x19fe0a780c70182 0xf0215fc2bf0b0d 0x28c1e0409d813a 0x1d9e2c285ca8783) (w 0x2c00680070f4d 0x209e1d085189007 0x53a442c2cd0ae9 0x47434348878192))) (q (q (w 0x222e05c814a9113 0xea2446c4ab05dd 0xea634484ab04fa 0x12ae1c0803d087d) (w 0x178a447c51d0a09 0x22460e984e70b76 0xff432a80990f4d 0x26402787a69127)) (q (w 0xff432a8445088e 0x13942718798912b 0xbec0eb8208912f 0xc841c1489985fe) (w 0x14e629c85589137 0x1f5244ec3a107f9 0x133a3eac51d0a3e 0x92429f44cf8146))))) (q (q (q (q (w 0x22860138400913f 0x227e2b7889f0ae9 0xc6429b819710b9 0xe3434d84810d2a) (w 0x21dc34e48a38d32 0x1204275885c914b 0x229428e8699071a 0x200a451c68f1146)) (q (w 0x228c34f48038d2a 0x113c42985749147 0x208c255858490a7 0x17540c2850b0116) (w 0x114c22885bb0b7e 0x1204190831d0646 0x1a641c683ef07e2 0xe9c329868b0d26))) (q (q (w 0xc8e348868d063b 0x1d3c193c017064d 0xa52255c38d0702 0x5c434382a90396) (w 0x147429188150ae6 0x205622786530d26 0x61440a84330a09 0x17042ea84ab086e)) (q (w 0x130425f85930b76 0x1a4c27c84fd096a 0xe3422884530d16 0x154416f83a88957) (w 0x227c3ea857507ce 0x140425584e110ba 0x18dc22783e90d3a 0xc8c348869908ae)))) (q (q (q (w 0x228c34f8691090a 0x1a22191c68f0d22 0xaa416f83a905de 0x217444f857507ce) (w 0x115c31b844f0d3a 0x138425586988753 0x1f1c34e85010752 0xc621d4c69d0812)) (q (w 0x1a623eac47108e6 0x1a3c1d488158f6e 0xc6c44683fe8753 0x1a24154848d10b6) (w 0x18dc227857505be 0x175434d819708ae 0x1a2c34984530b76 0xea440a84170822))) (q (q (w 0x1a7434883230f8e 0x1a62191c69f0d1e 0xc742554195832a 0x1a6434e86910806) (w 0x21741ef889e863b 0x1a44280831d09c2 0x65c34d431d889e 0x217428e8876832f)) (q (w 0x1a440ca831d032e 0xc8c201869f0d3a 0x170419341958d1e 0x11fc2c9838106fe) (w 0x69c2a74197882e 0x61218ec4c109fe 0x8ec283854f096a 0x175418e81710472)))))))) (q (q (q (q (q (q (q (w 0x159c27284e30b76 0x16e420b84110ac6 0xc8e22a838d0a3e 0x15441d38433032d) (w 0x61429182750a0a 0x7f42dd85d502e2 0x13f425a84c1097e 0x1144229838d09f2)) (q (w 0xc8c2188194832f 0x1a4c34586530d3a 0x1a242fc8784864f 0x18dc30b815502a6) (w 0x121c24484570836 0x1a2416f82fc8753 0x138427e819703da 0xc9c1878501113e))) (q (q (w 0x18dc227838d0752 0xc8c34f87b708ae 0x1a4c34586530d3a 0xc8e2f084e6832f) (w 0x1e02193c1850a0d 0x65c34c443380c2 0x13e425a8696832f 0x12ae34c84e108fe)) (q (w 0xa541488111042d 0x9d413681710396 0x200c0d082ef05e2 0xb7c17086870d12) (w 0x15d442982a905c6 0x18dc22786530956 0x65c22a869f08ae 0x105c18585a70b76)))) (q (q (q (w 0x114c34586930d3a 0x14b20d0c81508a2 0x1dbc170c553047a 0xc2c2f38697096a) (w 0xe341d48195065e 0x1a7434586930d32 0x115422884530862 0x6560d08197102a)) (q (w 0x65e29b83b50a29 0x1a5a0d0c2e10a99 0x35c1ff42e18642 0xd8c1af837e85c7) (w 0x10400985848617 0x172c1d4c38306fe 0xfbc1f9808d0762 0x139e1c684888957))) (q (q (w 0x11922c9c7c7108d 0xeba232c59b0b9a 0x24e28385050126 0xd5c1a9876d1125) (w 0x141634a8445088e 0x11241dd811b0f4d 0xb5c00545c1888a 0xdfc02083508b9b)) (q (w 0xdbc03e47c78706 0x1dfc1dd87a686df 0xd5c1a986950a0a 0x141406a85c08a0b) (w 0x11fc3e3831b07fe 0x1a2c349859b0b8a 0x106c30b84170822 0x117c347844f0806))))) (q (q (q (q (w 0x20fa2e0c4630c6e 0x1a5627c84ff06ce 0x1a4c34c8803896a 0x170434b869d0d16) (w 0x104420b81950b26 0x65634e884708fe 0x20522c9c3b91129 0xd5c2244195832a)) (q (w 0x3d2411c1210b83 0xd2c1c0483f8486 0x217616682a290b7 0x8c2428c8510a85) (w 0x21de15382a30482 0x1fda446c32907fd 0x464151489386ae 0xac417848958392))) (q (q (w 0x228e2a48566913f 0xbec07b809501f1 0xb240e282a2812b 0x229e27184f8914b) (w 0x2c444e43898712 0x22ae1d085089153 0x82c45548ad888e 0x22c61a58448915f)) (q (w 0x1a42459c22704b9 0x118c2434195832a 0x11b42348318916b 0x163c2cf81be88d3) (w 0x1f1c2e187a8916f 0x101c190835f1173 0x22ee1e7838d10fa 0xc6245ec44f1029)))) (q (q (q (w 0x3041fa48bf86a6 0x107c18c48c18756 0x22ec243441f8846 0xf82461c38d0912) (w 0x1a143d48509042a 0x121c06d84130abe 0xe841dd87a70912 0x14141fd83ff0c2e)) (q (w 0xc6c192831f00ce 0xc962018488842b 0x157e22d84050901 0x10a621584290631) (w 0x1a2c34988c30d31 0xe0410a837e8857 0x1a2c349834b06ae 0xa5444442158ca6))) (q (q (w 0x3ec23185610c6e 0x112426f81b9090e 0x13e41c484e1042a 0x1a6c34f855b0966) (w 0xc940ca8699071a 0x10ac3468699071a 0x1a5c248868f0d22 0xc9622f8486842b)) (q (w 0x10ae1ee83710ead 0x1a423abc5410ab1 0x85610a844f102a 0x15523d3c40309cd) (w 0x1a5425984a5111e 0xe8424484870826 0xc7c28283fb0c2e 0x1a4c1a5837f0636)))))) (q (q (q (q (q (w 0x12da252c38d0d16 0x166c2ef833b0ea2 0xc2c3e385c50b86 0x2c41e783ff0636) (w 0xe34244814b090e 0x1a34252844901f6 0x157434586931186 0x1e9c0ca868f0d32)) (q (w 0x1a4434d86970d32 0x85634888bd042a 0x1e603c80e5029d 0x111a072c2b105dd) (w 0x14ec2ab433b822e 0x13b41698574894b 0x15d414e84de896f 0xa761a9881109d6))) (q (q (w 0xa7c151809f0461 0x1b42c285c68a0b 0x23041c187c700ce 0x217c34f45c38642) (w 0x1d4610a86178d22 0x219242fc2490a81 0xa52432c69909c2 0xd3c21b859d037e)) (q (w 0xc7c3a6874f0bbe 0x156c259869509f2 0x1a2c34982f103fa 0x177e1c6845108a6) (w 0x1a2234ac03501ed 0x1a1c15482df0bbe 0xe3443288530aea 0x113c22b86370d32)))) (q (q (q (w 0x1d440ca855d0d22 0x1a4440a8697042a 0x100c4238690842b 0xfea10ac2150bbf) (w 0xa7a00ac015067e 0x52343c227038a 0xefc28d40158772 0xdd41b684448ea3)) (q (w 0x2056235886886db 0xdb61dc836d083d 0x12aa423c2270541 0xe3419085b908b6) (w 0x214e1d084d28957 0xdb620f836d1029 0x185c34780150ab5 0x560ca82150bbe))) (q (q (w 0x166c2e282e10f8d 0x16e41c4855f080e 0x1a2c3498699071a 0x1a3430b869f0d22) (w 0x22e21c4c4b3002a 0x155428e856309c6 0xe342dc855f080e 0x1a440ca868b0d26)) (q (w 0xb8430b869f0bbe 0x1a6400a868d0712 0x1a5c45d84aa802b 0x1404329868b0d26) (w 0x164c346869f0d22 0x185c3478015089e 0x5634c85df042a 0x21a42b882d508ed))))) (q (q (q (q (w 0x165c00a42e18a62 0x560ca82150bbe 0x65628a83c10a2d 0xbe210ac48b09bd) (w 0x89c43043898592 0x12ae0d984ca8783 0x168a2afc51d0acd 0x15c2101c2030b1a)) (q (w 0x11a4224459389da 0x168e28f85668b37 0x161a2efc30f08ed 0x12b230bc1fd03fe) (w 0xbea25ec4bd031a 0x17a4295465382ae 0xdac3fd452b8b76 0x1a4e16682fa8d17))) (q (q (w 0x14ae11f83d10a55 0xff234bc1211081 0x158a34cc3bd01b2 0x8b2295c5690a56) (w 0x8ac15347c78482 0x17a62dd85e8902b 0xcea432c4090911 0x13dc179433b877e)) (q (w 0xfc227bc4890aa6 0x2e412a4889874e 0x22ee1ef8540911f 0x149c44b48bd8aae) (w 0x16740e045278a52 0x724151459d8b02 0x231613e86b49187 0x1ad2440c88107fd)))) (q (q (q (w 0x130444b48c78836 0x9f417748c9897e 0x41c08585849197 0x9d415e82ee919b) (w 0xbbc11e8566919f 0x7cc2c048d1857a 0x4342c148d383de 0x9cc17748d58212)) (q (w 0x7cc0b848d78556 0x90415348d983de 0x2c32c48db8546 0xa8a46ec6ad001a) (w 0x1c46e48df823a 0xf7c1ea851491bb 0x1124050844491c3 0x239605d814e91c7))) (q (q (w 0xa7a04ec3d50139 0x17a40d048e78446 0x17a635688dc8343 0xbea46ec22b0541) (w 0xd1c00e48e985ae 0xc6200ec085036a 0x27c14f41b58686 0x40c0a648eb8546)) (q (w 0x1e94213862491db 0x1e7c22348ef84d6 0x23c60c381e88f3f 0x111a479c2130a0d) (w 0x5aa47ac31907ba 0x91411648f78136 0xcaa47cc51b0a2a 0x23ee20083fd067a))))))) (q (q (q (q (q (q (w 0x146a47ec3b90a35 0x23fe1dc8515048a 0x146a480c1cd0f9d 0x240e1dc88ff045a) (w 0x1aa247ac81911e9 0xdd427848ef91de 0x2416119825e89e3 0x241e130819d02f6)) (q (w 0x1cc2484c1fb0bf9 0x84c129490b8f86 0x243e0fc8882921b 0xc1e18384950f9d) (w 0x24461a1833f07fd 0x7a2433c4d710cd 0x15ac42f491380c6 0x11241ba84de8ad7))) (q (q (w 0x123c2b8485f86a6 0x245615182a109a2 0x112248bc51f0a9d 0x246643c83c307ae) (w 0x1c621e1c3d70785 0xad4148491b8322 0x6d42ab491d841a 0x137c14c822c836b)) (q (w 0x15bc2b8836b0482 0xa6426f491f89d6 0xa662b785710882 0x1454051891f0369) (w 0x6d647085310a2e 0x1284116829905c1 0x247c47081b50306 0x14c428b85150146)))) (q (q (q (w 0x13fa0dac5310ab2 0xe4427f4299871a 0x1106038814e85c3 0x247e312856f8172) (w 0x246c35449218d52 0x248e0fc82f09237 0x249631287bf1115 0x54493c071110d)) (q (w 0x24ae3f680149253 0x1932496c4e70e6d 0x52497c6c90202 0x2c422049318882) (w 0x24d61c683809267 0x1cdc49bc3210709 0x2c00385bc9273 0x1c32e45bd8e5a))) (q (q (w 0x197600686c50016 0x24ee2b883e30a7d 0x34330493d8aea 0x24fe36d80070016) (w 0x12da4a0c38f090d 0x24ee16984ed1276 0x14f629e87ef0a7d 0x14fe22a84570ca1)) (q (w 0x1fbe388841b0c45 0x250e36084570c75 0x12224a2c3bd11f5 0x118c3894947871e) (w 0x15c2389c53f0c86 0xdcc02d49498a62 0xbea041c07b0106 0x14744134373858e))))) (q (q (q (q (w 0x1c4e38987c8904f 0x3723e4c41b08f5 0xe8a4a5c3fd0caa 0x25362ab85590686) (w 0xf7c18783a30ab5 0x17c24a7c94d0a82 0x73c0d3823b06c6 0x13ec2b2856309f2)) (q (w 0xd5c08d84488be3 0xe74186839e92a3 0x7e425a84fa873b 0x237e16a88de873f) (w 0x4aa4a9c2cd05f1 0x103c3124955809e 0x102c38f440f8812 0x1882207c40f0c5e))) (q (q (w 0x8ca4abc6f70836 0x91428889598146 0x103c4ab870292b7 0xfec19f8466881f) (w 0x97404d823292af 0x35407b495d84c2 0xcfc2ad495f8066 0x156c207496187f6)) (q (w 0x111c38949638806 0x1fac27e4965889e 0xe3435847eb889e 0x81410385e892cf) (w 0x25a605480f88bd3 0x25ae2df80650b09 0x2724b6c2af05e1 0xf8c2b5409d87ee)))) (q (q (q (w 0xe8e24f83a287ef 0x23ba2b5c00d0bdd 0x59418345ef85d2 0x23be0bf893a860f) (w 0x21c249dc42312c1 0x1f0c4a648718f82 0x225e24c8896929b 0x149a464c4971191)) (q (w 0x125c2fb45278932 0x1cc00180748bef 0x1d6235829c80e7 0x145a14ec6c50cb9) (w 0x228228bc67b0a86 0x14091465d8046 0x113c22341238006 0x22860e987988cf7))) (q (q (w 0x183a4b0c2d905f1 0xe3c2fa496f871e 0x25c619084ae8beb 0x6724b9c5d70919) (w 0xffa4bac233000a 0x8c13049778656 0x25ee1c6838292f3 0xa062c685ab0501)) (q (w 0x163639e84b50e91 0x18122d5c1ab12b9 0x12d43a2497d8722 0x342e947458e72) (w 0x25fe39880070016 0x1c7438388890ded 0x1c0428f87049303 0x261604c82a09307)))))) (q (q (q (q (q (w 0x97a13fc27f0f31 0x6ac459498781ae 0x147c39a49898782 0x15aa4c5c7310e5a) (w 0xf642a0498d8436 0x1d0c28f873e931f 0x16be2c885ae9323 0x4924c9c51f0d69)) (q (w 0x265647582a3009e 0x14524cbc4b50a9d 0xee432a45158772 0x3fc07e85849333) (w 0x3fe1ab887881fb 0x263243cc49109bd 0xa7a4cdc205040e 0xa412f499d844e))) (q (q (w 0x97a4cfc2271166 0xa6014819b131a 0x1fea4d0c6170b7d 0x268e1fe8401067a) (w 0x26524d2c33d085d 0x269e43c89958886 0x15024bcc02512f1 0x97a4d4c2270436)) (q (w 0xe8433d49ab81b2 0x10ec41385668cf7 0x22f645e855a904f 0x1eda4d6c3210961) (w 0x10342a649af88c6 0x95a206c8971192 0x9524d8c271017a 0xf6432a49b38426)))) (q (q (q (w 0xa8245dc8bb0a82 0x1443fb42d185a2 0x3430a4051809a 0x189c00386270016) (w 0x340038168936b 0x1e040808642936f 0x14c42ab4643829a 0x26ee166829e9373)) (q (w 0x18822b8c2cd0ae1 0x19b24dec0c90172 0x26fe005800d000e 0x270630d80bb0d79) (w 0x26f430c80bb0d49 0x64405c8628937b 0x26fe38b89be9387 0x2c00680070b65))) (q (q (w 0xb6417d45b38e4a 0x16f600685bc938b 0x17c4e3c19103d1 0x1ad40c8873a9393) (w 0x20644d184469397 0x1c41c249cd8772 0x95a4e8c321139f 0xfc48049d38192)) (q (w 0x5324eac1e903ca 0x40444549d7851a 0x276e3a684fa93b3 0x7a2343c2d30d0d) (w 0x84412c49dd80e2 0x6fa4f0c08913bf 0x6fe14882930086 0x126c0d2823d02e1))))) (q (q (q (q (w 0x34406a816893c7 0x279e499825e93cb 0x24324f4c0650b05 0x15ca253c54f094e) (w 0x1c1437a864108de 0x27b6080829293d7 0x127e251849f0aa9 0x7de0fb85f90dbd)) (q (w 0xff24f7c2270a31 0x81417e49f18136 0x27ce02f814c85fb 0xafa4fac45b0b75) (w 0xe4c45342bd857a 0x185e30b85ea857f 0x229e22f845b0b7d 0x27d2421c4171085))) (q (q (w 0xe343c249f588be 0x9bc133858693ef 0x27ee03881e693f3 0x4f24fec34b1269) (w 0x260c479405580aa 0x9ec44b48f38e02 0x28061df87e493ff 0x16fa274c36709d1)) (q (w 0x228c2424a0393f2 0x42c1f048a385de 0x281e27386fe940b 0x1902191c58f0645) (w 0x93c0a54a098202 0x43c1494a0b8526 0xb5c4144a0d8dea 0x28460aa82fe941f)))) (q (q (q (w 0xf82509c15705fd 0xaec4f64a15818a 0x26861c989a0942f 0x95250cc44f0f6d) (w 0xf342974a1b8516 0xa4c07d88ac943b 0x147445548ad941a 0x28862988572943f)) (q (w 0x53a511c39b090d 0xf840358a25818a 0x282c46981070216 0xbba513c2ef05e2) (w 0x227a513ca2704ca 0x1b9c5134a2983f2 0x1a94513c6630df2 0x1c1436982b10d1a))) (q (q (w 0xcd42624a2b8d7a 0xa4a19ac4ad0962 0x12f2258c21113c2 0x160c2c085d5091a) (w 0x149428344c587c2 0x160c2eb8171030a 0x63c0c480890b0a 0x1496109890d1366)) (q (w 0x1bf24d9c26f0f9d 0x13124f0c1eb0322 0x8341478151018a 0x31413389b2898b) (w 0x12c4262825904a6 0x1bf40dd81bd0322 0x1be4373807113c2 0x1c0c34686a50cc6))))))))) (q (q (q (q (q (q (q (q (w 0x7b450844c58a02 0x28ac34681e71367 0x9bc0c482529423 0x3141f08581145b) (w 0xa341448151017e 0x1e343108a11037a 0xae415a864100e2 0x1be437384c50576)) (q (w 0x1c0c34686a50cc6 0xa5a262c6bd0e0a 0x962508c1070422 0xc1a517c1eb0292) (w 0xae4517818f0312 0x284414b82910216 0x113c4564a11923a 0x31418348ad8b46))) (q (q (w 0x129c12c826f017e 0x2432253c2130322 0x175c4fc85870312 0x22b415a84a7030a) (w 0x6ec0de86630df2 0x260c47982131422 0x1a9438184c50e02 0xad638286bd0d1a)) (q (w 0x1a94346807113c1 0x13160838a04894f 0xcd2456c28f0299 0x12342b284ad09ea) (w 0x17642c085d5047a 0x3140d383e10b06 0x7a4456825904a6 0x151433186f90dce)))) (q (q (q (w 0x64425881bb037a 0x140435286fd00e2 0x1766146803889eb 0x1af4253870509ea) (w 0x13142c044a78d1a 0xae40c7818909eb 0xa5c148891d145e 0x19044d981e88313)) (q (w 0xc9a456c7e70202 0x23342c185d713c6 0x22b40c8818f0a4a 0x41c038878d0c42) (w 0x6240dd81bd0fce 0x1b9c37c86630426 0x1c0410981890bb2 0x1be437382b5094e))) (q (q (w 0x1c1434686a50cc6 0x28520c4ca2b0d7a 0x1234256418f817e 0xc9e20b8480856b) (w 0x149a240c4550acd 0x25cc25e44a783ea 0x12f610888010b0a 0x14963528a270da5)) (q (w 0x12cc256848b0369 0x644293c5310aae 0x149435e45d98d4a 0x287428545258d1a) (w 0x17ac0c288ad8a0e 0x23ce2c085870b2a 0x4c0f980651001 0x95c14481eb03ca))))) (q (q (q (q (w 0x1bf415681910f12 0x1b4c29287030f3a 0x198c35e86a50d1a 0x1882032c6e70df2) (w 0x15540fc84291106 0x122c25684b30dfe 0x11c4239846f032a 0x64437d85311442)) (q (w 0x27ac1e9843a832b 0x234284851d0a5e 0x6f414680130b06 0x161c0f281e90bd6) (w 0x96413482eb02e2 0x6543808213121a 0x198c37c86e70322 0xaac15682a90aba))) (q (q (w 0x1bf42a282af0c82 0x1af4369852500ca 0x1960c4868d0d4a 0x28220cac2df1411) (w 0x18840ca82f702aa 0x7b40a4825704e2 0x64414a81e503d6 0x11c625a86fe832b)) (q (w 0x12b200dc01b095e 0x175c292c48d08e2 0x12f400d825713f2 0x1b9c0ca81bd0376) (w 0x6560c886630df2 0x6ec133801b0f9d 0x28b41298259037a 0x198c37c86e70522)))) (q (q (q (w 0x84c0ca401b8322 0x1bf40c884b10036 0x61429185068037 0x1af20cac5d502e2) (w 0x62434686a50036 0x14b200dc70300ca 0x123420885b70bce 0x12c6256854f0aa6)) (q (w 0x1a3225ec07102a1 0x15b417c452380e2 0x28344fe88790892 0x5240dc81e903da) (w 0x1f9c148825901f6 0x6442ec87010426 0x1af437e86ff0d4a 0x1940c4801b0d1a))) (q (q (w 0x1ac4f4401b8dee 0x7940e789f88a5f 0x175c10682890962 0x8360c884ad091a) (w 0x73c144c1bb03c9 0x1be4238820c8963 0x1c0c280855d0cc6 0x1404292420d8dee)) (q (w 0xa5c0a481ea88e3 0x27e42eb84708a4b 0x1c0c258820d04a6 0x8360c886630df2) (w 0x832238c0a30459 0x6c0c486bd0a4e 0x62634686a50322 0x160429281bd031d)))))) (q (q (q (q (q (w 0x243412c8a2d04ce 0x1be437387030962 0xa12106c2130cc6 0x16444ea85ad016a) (w 0x7a400982990972 0x275a05ac23b0322 0x96429280b503c2 0x151437f84b1121a)) (q (w 0x6243808213041a 0x198c37c86e70322 0x1bdc34686a50d7a 0x1bf400d806505d2) (w 0x13ec19c84c28037 0x1960e781d309fa 0x2d622a810f104d 0x2d20c4c9f511b1))) (q (q (w 0x218205ac10f0252 0xe2c1bf420d843e 0x171c2df8351063e 0x1a3451486fe850b) (w 0xa6636987050d7a 0xc7e4a68245129d 0x139a19cc0b10295 0x33c3c944b1881e)) (q (w 0xe343f58486819f 0x12aa261c2f10552 0x12ae2cb89b90686 0x26e451083430fa9) (w 0xd0c2ac45258b2e 0x1296252853b0996 0xe2293c2a905e1 0xf2c242456d8202)))) (q (q (q (w 0x154c1e8852c8b23 0x7e429343d18a9e 0x1bfc0fc84c28a5b 0x177419a44c38d1a) (w 0x1b4c26186f6866b 0x1c43c042998532 0x16b613682ee8987 0x8622dbc26d0c71)) (q (w 0x3ec0a642198cee 0x1776058814e8bb3 0x1c40d585e784c2 0x198e3db87408c43) (w 0x44e2bf858b0225 0x5a22c5c7130909 0x3ec01c46778392 0x1be61d385088dcf))) (q (q (w 0x8660b1808f0431 0x1f62162c5af0589 0x9942c045af8642 0x19c03681128df7) (w 0xc64263855a8e03 0x1e7646c82f08f27 0x15623e7c0390029 0x16840e047e781da)) (q (w 0x1214204860c8383 0x17d443245a19282 0x25bc43247eb8c9e 0x16843f584630e92) (w 0xe3c1c686088b43 0x53c1f683828fd7 0x1ac46a48838912 0x2366227894091ab))))) (q (q (q (q (w 0x121248ec3e31351 0xd0c21649738812 0x260e2ac855707ba 0x26ce00a89bd0881) (w 0x23163e888c50c31 0x1f463e887f50c39 0x26da3fac0bb0881 0xfac21d49b78016)) (q (w 0x34005812487d7 0xd74035896a93af 0x10f447683ad0792 0x121c24283370876) (w 0x16221d6c10308ae 0x52a4b5c0cd0afa 0xfc21f5c48507d6 0x10d6242814b086a))) (q (q (w 0x1ac24f0c7c10e59 0x1cb42de49e3924e 0x123c26a844a8b7b 0x4742b982a10aea) (w 0x27da225c46f05aa 0x59c12e448f83f2 0x15ce003800b09ab 0x522bac22713cd)) (q (w 0x1154301472d8dce 0xf9c12149e78c1e 0x1934081870e87cf 0x27ae24e86b693d3) (w 0x19d439383ad0e7d 0x27de32686ed0e1e 0x275e4db89d7054d 0x1176230845d0b7d)))) (q (q (q (w 0x7aa230c8ed0e21 0x193a502c16102be 0x982230c07108c2 0x21ac36a4a0d91e2) (w 0x285613d82bc9423 0x283250ec1010299 0x1c4506c14f0162 0x28ae497814c944f)) (q (w 0x1532146c28d03cd 0xbc2516c49b092e 0x130c383428d851a 0x28ce03886429463) (w 0x28d637a80c90d4d 0x158c2b383651121 0x121c1ae843c9123 0x2634168443d88a6))) (q (q (w 0x15ac4eb42d18016 0x1c43f5888293af 0x28e60dc89fa946f 0x4aa51dc2bd114d) (w 0x1a8251ec003000a 0x15ac2b94a3f821e 0x29060b584d48ae7 0xad2521c1ad04c1)) (q (w 0x162406642b58b2a 0xa0e11b8282819b 0x15622c4c1f90939 0x289c00a45959352) (w 0x291601a80f09353 0xc9a523c37700f9 0x6444b843278716 0x292611182a092e3))))))) (q (q (q (q (q (q (w 0x193a525c03f0b05 0x342e845b78b6e 0x173a2e8c00b000e 0x29360058007001a) (w 0x19d439386ed0f31 0xb940ee813e949f 0x290e52180f685cb 0x16d23c9c5390f25)) (q (w 0xe3444143a5874a 0x29461c688649107 0x28da529c1d5136d 0x28cc35f4a3782b2) (w 0x15ce00685729467 0x20fe06b883f130d 0x29560bd817f0411 0x1902484c9090d91))) (q (q (w 0x35c37f8705135e 0xb860fd82e094af 0x121c51986431285 0x250e4d786488c87) (w 0x2772519c1591089 0x282435e49dd83da 0x16860a685a11413 0x190a52cca170c89)) (q (w 0x5ca321c0710fd6 0x1c42f3417386ae 0x296e16482fc8bcf 0x186a52ec0ed04c1) (w 0x1c3a52fc6230986 0x19a221ac6ff086a 0x19a6006800b000e 0xe2526c7291499)))) (q (q (q (w 0xc8439b4a619412 0x1b24261870e94c7 0x1c4408786cc94cb 0x19a6385866894cf) (w 0x1b32534c4e71499 0x297c2618a6b8836 0x106c2f94a5f8fde 0x1214243838f0c1a)) (q (w 0x29be0f68a2694db 0x1d22538c9b71375 0x186a539c6310836 0x118c3274a6b94d6) (w 0x121422a896e94eb 0x1154536496f8912 0x19324b7c96f14e6 0x122253bc74308c6))) (q (q (w 0x8145264a798fd6 0x29d653a874894f7 0x18aa4f9c9f30c01 0x284a53ec611135e) (w 0x22cc45e4a7f840e 0x2a060bd81ab0366 0x1c3a541c31f04c1 0xe343b04a858f6e)) (q (w 0x180a543c485090e 0x7ec0f44a8980c6 0x1c3c3018a891517 0x1ee63dc895c9513) (w 0x15aa546c7b70dbd 0x55c17e4a8f9216 0x194e16f865285fb 0x2072216c4c70859))))) (q (q (q (q (w 0x133c04c881509b2 0x97c548c0df102b 0x682549c227133e 0x266c43041a187a6) (w 0x2a5e04c844c952b 0x97c0cd80df099e 0xefc06f4a9984ba 0x97412f851b0336)) (q (w 0x48c19c88fa9537 0x113422280fb025e 0x5d406d8872953b 0x15ac4058a9d06ae) (w 0x23ea0bac3b90f82 0x21ce1308401005a 0x21c254ec3c70899 0x7ec03c4a9f91c2))) (q (q (w 0x190424481570c02 0x285c038838d1016 0x1c1435e86ff0cca 0x82c10f822902ea) (w 0x1bfa03cc7f510c2 0x135c54c41758962 0x10b42ab44b19536 0xede1db895b0ab2)) (q (w 0xedc4fe88750889 0x5d41c6807101c6 0x38c03c86ff0962 0x5cc54e41758fea) (w 0x21cc05880db01b2 0x1e40ba83b78772 0xbe4103815a80f3 0x5e40bd82e705f6)))) (q (q (q (w 0x1bd426186bc82eb 0x155c21184ca885b 0x55c2c544238ab2 0x132c2ad840314f2) (w 0x202c211895b1276 0x1f0c430821f0ad6 0x77c0ed82f88847 0x29320e3c1c709be)) (q (w 0x71c33486830fb6 0x5120e3c86102d6 0x51616d82f903b2 0x81403f81dd05f1) (w 0x11d40a2815a80ff 0xc442b5880b00fe 0xffc217876b061a 0x25e4130802d003e))) (q (q (w 0x20aa00fca3d01b6 0x19a4341829d08aa 0x7663898a8680ff 0x255423a807f028a) (w 0x5ac0e383550696 0x87c28980ad003e 0xed41de842310c2 0x1e43fa842d01c6)) (q (w 0x29ac3b187ee803f 0x202c0ec815714f2 0x21cc10f856b0162 0x108c00f87c110c2) (w 0x1fd403c842d01c6 0x279c3f78946803f 0xbf203fca6d12de 0x100c53c40ad85b6)))))) (q (q (q (q (q (w 0x5e412e87a3028b 0x256c04e8558838f 0xcac0a283fa83bb 0x36c0e381dd1276) (w 0x6bc4ad8556828b 0x51412f826110e6 0x7620a2c17514fe 0x1fe03f82071426)) (q (w 0x5d61038a1302e9 0x10b400f814500fd 0x7e03c87f501c6 0x17c301810f0bf9) (w 0x10ba03cc14f0296 0x156c543407f8626 0x6bc165871310da 0x262454983b705f2))) (q (q (w 0x7c0a2c8b30782 0xb6c2e6401f81c6 0x7661c68a76838f 0x285c32741dd8912) (w 0x1cfa14ec6cd0e92 0x121217ec743103e 0x277417c41dd83ba 0x14482825f0482)) (q (w 0x24cc2f38187033a 0xe2c3d44313803e 0x19d4393845b07c2 0xe341b187430dda) (w 0x108e2738740876f 0x133c43989470c01 0x1c40a780b1120e 0x66c07181750fea)))) (q (q (q (w 0x7c189817b12ba 0x241c26783fc885b 0x183402f814f0162 0x66c0d789630ab6) (w 0x5d4201817b12ba 0x38c189842d0836 0xbf43a04313803e 0x53407d88a485fb)) (q (w 0x1f0c5418860885b 0x29e41028388885f 0xc4c430821b14d2 0xc3c1a187568713) (w 0x218410d88bd0996 0x2cc05b83b68963 0xec2208489090a 0x97c0cd82250f6a))) (q (q (w 0xc4c1c4893304c2 0xd7402285b48713 0xffc18d83850706 0x2c405980b7029a) (w 0x104c201844100e2 0x1bc4071840f0832 0xede20d872f0cfa 0x1c1437a87db0dfd)) (q (w 0x7c25883b68bfb 0x17f2334c3890626 0xf64223840312ae 0x150412e83f70536) (w 0x156c2ac894f05f2 0x5f40bd84031502 0xc4c1c48669076e 0x21ca00fc7f5003e))))) (q (q (q (q (w 0x164a189ca070772 0x10ec387438985ba 0xb7c273892f0ef2 0xe2453481ab05f2) (w 0x281c43983a112b6 0x98400f87f50626 0xc4e499825f043e 0xede1fe89a50801)) (q (w 0x297a1ecc5311299 0x165c20788730772 0x38c18989330806 0xb643f14313803e) (w 0x21cc26788490466 0xe222a0c93304be 0xb7616e84ed0a7a 0x8ca1c4c541140d))) (q (q (w 0x6bc0ce8861000a 0x156c2ac853b12ba 0xe3405888808467 0x1d8420780710882) (w 0xe2420182330806 0xc4c00f87f501c6 0x133c4cf81688467 0xa8402684d9103a)) (q (w 0xc4e166899d044e 0x2a521c4c01f0466 0x254c53c853b840e 0x229229ec2cd0f56) (w 0x26340ad84b7025e 0x156c0d988611336 0xb343d582f905f6 0x9840d5898c8b27)))) (q (q (q (w 0xb343d5895304be 0x164c47789330bfb 0x8cc071853d0806 0x68200fc389003e) (w 0x12143b78393072e 0x13520d0c4b50912 0xb6c2b94233801a 0x76c1044389941e)) (q (w 0x164e17382f689ab 0x26d2334ca0913e5 0xe24414475791d2 0x92417c476b8f86) (w 0x288c306424994aa 0xb823d1c74114ea 0x11ec201855b0966 0xb8600f85f30c56))) (q (q (w 0x5543b581b305fd 0xd1c49980f488f7 0x156443084cb07ce 0x29e4201855b08f6) (w 0x6cc3e9434785c2 0x14d423d834702f2 0xb8453c84030ab6 0x1f0c4a7895c868f)) (q (w 0x10bc3f3889887cf 0xd1c1f3817b0492 0x55c3ab424985c2 0x82c50b8611015a) (w 0x186c318817510c2 0xb9c120886082eb 0xbec10382050712 0x9240ba815905fe)))))))) (q (q (q (q (q (q (q (w 0x13fa102c01f0f86 0x92625a839b03f6 0x17cc31482e18c56 0x241a1a3c01f0c5e) (w 0xff4130802d0146 0xe2606b898707fe 0xd541bc84d100a5 0x4c419683490632)) (q (w 0x35c47b80ab026e 0x98412e809501f2 0x21540d981ab0362 0xbfc1ce807302fa) (w 0x100c0aa88291132 0x256102834714f2 0x67432189990b41 0xa742048a5704c2))) (q (q (w 0x1c420188610416 0x82c204829c8157 0x6ac130825d14ae 0x5ec0bc82e705f2) (w 0x25410283470156 0x16ac17f409594f2 0x2ae0aa8a0f1132 0x2ac33484090f45)) (q (w 0x25453c84030712 0x5d204ac205068e 0x13fa055c095003e 0xe343928131896a) (w 0x29ec430897f0ad6 0x283c17f81ed040e 0xb9a09bc159015a 0xbfc4058207041a)))) (q (q (q (w 0x81c2c9417585f6 0x5d2106c17b02f2 0x2ac0ac8205026e 0x25d44ae4137812a) (w 0x283c422817590c2 0x1f340ba420582b2 0x4dc102820d10c2 0x25604a80ab02b2)) (q (w 0x149431782490c51 0x194c2f9862b0c4e 0x7c04a82df1052 0x17c478895c8157) (w 0x7b42f98a550156 0xb7c41482f90ca6 0x1842055c01f012a 0x7c30d80ab0ada))) (q (q (w 0xf6452e82fe826f 0x193a102c5970956 0x2ac10286cd0ada 0x672102c095026e) (w 0x1fac103879b000e 0x122417f880b089e 0x8362048a37090a 0x97c130821f14c2)) (q (w 0x4dc05584410162 0x672102c205012a 0xbfc0788207005e 0xee4121864302b2) (w 0x261c1308873076a 0x4dc055820501ae 0xa7610385d0840b 0x202c16c81ab151d))))) (q (q (q (q (w 0x19a2196c2fb05fe 0x9841968159146e 0x2ac22080b104be 0x1502196c095026e) (w 0xcb41a3c3890806 0xcb604a8137040a 0x8361068a371389 0x2541028347026d)) (q (w 0x29841068260840b 0x4dc05584410162 0x2561028095065a 0x2a0417c82cb14f9) (w 0x18c431781450962 0x1182055c095003e 0x156c2e988410242 0x97c0d782ff01da))) (q (q (w 0x267c1e089890f8a 0x2ac42c82271166 0x159c3074137812a 0x111c4fb84870736) (w 0x14743f4891d12ca 0x56407680d70ab2 0x97413082a90536 0x2a044a782f905fe)) (q (w 0x1f0c3e284b102f6 0x198a0a2c09510b2 0x216409b814514ea 0x17ca055c0ab012a) (w 0xb2c17d815705c2 0x4de00f8629012a 0x4dc3088463150d 0x2ac00f86310a8a)))) (q (q (q (w 0x516038842c826f 0x1a0c52689430ad5 0x218410d8859028a 0x25920a2c095026e) (w 0x90c14d848707b6 0x56407a82f90fd6 0x98452181ad0356 0x100c2048a5704be)) (q (w 0x25409b885903ba 0xa72055c1450156 0xbec17f82c70592 0x217209bc8590c92) (w 0x13540ea8885025e 0xbec0ad89530412 0x100c29e4145859a 0x6be04a80ab0ab6))) (q (q (w 0x18a40d782490c5d 0x17cc0a281b30c56 0x2540558953003e 0x22144d3885c803f) (w 0xc4c10484d503aa 0x7c42c82cd12a6 0x21720a2c0950156 0x156c49e84d1078e)) (q (w 0xbec2fe80b101da 0x6cc0bc817b059a 0x51400f81ab1166 0x7e055809512a6) (w 0x7c4cd8a391375 0xb343d5895303da 0x1bfa00fc0ab012a 0x190204ac62b0816)))))) (q (q (q (q (q (w 0x1dba076c6110816 0x219c47041458a3e 0x6be1dc8999076e 0x29ea0eec0630c19) (w 0x5fc16e4205840e 0x83604d89848413 0x13a2121c4990645 0x56409b429b8932)) (q (w 0x1960b78064826f 0xa8a0b7c1631001 0x1f0c4a7429d932a 0xb863e1831e85bb) (w 0x3c2e987c90b9d 0x15ac538400f8c2a 0xee40d788fa863f 0x97c4ac8872835f))) (q (q (w 0xcb602f8a0c8647 0x5641a3c6050e96 0xd543fa862486ab 0x7c37b871b003e) (w 0xde608e887a86ab 0x53411381010d81 0xf660a780b104be 0xf9e2a9881f0b19)) (q (w 0x10b612e81ab10c1 0x1c7439087130b45 0xb1c2de442f8e3e 0xb5c4df447b8592) (w 0x1c00582328963 0x15141638a81151e 0x226a119c1d70f86 0x1cec0ee84d58722)))) (q (q (q (w 0x29bc17f41dd8c1a 0x51438c435586aa 0x13a6390871d0e36 0x14f635e84090d81) (w 0x1d122a0c3550029 0xbf617e855307ce 0x18bc36688250c9d 0x102438243e78e06)) (q (w 0x68439e45678e42 0x81419686088b1b 0x39c2a7432d83da 0x147c3ad84410ede) (w 0x1c6438f87210c4a 0x164e00f871d0e36 0x1c8428f875b0a9d 0x168638e871b0e3e))) (q (q (w 0x1c1a2c9c5930029 0x7c3908713104e 0x1a7c22c88268b57 0x4842d586370d1e) (w 0x210408c82a901f6 0x26244d5816705f2 0x164c113899f1166 0x7b44d441678a82)) (q (w 0xd1e1a3871a8b27 0xbfc0ac80150156 0x1102055c1670b26 0x100c1c4862501ce) (w 0x5400f84e90b42 0xf62055c0ab0a82 0x7c073c64500e2 0x13e2055c0ab002a))))) (q (q (q (q (w 0x1d542a784ff094e 0x1c820b3c4b50ea6 0x225c2f8438994e6 0x7c0ab834687b3) (w 0x26fc103897c868f 0xb5c00f84b509fe 0x129e17f81ed05f6 0x5425386210b65)) (q (w 0xcb417f82fb05ae 0xbec17f880b05ae 0x2ae0558015068e 0x2ac00a801f0e3d) (w 0xcb61dc84448157 0x19b21a3c4031139 0x14ec0ad8895001e 0x17f406b80db01b2))) (q (q (w 0x150410482cd0f56 0xbec05589530156 0x2ac18980ab059a 0x8262c982f8801f) (w 0x541aa89330645 0x2ac10482d9001e 0x82416f80e6801f 0x2ac0078015003e)) (q (w 0x1bfc204871a801f 0x14f436640ab8e82 0x82608d889281cf 0x1b2436381450d95) (w 0x12d448b42d98d9e 0x1d7453987610c5a 0xeda189c2fd0836 0x8a406c851907be)))) (q (q (q (w 0x1dda191c3bd0d32 0x19842e7861504fa 0x6b60d6819c86ab 0x111637281450dc1) (w 0x18ac3188a290c39 0x1b7422286de894f 0x18a40a2862c888b 0x51613e862b0c62)) (q (w 0x13e617e84e9888a 0xc4a29dc3571231 0x103c222840f028a 0x2a444064145801e) (w 0x28a436a4145828a 0x163229ec8570d7e 0x28b429e85418de6 0x116c29485f68a7b))) (q (q (w 0x154c0f7848906c6 0x9f444f84850aa2 0x1d0c39b86c90c56 0x5436f86750dda) (w 0x51400784e70b1b 0x13a41894145881e 0x17b411d89fe89d3 0x187428f89230626)) (q (w 0x1d7c309861f0c5a 0x104420b8a730ec2 0x3c00a84e90836 0x48408c858a8627) (w 0x162e1aa84e99082 0x106c30a83c71081 0x97c05880150b16 0x3c18982270646))))))) (q (q (q (q (q (q (w 0x129c5354313828a 0x13e4253c0150836 0x2c454e44f9801e 0xc8c1aa81af06ae) (w 0x3c2c6853d0772 0x540a284f90a02 0x3c18984a70626 0x6be3798798828b)) (q (w 0x1c3c22781190b81 0x213c42b84850c9a 0x1f1427385cf0e86 0xaf43ce4313828a) (w 0xd5624288a713ea 0x97a253c54d0976 0x12ee06b83fd115e 0x1b9437086d30a3e))) (q (q (w 0x6be34081ae89f3 0x1024201848f09f1 0x2aa27cc00f002a 0x13e44c8873f0976) (w 0xc4e1898403028a 0x295c20484e91481 0x1f1452088410232 0xc4e0a28313101a)) (q (w 0x5c43b785210b75 0x1d1c1c98397055a 0x248c34086f30e7a 0x129a25dca290912) (w 0x1bb43a187371322 0x9ec13a84bb0cea 0xb6422282fd145a 0xb66189800f002a)))) (q (q (q (w 0x147c284818704b5 0x1b7437286e10f76 0x1aec32d889684b7 0x12640e981af0562) (w 0x9d43c284fb0726 0x1ddc491854b04f6 0x6be0fc84170822 0x83c0c4425b84b6)) (q (w 0xac428482f10b46 0x1d0c36489910e7e 0x1b7c33a86ed0e4e 0xff418d83a104b6) (w 0x105c14c80d707fe 0x5416c84030812 0x6261898145001e 0x96e36e85330dc9))) (q (q (w 0x28a42b0839f0d8d 0x248c2428a2d0a82 0x54007825b0a02 0x166a12dc3130312) (w 0x173c19783570236 0x1c3c0f9833b06aa 0x227c467844f0c9a 0x19d4242884f10ae)) (q (w 0x1b2439487270dda 0x96c36f8743002a 0x96e0c48313001e 0x1ea40c9811107c1) (w 0x115415f87bb0876 0x198436a84b50076 0x197c36e86e50d72 0x540d786d10db2))))) (q (q (q (q (w 0xe8434c84170822 0xff41dc83ff0636 0x100c204829901ae 0x514189818904b6) (w 0x62c527403b801e 0x12bc17681d106c2 0x151c2a485290ad2 0x104400a88210902)) (q (w 0x1b241588737082e 0x1b7c3a1870f08aa 0xe841dc831b0076 0xa6406b83fd07fe) (w 0x62412d84030812 0xee00781450626 0x44615182d305a1 0x51630e841b09cd))) (q (q (w 0x48431e83ad0da9 0x197c36c86d10232 0x5412485fe8313 0xb540a980548317) (w 0xf141d683db0c7a 0x197c36c86d10daa 0xb4202ac6e10312 0x20fa088c1110386)) (q (w 0x44401a869502a6 0x6240c580550766 0xff4330880d0dc2 0x102436987c501ae) (w 0x1b6c00a84e70806 0xec00781450dba 0x62615488c280ab 0xe340c5c0710705)))) (q (q (q (w 0x520c9c3ff0636 0x15602a81af891e 0x6260fc818905e1 0x5a2124c0090a75) (w 0x96e15182a1044a 0x232a067c0d7019d 0x18ac0e482a30552 0xb4602a800f0dbe)) (q (w 0x2ac420853b0869 0xb6600480b101ae 0xbb64fb82d51185 0xecc41f88110ed9) (w 0x6b40e488df11f6 0x1ca4406824904c2 0xb4416c880d05da 0x6b602a803b002a))) (q (q (w 0xaa446587c50c55 0x1b7c0d685cf04b6 0x20e20d6c055001e 0x1c3c4fb880d0162) (w 0x5408c81210c9a 0x45440689f68493 0x9242e78099023e 0x15602a8015035a)) (q (w 0x54007848f0289 0x6b64248448828b 0x51406b8a510531 0x22820a2c055001e) (w 0x1d5413d82750932 0x1ddc1cf83930ea6 0x12d40fc89230f0a 0x9262738411082e)))))) (q (q (q (q (q (w 0x100c20481930531 0x54007814509ce 0x11bc2e0414580aa 0x10241fe82988327) (w 0x299400a42d18806 0x25b40f0829485b3 0x786326814d055e 0xd5c224846f125e)) (q (w 0x3c36f801505b2 0x51402a803b0d92 0xb6408d81e08077 0x3ec36486df002a) (w 0x1540a2800f0076 0xeec4e882988077 0x113c22484470696 0xeec16841e1890a))) (q (q (w 0x10243b080ab019e 0x173c0078a6503c2 0x15400a803b0dce 0xf4201dc1450e6e) (w 0x11bc22340558c2e 0x5c40098a4a828b 0x1d040c4869c8027 0x248c154825a8313)) (q (w 0x6263a0869d0312 0x7860fc889f0e91 0x1c4436684c30d39 0x25b4327819304b7) (w 0x1b8c3a0869d03f2 0x1a740f086cd001e 0x1b8c0c486cd0e82 0x276a0c9c03b001e)))) (q (q (q (w 0x14bc2f181710972 0x19f40878781087a 0x28a4043872f0de2 0x1b3449182ab055a) (w 0x3c371869d03f2 0xeec43e870283c3 0x11bc47184470696 0x193c3a481e10e22)) (q (w 0x1a740fc896d1452 0x174c366800f0dc6 0x1cec3a081890326 0x626007803b0dc6) (w 0x193a0c9c4570f6d 0x8a43a841e188de 0x12141a3843a85a3 0x1c4216cc14b0162))) (q (q (w 0x464090864f0326 0x64e0c4803b0e82 0xbb61cb84070911 0xa0e0fe81ff0505) (w 0x96e01d819304b5 0x193c15789230e81 0x1b3412d811b0d3a 0x3c01d86e30326)) (q (w 0xfac38141938312 0x1c4422b82d904b7 0x3ec08a811f0c9e 0x62401d81930ba6) (w 0xe9c155821685fb 0xfc21f8295052e 0x16fc2d485850082 0x1e0406384510b76))))) (q (q (w 0x10f4176876504b6 0x1cbc378867d0e06 0x1c44366808701f6 0x1b8c3a0824b11f6) (w 0x174c0508099001e 0xec17e81890326 0xa4c07182828083 0xabc1f3896d05de)) (q (w 0x45c47d86cd0c9e 0x26405082fd0082 0x1d0412581930ba6 0x3ec007803b0dc6) (w 0xf544bb403b8312 0x10647d83c5061e 0x18f2071c36b06b1 0xc4c6e508c6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,16644579511),(9,16616688715104353277841031299877453839),(10,46),(13,117660227911766),(14,70427603630808318149271692),(15,106115153797167),(20,8412557571358731853959),(28,385050),(29,136351723864161),(32,8929206034601757261958),(40,1094495120404078731),(42,168800160878696225431341351199923669180450),(50,13282196227155414196269),(57,1179791),(58,1139534965237194939),(60,981886983012212758),(63,1117012018358452376),(64,1099011914909311159),(65,435806883542358030672054009992),(73,102158511920029105136517204),(74,963853890657984601),(78,119861331779735),(85,136353804058713),(86,106114483200145),(87,977380085656101010),(90,8965680623108684742715),(102,118477903405421912725274630),(103,6752197464743073595478),(113,121510666264714),(114,68723839295544),(115,1117010367815032890),(118,7895909108658951888924),(126,15089733908563463725062),(127,120410617634955),(136,76472970648196653763477643),(137,1825580289944514897476308764278790),(145,102265051635847),(147,119859250954395),(148,98410317701146),(152,544997684231667760),(155,869297542688546844),(162,1139531116342124698),(179,309521583996816486662591152175),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,2028404386284037923462673126735878),(184,14905419600110310195234),(185,986399930166952070),(186,1089973376687440040),(187,99515601338502),(194,23757373539),(196,9298023790046486437952),(197,5369282607),(199,14351864157160289263626),(202,8194393096125162813400294109806626),(203,1139544311555875029),(204,10847144907794660253702),(206,11275657350),(207,12215181446),(208,2515318406800869481699318296150082),(214,986399379404103768),(215,66528037576769),(218,1139547611231699126),(223,10994529716347483832364),(224,1819486138248028170),(227,8412584596254762442891),(236,1134992874514653265),(238,9150233644884560633903),(240,9335169515515353694236),(251,105562780344367),(257,2271877479334687806636249575604240),(258,869293696008462448),(260,1094495120403964043),(262,103366643605651),(266,129755929460835),(267,11289920813158069854226),(268,282270278373146871828672757766),(278,837769598330101906),(279,1089973376620331187),(280,1089971177462849682),(281,76171513983568989845381297),(289,33853944681719847509622818),(291,1134992872366907451),(292,4464621029226963279919),(319,164713282643592123120496281013406914592793),(320,2028399433919380983149711151349784),(322,8275478164164698885393287817478154),(324,265738769448411174),(326,2398342468351689973774),(332,117660630597718),(333,37480722217142522764345388),(334,8154375214670621786268),(346,1751962934190071846),(350,123617277192009961460531234),(351,563012082808397901),(354,2515266397298923014271456770277404),(360,1094498968963309715),(364,968327252373364762),(366,1135044011536842919),(368,1135044011536834727),(369,972895730301067417),(370,41875144472763757057525538908229812372),(387,29922832695026112912244742),(389,6241755206),(398,544999334170198057),(399,76472970675220451356410024),(401,9150679553479170785427),(402,68725986951245),(403,66526963793993),(406,1094495670428688586),(410,123314861323729655803740198),(412,1237018),(419,118207567044691),(424,1486237360156401674),(438,76473745663674071132086487),(439,62871706699349633019265160),(441,106115422920864),(444,986394433817034909),(452,1135043455740772441),(462,1712272),(465,15638003879),(466,156546505898354161178027518096747805097990),(468,123615616849935886723506194),(471,12470404365078758055954),(472,12470512453668838203410),(475,9150553451042148909206),(480,133603213631656),(481,1089992620221554834),(483,1269782),(492,11419275138694105665279225301307527153371190722594),(496,14351864145614343323654),(507,134706416558269),(518,170161290386944800003175935223805742743586),(519,136353804386393),(527,1121521666105204940),(529,136347495702616),(532,1121521666105114777),(533,125359158403281),(534,12282380465),(535,76171477310773165004947516),(537,6107389969),(544,385046),(549,9335169514413695000733),(558,123314123386407213708361757),(560,1117012564825276463),(562,2515266406971510306941989988876316),(563,118761685926088),(564,1026942225773822109),(568,950361788171845811),(572,138553297944732),(573,8929093430319905046642),(576,563013731606028348),(582,23757471843),(583,544997683828891695),(584,1982691),(590,66524816007216),(591,16711983320),(594,139104932503720),(597,139104933011633),(600,7121294487350735511648),(603,139102986395821),(606,3154329622),(609,6107389999),(610,14351864159359312551942),(612,16644907208),(613,15638003880),(615,14161469587),(617,56630755123282),(618,508963388580306958),(627,7584096344),(632,138554371711148),(634,2028404386283927211470834052063238),(635,4464621025927824416824),(642,8929070911221921120426),(650,1099011914909573335),(651,9298276039463032750258),(657,14362001423),(658,9335174031210213507229),(659,12684107824),(661,20771621605574722358532351492748804162),(662,103911432658991),(666,136905506881717),(668,139104932790485),(671,1134992874514653275),(673,1135043461982617780),(687,134698563764284),(691,1135024762164027481),(693,1026919683100868776),(694,3959808029),(695,3691372569),(696,1139544861982597307),(697,1026921332435419304),(698,133603213631535),(700,563016481592983602),(701,1135028616293875868),(702,14499438098204019736582),(703,14647012050793696149510),(704,14315123789751604543522),(705,14942159955973048975366),(706,15089733908562725388294),(707,15089887040847405711394),(708,544997681681326127),(711,14647165183078376472610),(712,53332220223571),(714,76171514087164425658622131),(715,139104933011672),(718,247605539200120032794440384522),(721,563016481593065532),(722,282280554095039643588122443794),(726,66524816048183),(727,463924643527843887),(728,3350845),(729,98967590600806),(730,2028448957264014187361744988487686),(731,9150404801458388541468),(732,62128917282904),(733,14942313105852063088706),(735,15052993570294320398402),(737,284757342196298330348913704994),(740,3187027),(742,68915893012521213693763723),(743,80273610948720),(745,1116972981198831736),(748,1269774),(750,1237006),(751,995415378108162204),(754,136355885326525),(755,12282282031),(756,7121262966551994310710),(758,37783396497502685851615297),(759,8006855301971831169081),(760,170160459558587824708729868625326983553058),(762,702640713217220636),(763,2454431560583041301546289728946210),(764,105562780868657),(794,65893393987040003142942866),(810,118761685926023),(812,819735405792378934),(814,118211594018951),(817,136347495702620),(818,963869287847886934),(822,80273610948704),(825,56523849670887885788373074),(827,102815814008966),(829,120406858768467),(831,15089828501748159987722),(833,1135006073687965820),(835,1139544308938367149),(837,1026942225639629000),(841,139101174456480),(842,7969754636150751019153),(843,1094495118525128843),(844,1094493471136735379),(883,1269807),(892,522480784801194034),(893,960671696029278924051612762146),(896,222849156487367541195838472207),(905,138553096110173),(918,155),(933,79172421287985),(934,1639378441399271468),(935,62128917135430),(940,26391433527313),(941,136347026006112),(944,136349643309145),(945,6107389974),(947,12507189738243388162054),(948,102261024579611),(950,1026940026482163865),(951,544999334170386520),(952,119859250511899),(953,133602944950419),(954,463901001410535466),(955,62126769504303),(956,981870488190722141),(957,702623118883528763),(958,100617260572819),(959,8412683683694915035271),(960,6107389966),(961,4464621021529240969264),(962,4464621025927287545904),(963,1094477525801844870),(964,544971292731129894),(965,563016481123033141),(966,3691192334),(967,136904768675993),(968,1139547611231568050),(969,9335174022963071123625),(970,47832514355250),(971,1134987379708313724),(972,2028448957264014187371642338213922),(975,9335079442422691332250),(976,1117010367546597430),(978,1116998272918749241),(979,14563549281),(980,14315123807345938333762),(981,16980418748),(982,106115422896301),(983,16309330098),(984,1139516821147631770),(985,103366643826827),(987,7584096348),(988,1089975026156232870),(990,66196252509633430609363084),(991,119857237196827),(993,2040037),(995,851282596369686674),(997,981884780365078567),(999,26),(1000,1116998270905163831),(1001,76169447916702588443394204),(1002,1139536064882999453),(1003,463901001343385614),(1004,463924642386993199),(1005,68727060832347),(1006,35738087784477),(1007,9335079442422691348680),(1008,986406529451647123),(1010,990912328639144083),(1013,9664471121),(1014,463901551636135983),(1015,9150566928848098377817),(1016,1139544860908855483),(1017,97314363244624),(1019,1094495120404332698),(1020,118211594215559),(1021,1026942225639637192),(1022,136903694622889),(1023,12953321521),(1025,20605488386033820290249021572315152450),(1026,1094477526070509718),(1027,1094477526070542490),(1028,869297544030929050),(1029,12953428128),(1030,133603213631638),(1031,1094495120471548054),(1032,139102919434394),(1033,118211594494102),(1034,1094477526070386835),(1035,8154384215269987958920),(1036,120410617782426),(1037,5838684185),(1038,1094498968359362743),(1039,563016481593032760),(1040,563003285842837578),(1041,120960977428619),(1043,73448811145479500027363354),(1044,106115489833113),(1045,50583642390587),(1046,120960977617101),(1047,213009),(1048,3959660566),(1049,4464621029226963206169),(1050,62129655578721),(1051,1094477525802115206),(1052,6107144214),(1053,544997684231815238),(1054,5838921754),(1057,8120967241),(1058,106114214789265),(1059,1094478076094898330),(1060,14831853656),(1061,11879637126),(1062,56630755123222),(1063,68725987016733),(1064,9298276040561604878514),(1065,116005389664343),(1067,68725987041368),(1068,106115422724249),(1069,13623754766),(1070,1139516821147566234),(1071,1017933926067683482),(1072,12282380456),(1073,16712106073),(1074,66526963753040),(1076,1139547611231781084),(1077,68725987041360),(1078,14563418204),(1079,14832836705),(1080,9298276039463033012434),(1083,8929066404872709161106),(1084,133056746307754),(1085,869297544366366874),(1086,508963389251969098),(1087,562985691509047338),(1089,62128917241870),(1090,1139540462862344379),(1091,5838921742),(1092,517963990832963606),(1093,3691200537),(1094,972895730502123655),(1095,30790016974873),(1096,2535588436399185723618892452528194),(1098,103366643654795),(1099,2535581007851665260734022372622370),(1101,56630687957006),(1103,68723839295536),(1105,4612231007314788229180),(1106,106115422855322),(1107,123315045737123898500644930),(1108,118761684885527),(1109,116006262300722),(1110,112434676557185976996626482),(1112,120960977158219),(1114,68725986951197),(1115,247603725590029681966163705866),(1116,247615211787430718275924312130),(1117,9298262528113656627335),(1118,1135044011537268916),(1119,1026941125792456904),(1120,63227757641747),(1122,1116992773347090489),(1123,9150404769024406110233),(1124,2535600816102142132265419658395682),(1125,66524816048153),(1126,15089733922307694616582),(1127,68727597441077),(1128,68725651284021),(1129,117269494144196338226946082),(1130,122407096840666035289022479),(1131,35738087759897),(1132,14831853585),(1133,102816485294234),(1134,1094478076094660755),(1135,1139531114798727325),(1138,5838675982),(1139,1094478076094881962),(1140,106115020095645),(1141,103366643761299),(1142,6107144206),(1145,20605468108575674564080548788530642978),(1146,8412701705241055789210),(1147,98416425255046),(1148,8966135548799832473746),(1149,118211594076294),(1150,1094498968963571890),(1151,1094498968963571893),(1152,16616688737389691836617105506075492358),(1153,73450582456316567458594962),(1156,837748699420827695),(1157,1876088),(1158,517946396499173414),(1159,508942495712141337),(1160,128107534688406),(1161,26391433494545),(1162,9335169510015715729562),(1165,100062000963623),(1167,83569326612527),(1168,100065759461423),(1169,62126769537071),(1170,981870490875068471),(1171,5838921775),(1172,712759),(1173,56628607377458),(1174,6845898840),(1175,102265051283483),(1176,22),(1177,1237039),(1178,62128917135374),(1179,56630687907854),(1180,61578490232846),(1181,136903627784393),(1183,864790096045736000),(1184,6510313489),(1186,1094492917018550406),(1188,1139547611231781052),(1189,7969961829223346929810),(1192,120960977182859),(1193,139101174456496),(1195,128107601912018),(1198,1089973376687440038),(1199,7969961806681882173575),(1200,139101174407344),(1203,100062068351030),(1204,7969808679346547925128),(1205,1744450650320982378149293051691014),(1208,468430991934283823),(1209,66526963794007),(1211,972895730435014790),(1213,62128917102606),(1214,79172421288017),(1216,8929206034048377094166),(1217,1121530462466654360),(1219,118209782366361),(1221,1135043461781430389),(1223,1135041812513841332),(1225,9150404784419448447030),(1227,544999334170386488),(1228,1094495120471548039),(1230,1094478076094898346),(1231,133603213631623),(1232,153824247165813226898073070772647151149090),(1233,8412710711340798935190),(1237,118209782366355),(1238,56631426211878),(1239,68727060832285),(1240,544983387358937113),(1241,14362787992),(1243,1026919682631098536),(1244,139104933011688),(1245,1139516821147631786),(1246,117659959230487),(1247,98967590600800),(1248,963872585039691799),(1249,684577383084515351),(1251,463901001410535438),(1252,463901001410535441),(1253,1116992771199459367),(1254,8966144560948835467414),(1255,4966629423),(1257,47832514355238),(1258,136123914136696357036982884273683326713862),(1259,68916815340722098231640220),(1260,32439284244505),(1263,265742617134940179),(1264,15369650290),(1265,100063075033135),(1266,968367938397724810),(1268,119857237327899),(1269,9297978736459637071920),(1270,32989308665885),(1271,1099011913835569335),(1272,972895731106341011),(1274,122408351372412926619615298),(1276,123617129618052973334986786),(1277,3221610538),(1280,1094495670428459155),(1281,20106601885204116591857456178595725346),(1282,3154403342),(1285,270248417060904986),(1288,8043645175991806591040),(1289,106114684526737),(1290,1012672735531866483567863734306),(1292,14831984737),(1293,2250768520160596942870),(1294,3959660558),(1295,134704335314994),(1296,1139547611231649980),(1297,62128917282833),(1298,3691102215),(1299,12281315375),(1300,563012080190840879),(1301,102265051283470),(1302,8121000024),(1303,2029367053930761338907),(1304,119853210361903),(1305,106114214731921),(1306,981902378725490711),(1308,11476009007),(1309,20771215915288153484462613428554760226),(1311,837769592356388891),(1312,100615112966278),(1314,6235720156976914792593),(1315,66800826302568819349110920),(1316,1094478076094881946),(1318,98967590600816),(1321,1026919682966642856),(1324,702630267789467698),(1325,869297544030847121),(1329,7516905543),(1331,1117012566838542363),(1337,9298275989428407902297),(1343,106114214764689),(1346,119853277741146),(1347,136349643186268),(1348,981863889644150822),(1349,508932598966394894),(1350,105559626580032),(1351,810746350761476216),(1355,986403780672282771),(1359,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570162,get4 s2570162 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570162 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146a0c9c1cb0b49 0x119a12dc09f0142 0xeac1d2428387ba 0xbf606c89cc85db) (w 0xc4e0e284ef10f1 0x1e2219dc3f90899 0xd5635887370322 0xffa1acc7d10d45)) (q (w 0x189a013c0270046 0x10ea1b0c6ad0172 0x184307439f821e 0xb6608782d880c3) (w 0x209a1d2c071138d 0xc3c23a41298252 0x43c09443ab861a 0xaec0828128875b))) (q (q (w 0x9bc0c68256820b 0xaee1d0839e8253 0xaea1e2c6630e3d 0xaee1d58467089e) (w 0x1c1a1e8c7fd05fd 0xaec1eac70f1432 0x1d0c3db87208577 0x1b5c15883ac87b7)) (q (w 0xeb6201844f10ae 0x113c1d684850e0d 0x18121d6c2bb0806 0xf9e0ab83dd8866) (w 0x202c4df8a7f07b9 0x11e438383e711d2 0xeb615d886f075a 0xeb415d886f0e41)))) (q (q (q (w 0xca6194877e8577 0xff447c809b0a35 0x1c6c3ad8054875b 0x157417782f30556) (w 0x15638f866b0e2a 0x1b4136827d12d5 0x1e0402a808d069e 0x43c0a5839f1056)) (q (w 0x1ba4335871f0dae 0xaec280844f07d2 0xc342ef40558e0e 0xb642278a8487bb) (w 0x223202ac055089e 0xbcc36b42d981b6 0xaec2cb805487d7 0xfe608784bc80ab))) (q (q (w 0x1c44387883b0e19 0x2c418d848b07f2 0x541fe83fb075a 0x25a411643ad850e) (w 0xe7c5428706845b 0x3c22783ad0742 0x222c312405580aa 0x165c02a439f8d52)) (q (w 0x1dec36f40558576 0xeb651880148577 0x1542278403090a 0x204113885080ab) (w 0xfe6081888a8103 0x17ea1fdc0710fad 0x1a8a219c6070322 0x10d603886dd0fae))))) (q (q (q (q (w 0x1aa221ec9f11295 0x97a1d2c719074a 0x17bc1f5409d813a 0x15bc31543eb8dae) (w 0x27440e44458d62 0x14442ac44a7844e 0x92436444b988ce 0x1b3435c86c10d8e)) (q (w 0xa0a124c055002a 0x7c4501428387ae 0x16e409881670822 0x11d41ad86c9071a) (w 0x7c35083270506 0x9241d586c10d8e 0x1aec36786cd002a 0x154227865b0d86))) (q (q (w 0x9544e1825282cf 0x186446384848493 0x92646282490d52 0x1b7435183590fd9) (w 0x136428b42498492 0xb3e15082a7059e 0xa7c1d084d910e1 0xb3c07d81330876)) (q (w 0x4d407a429f889e 0x26dc4f2803312be 0x137c0e481c5106e 0xce11184670a26) (w 0x272c38c84f70e6d 0x100c00a82531256 0x9b42dc874081eb 0xcc20180f50bde)))) (q (q (q (w 0x113c00a820b0492 0x1ac43db86a88067 0x3d4019829e81eb 0x12b2019c44f0506) (w 0x12d40c881b9042a 0x1b7437186a3086a 0xdac00a80330dbe 0x11e4141847506ea)) (q (w 0xe92019c3ab02ce 0x55c2228a870e96 0x113c42c801505f6 0x11e40b380330596) (w 0xc5418b84748067 0x1364099899c826b 0x11e41418081059e 0x27ba040c2270756))) (q (q (w 0xca10ac3d707c6 0xce0b381350102 0x113c040c7b70d91 0xf6a02ac0550d82) (w 0x12e41d0851d0ce6 0x1ac209ac4670ab2 0x24820b3c7370322 0x4d42018427090a)) (q (w 0x156209ac015089e 0xca111c4670a1a 0x4d61d58055026a 0x92639b83fb0d61) (w 0x27ea14fc4850e35 0x20436042cf83da 0x36c33b84de8103 0x88e40682230d32)))))) (q (q (q (q (q (w 0x13644ce8133100d 0xeac23c8223094e 0x85423a836b06ea 0xf5402a8033026a) (w 0x9e01388168067 0x21b41ff832b0042 0x7b40fb82570162 0x1c6c1368191093a)) (q (w 0x4ce22787410e6e 0xf74099858908c1 0xa0c23b801501ea 0x2a32099c3dd089e) (w 0x4cc09ac6d7089e 0xa9410583548267 0xca42e781c90232 0x2e44d1862b077a))) (q (q (w 0x3d42c484410162 0x11cc2278015078a 0x15416a87ab0faa 0x4ce09a80330266) (w 0x4d616686351375 0x13344dd850f0ae1 0xb3c4a9421589b2 0xdd41b584df0372)) (q (w 0x5410a819708ee 0x65e019813300aa 0x245403885dd1345 0x11cc00a82fb025e) (w 0x4cc16687ab032e 0xfaa097c03300aa 0x7420181f7090a 0x109c0ae84ab1372)))) (q (q (q (w 0x11dc1b883770ab2 0x113c00a83dd0506 0x76019812f0a62 0x1eac1ba841f0b2d) (w 0x15400e82cd0ae2 0x76019812f0a62 0x7416a87ab0a49 0x760198055025e)) (q (w 0x136423804d1339 0x290436b871b0a5a 0xc8c40680db0076 0x1541138987002a) (w 0x4be00e800f003a 0x165a099c1ed1471 0x14c411389ef013a 0xcc00e812f00aa))) (q (q (w 0xce10f8a8e803b 0x15635289c70df9 0x27620984190b7d 0xe4c243836709f9) (w 0xe1c2298486825f 0x85648884ca832f 0x87e1e580910b69 0x2402111c1a503c9)) (q (w 0x2240218019034a 0x53c0a681e903ce 0x133c47d40198476 0x6417842a5800a) (w 0xe8c130401985e6 0x109c1ff855b067e 0x4fc21580f8862b 0xc9e0fd87588647))))) (q (q (q (q (w 0x21e2195c1cf0b0d 0x7a400a429d853a 0xd9e10986c886ab 0x9621acc8c506b1) (w 0x255c2aa436b8426 0xdde1d383f486eb 0x4121d1c78305e5 0x1c400c410588b2)) (q (w 0xeae16582a2874b 0xb2616382c90cc9 0xbea012c025033d 0x165a0cfc2070592) (w 0x67c17f42c98852 0x1b4c0fc81e8833f 0xf1634686a50322 0x7b44a989af0e09))) (q (q (w 0x1bdc0ab864100aa 0x1a3400d83c5033e 0x2a2c300401b8a46 0x1a3435281910036) (w 0x28c118401b8a46 0x1bfc00d86fc80ab 0x101420385be8037 0xf1628f8562833f)) (q (w 0xe561ca83990f51 0x45608a81190b9d 0x1ae21ccc1d71499 0x1b221e5c6cd04da) (w 0xa5a1eac70f021e 0x7e40f242978426 0xbec11982fe83cb 0xab427a814c8467)))) (q (q (q (w 0xbc4062826504d2 0x16021ebc14f05e6 0x5240c782930556 0x95426286fa87b7) (w 0xf6e0b783db0296 0xab4134806700da 0xf5e17882f307ae 0xca21b4c36906dd)) (q (w 0x34c0674329861a 0x3cc1a287fa819f 0x56404240f381e2 0x11242bd844c86df) (w 0xc3c1a1859487bb 0x86c11388bd0996 0x121433d83f087d7 0xdde190837687f7))) (q (q (w 0xa7220cc0950e35 0x20e4387429d8392 0x24cc00a442b8c9a 0x1fac4be871a886b) (w 0x118621a8260888b 0x1912233c15905fd 0x15ca239c1571062 0x139c39444758f86)) (q (w 0x6ac255895c88ef 0x18143a5891288f3 0xe0e1c88382894f 0x8ce17d82cd0465) (w 0x12e638d874b03d1 0xbfc3dc81d70065 0x9742a2884505f6 0x258410d842c83af))))))) (q (q (q (q (q (q (w 0xb401588048437 0x267410681688057 0x83640a880c805b 0x1e7a042c15d0109) (w 0xb620aec30f0766 0x118212ec319083e 0x2bc07b442d8336 0x56410382f6815f)) (q (w 0xb6026802c8977 0x572026c23303ad 0xc3c141415d862e 0x8ce0b088b683af) (w 0xbb210fc305043d 0x225414e4283860a 0xbb62a2803a853b 0xa92182c3110651))) (q (q (w 0x35c18a40d981b2 0xb343d5831e854b 0x1c3c26a870c861f 0x3a188c6f50c06) (w 0x3a18ac17b08f2 0x12940ba431788ea 0x5d600784ab062a 0x7c322856d0d81)) (q (w 0x254c17c82df002a 0x38a0bac175062b 0x221443c829d0886 0xc5c42e899d03b6) (w 0xb340d5821b14a6 0x242c18a817508c2 0x129a0bac00f0a8a 0x1b040828645015a)))) (q (q (q (w 0x5fc0bc82dd0782 0x5400f87210e36 0x416007818702ea 0x1514430803305c1) (w 0xb9a019c175001e 0x19b410686c107ce 0x66c16e82f905fe 0x414019817b0356)) (q (w 0x5d400a801f001e 0x97c26b8a96820b 0x19b411484cf05a2 0x5d40bd819b05ba) (w 0x55c52c419b801e 0xfac360880b094e 0x66c43080330416 0x3c0c381050e0e))) (q (q (w 0x5400f87210e36 0xce00a85e702ea 0x5400f80710971 0xb72082c461030e) (w 0x540ce817b0aea 0x1184019800302ea 0x2c42394187801e 0x1b040078261009a)) (q (w 0x5e453f87d2801f 0x3c0ce884b02f6 0x4140c38015003e 0x3e019800302ea) (w 0x7e31180b90d4d 0x189438f8271111d 0x49c02381468067 0xb940a040478256))))) (q (q (q (q (w 0xce01986a8809b 0x4161de822b0a35 0x1a82093c2370431 0x9b43a0412b8796) (w 0x1b7a0a3c6b10dbe 0x1b74371861d1066 0x1d842a841758dae 0x9b407241798e82)) (q (w 0x61e0a382ee82f7 0x2920cdc2a90901 0xb0436740a581a2 0x5020cec2470c76) (w 0xdec0a64047808e 0x76e13c82f28357 0x86e22483c30899 0x105420e827704fd))) (q (q (w 0x98606486ae848f 0x9de14c800f0035 0xff213cc38d0dbd 0xe34364427f884e) (w 0x2640b6851a8533 0xd5c1fe844711ee 0xa7619683b90caa 0xdfc1af83031171)) (q (w 0xfbc190826085a3 0xe2c453426187e2 0x160216ec4850912 0x69c2b488d103a2) (w 0x8ca170c2f105de 0xa4402182338396 0x266413b42918526 0x226a172c4030812)))) (q (q (q (w 0x28fc353406380c6 0x1bb40fb801885cf 0xc5636f86750e4e 0x18f218bc1f909f9) (w 0x9c413e8639001e 0xca6211871e863f 0x121c244840708b9 0xf0e00289448783)) (q (w 0x160218fc31f0c21 0x99413488d30512 0x6f403487d68513 0xf2e06189de837b) (w 0xed61da842107f9 0x29221f3c3b90cb9 0xb1c47343eb858e 0x14c41648982882b))) (q (q (w 0x108602f8608883b 0x1c82211c4891301 0x110e360871b1452 0x117622d84110b71) (w 0xf62239ca9f0ca9 0xf6613a827b0a96 0x11d624184f30789 0x161c09b82b90c75)) (q (w 0x159415e823b0c7a 0x18cc32385f509e6 0x8ec19541378352 0x652195c56509fa) (w 0xcac27288c9046e 0x12fc45389f5026e 0x191c3b7854d0352 0x116c28f863f0c66)))))) (q (q (q (q (q (w 0x27e431c4137863e 0x18f4272831f801e 0x229c1ec831d0656 0x191c09b841708fe) (w 0x116c28f863f0c66 0xae418f863c826f 0x18cc323863b033a 0x207c327419d8aba)) (q (w 0x265c0c28092863f 0x27d43d485d50b92 0x4dc18f8409082e 0x191c29f845b08be) (w 0x193c28f855d0c7e 0x8e40ca40938c8a 0x153c4cb84c11192 0xb0a09bc4e50a3e))) (q (q (w 0xf6411d819d050e 0x16fc2dd85b1026e 0x168c1e284e509c6 0x147c31f86330c8e) (w 0x19143278411082e 0x11d42a641378126 0x147c3228093026e 0x179428c40938c9e)) (q (w 0x26c438f41378f8e 0x13120cac6a90c4a 0x1760a7814b00ba 0xbfa0cec8d709e9) (w 0x28cc23d41b18362 0x271a161c15905f6 0x1acc39f873903f6 0x182c02f860b001e)))) (q (q (q (w 0x1aca02fc69b0586 0x17c316800f0f1a 0x1ea202fc69b00e2 0x62c1e7835f0666) (w 0xe3427389350f6e 0x534262873f00e2 0x19e4038814f018a 0x3c359872b0dde)) (q (w 0x1c7434d805f0d96 0x11441c585be80bf 0x65c04e84850912 0x76e0f981da8587) (w 0xc7e22788b11269 0x2360a5808d087d 0x1bbc33c81f90749 0x17c370869b0e56))) (q (q (w 0x236084808c80bf 0x113202fc05f0e7d 0xfca195c5d910b6 0xe96244814f06fa) (w 0xcdc208823f0f31 0xbbc2a9854f039e 0x52c50d82ee847f 0x5460878150866f)) (q (w 0x1ea2081c1030c45 0x17a21fc45108a6 0x23f402f41b5836a 0x2d605a805e88a7) (w 0x1a4438c80630c09 0x246c0ca4063888a 0x11d600789b2832b 0x2f631580bd0d61))))) (q (q (q (q (w 0x3c19389270bf5 0x11e642e81b9002a 0x11e43588421110d 0x5643968015001e) (w 0x6c166847505f6 0x146c02f42cd801e 0xe8424585030843 0x11e63c8805e88eb)) (q (w 0x11ee3e1841f0f25 0xbc21e1c3c300bd 0xbc636486df0576 0xa42121c1d10485) (w 0x12060d3821304ca 0x17a1dcc3b900bd 0x1e1c02f44a58a32 0x12ae286805e894f))) (q (q (w 0x17a118c5010461 0x14dc02f44b98a62 0xefe1df805e897b 0x17a1dec3bd00bd) (w 0x89c02f44bf8a22 0x8be280822e844f 0x17a115c22b00bd 0x1fdc02f42298452)) (q (w 0x124628084908983 0x17a265c86900bd 0x1a6402f436d86da 0x135e29a805e899f) (w 0x17a26cc90300bd 0x14041fb44e991fe 0x13be46e805e87ef 0x17a279c51700bd)))) (q (q (q (w 0x145402f44f59332 0x13e6280898a89ef 0x17a27ec99f00bd 0x140445d45039292) (w 0x146028805e8a1b 0x17a287c82700bd 0x140443c4511939a 0x1456510805e8a27)) (q (w 0x17a28bc59700bd 0x1dcc02f45199402 0x141628085048a37 0x17a217c501085d) (w 0x14040204521901a 0xbf617e805e8083 0x17a189c5010625 0x7402f425b84b6))) (q (q (w 0xcb6196805e803b 0x263a291c68700bd 0xb2402f45258a02 0xb6016805e8593) (w 0x17a294c50110ed 0x1ebc02f420d841a 0xae015805e8a5b 0x17a10dc5010435)) (q (w 0xb9402f429d853a 0x826104805e85cb 0x17a082c10500bd 0xfac02f441d883a) (w 0x105620a805e87d7 0x17a09bc13700bd 0x203c02f452f8d2e 0xed61da805e8a63)))))))) (q (q (q (q (q (q (q (w 0x17a02ac50100a9 0x1404211447388e6 0x17e1f3805e8847 0x1b221aac5f906a9) (w 0x110c36b42bb8576 0x14061cb89a087cf 0x113c20184850d51 0x1aa43d386b08a67)) (q (w 0x1fe186807e8a6b 0x6a0d4c1a91475 0x354336430d910e 0xe0c25486dc8a6f) (w 0x1a240fb84ff06aa 0x14421aac5ff0722 0x1364229825b0136 0xe0e29a84f484b7))) (q (q (w 0x129419e83df117d 0x26404f84010a62 0x111c02783830cb2 0x14cc1dc86ad065a) (w 0x1edc2098890809f 0x1a1219ec487090a 0x13c29880b10882 0x1c44bd86a8809f)) (q (w 0x1abc35886850642 0x8ba1c1c04f0036 0xd2c43e422f8482 0x14b423889e08483) (w 0x140424343918306 0x1ca43db871687bf 0x13ec1cb81a88827 0x19bc2498561062e)))) (q (q (q (w 0x248c0fc87170dd6 0x60c0be893f0eee 0x104c39480150302 0x6a42bb87348353) (w 0x248c1548413089e 0x24fc25084a3002a 0x1ca40c0818302fa 0xa4c08086488353)) (q (w 0x1eac10982a905be 0xc3c36286ad0722 0x60c0c081a9001e 0x1f6c34142df82fa) (w 0x60c0c0817d05be 0xc5e42c81a8861f 0xd8412a82711215 0xde410583170c4e))) (q (q (w 0x1c2c3db84630c92 0x6a400786ad061e 0x6040be82df0d06 0x11da187c7290306) (w 0x20d218bc49f0806 0x19bc133854b112e 0x1a0c22e86ad0dd6 0xc740be81830302)) (q (w 0xc3c1c882df09f2 0x1ca41c681a9001e 0xc5c3988477082e 0x5f44cb872482fb) (w 0xe4418b873109f2 0x6a40078729061e 0x7ec4e4417d85be 0x5f60be87168303))))) (q (q (q (q (w 0x60e36487770d71 0x24220d4c5670e91 0x55409f415182a2 0x1c343b186c6827f) (w 0x150c11684a483f7 0x4f41f280e90152 0x1d8c350422d8286 0x173402342df8d4e)) (q (w 0x1f403d8371040e 0x46c0258059015a 0x52023c17d0232 0x11c08c811b00f2) (w 0x11e0be876d02aa 0x79c24181510e0d 0x1cc03880530372 0x113c2018445002a))) (q (q (w 0x1ef409f84250d16 0x1640aa813d0596 0xdba025c17d0eda 0xb6c005804b040e) (w 0x11c09e832305ae 0x3ac077876d00b2 0x3740aa80e10162 0x11e0be800f0006)) (q (w 0xc06e81550361 0x5f40e3404b801e 0x374025882900b3 0x55407c800f0006) (w 0x11c007800301ba 0xd5c45280788097 0x2b400a807300a6 0x55417b805703aa)))) (q (q (q (w 0x15e001817280a7 0xd22039c13912a1 0x50c234839d0676 0x12ec074805700e6) (w 0xbdc054800b0366 0x1e202bc17d02aa 0x2c40f381b90546 0x12ec00a807100ae)) (q (w 0xbdc0f680530016 0x11c0aa80e10162 0xc06e804b0152 0x2a22023c17d001e) (w 0x7ec4e3819102a2 0x2c4007895105be 0x4ec165801500e2 0x164519804b008e))) (q (q (w 0x3c00180dd008e 0x11c05883c6808f 0x12e0be8318808f 0x32029c17d0ed9) (w 0x5f4005400d82fa 0x1e0be80068017 0xdb202bc17d083d 0x5f4234405982fa)) (q (w 0x1e60be842880e7 0x23d203dc17d0ad5 0x5f43ef407d82fa 0xa60be80288153) (w 0x144206ec17d1345 0x5f44db40e982fa 0x3be0be811081d7 0x275a088c17d05f9)))))) (q (q (q (q (q (w 0x5f4164411982fa 0x4e60be8a528237 0x972079c17d01e5 0x5f420e413b82fa) (w 0x4fe0be825a827b 0x5643228101073d 0xec20a1c00f02ae 0xfd41e480910ece)) (q (w 0xf40368321109a 0x1182048c14f0296 0x5460bf80298052 0x12920aac25105e5) (w 0x45c0a041738bca 0x7342ce414180e6 0xc043a786e882fb 0x27b20bfc6ed0606))) (q (q (w 0x4340a641b1855e 0x7cc2c341c780ce 0x75c22341cd83de 0x87c1f841d58766) (w 0x274c01e812683cf 0x5fc41e888704b2 0x115c0bf83de824f 0x7ee0fe81ff058a)) (q (w 0x620c3c923030d 0x7a40af81550d56 0x5560bf844100e2 0x1a41f041e983f2) (w 0x63a034c17f00de 0x7ac0bf80390086 0x22c11c88d300d2 0x51c12b8253093a)))) (q (q (q (w 0x19d435881670e82 0xba40c381e90e4e 0x1ac0f1812680d3 0x1be064814f05e6) (w 0x5fc0a788d50295 0x61e16982a2824f 0x78e21c847f06fd 0x19c210fc35b0095)) (q (w 0x9460af8165135a 0x96e0e3818f087d 0x5fc24484850716 0x19d4038814f04bb) (w 0x1c3c35884030e4e 0x1a4a162c0150e36 0x215c222874302b2 0x100c387871b0912))) (q (q (w 0x47c09085ce8593 0x1b7c15d82ee85a7 0x27c04c825e85af 0x69c0098a1c813f) (w 0xb5c178820f0396 0x19d40a58293052a 0xaec32686c90e4e 0x9fc3a0401382fe)) (q (w 0x16040c6890d04de 0x31401f86ff07c2 0x18ac0a58a1d107a 0xa5c15b82b31116) (w 0x19d404382130526 0x28404c80fb0e4e 0x45c326811f0d92 0x5fc04f86b10e6e))))) (q (q (q (q (w 0x45e04c83c28143 0x45c107c83d0dfd 0x28404f86b101f6 0x1d041388178813f) (w 0xcf438d40a18c56 0xcbc05084790e86 0x129428e83e30096 0x3a4068809b0c56)) (q (w 0x111c22788190e4e 0x2860bf83bf013e 0x27c05e809507f5 0x2f635880a10dfe) (w 0x1760bf805d0729 0x18240a9803701f1 0x24bc03980a700ba 0x121c242814b080a))) (q (q (w 0x1b2422787270cea 0x1bfc38d80c900f2 0x27c40c84470142 0x1ac438d80bd077e) (w 0x27c06483fa80bb 0x284055871b0dfe 0x1294158855e8143 0xefc00782290dbe)) (q (w 0x17405040bd8e86 0x2f4364405d8d62 0x11e401d871a8143 0x111c22780050142) (w 0xefc02e8229013e 0x108426e82a680bb 0x113402e8005094e 0x176004809f077e)))) (q (q (q (w 0x2861f9837d0911 0x18ac05d814f0832 0x3ca05dc71b0dfe 0x5140a9804d08da) (w 0x1c418a81b10c9a 0x25c105809f002a 0x28c002800911ee 0x3c36f821d0d92)) (q (w 0x111c46c871a809b 0x193205ec09f0c12 0x3e60a980f39062 0x3c401b814101e5) (w 0x2447b809701f2 0x28c05e80c9000a 0x17411786b10d92 0x121201bc6ff009a))) (q (q (w 0x111c227871b0832 0x23ec01b80a3013e 0x28c002800911ee 0x1360348014806f) (w 0x1f9400288f701b9 0x27c05180091032 0x24a435840a3806e 0x28c01b86ff044a)) (q (w 0x4e4978012806f 0x1400488f711f5 0xa9c0dc82488147 0x1ac205ec09f01b2) (w 0x2f437f80c904be 0xdc00a84410162 0xc841858486817b 0x16640cf8199070e))))))) (q (q (q (q (q (q (w 0x1b405085830b0a 0x11040a5814f0216 0x9640d280a182fe 0x1c9c33a808704aa) (w 0x2f436482130e36 0x21e37f80c900ba 0x2ec043877d0d61 0xdc4d54087806e)) (q (w 0x1cc22340bb810e 0x193413887411276 0x18ac05c89d904aa 0x1f3a06ec6b10426) (w 0x37405280a7125e 0x2f4364809f0176 0x21c1dd803700ba 0x1763bc8484806f))) (q (q (w 0x1c3c23c88570e85 0xef438d8229006e 0x1401d84cf0806 0x206c37f40878e36) (w 0x21e28d862b010e 0x27e043820f0d61 0x19d4421817f04b5 0x1d040a5870f0e4e)) (q (w 0x21c35880370e36 0x3441fe40a5853e 0x2942018761014f 0x29a052c09f077a) (w 0x294445862b084e 0x21c358809f077a 0x27e0bf857e810f 0x160a000c17f0001)))) (q (q (q (w 0x5fc2c240a582fe 0x2ee0bf867e814f 0x119205ec17f1005 0x5fc3d440dd82fe) (w 0x3ce0bf85be81e3 0x15f207cc17f07c1 0x5fc1d4411782fe 0x5e60bf852a8283)) (q (w 0x23320ccc17f0b85 0x5fc2fb41b182fe 0x8760bf85f0841f 0x103207ec17f01f9) (w 0x5fc4fa422582fe 0x8be0bf89d48453 0xa12124c17f114d 0x5fc0c7425b82fe))) (q (q (w 0x5be0bf816e831f 0xa6a137c17f0989 0x5fc089427f82fe 0xa160bf88908227) (w 0x1c0210cc17f0431 0x5fc0d0429782fe 0x660bf80188343 0xf6a04ec17f0139)) (q (w 0x5fc1eb429b82fe 0x67e0bf819e8567 0xb72123c17f048d 0x5fc1e042b782fe) (w 0xb5e0bf83d88577 0x672161c17f0585 0x5fc11f419d82fe 0xb6e0bf843e847f))))) (q (q (q (q (w 0x172048c17f0121 0x212428a405d85aa 0x215c218874300ba 0xbfc1cc82fa80bb) (w 0x2504304417f87a2 0x10c43bc817f02b2 0xb5602e840309ae 0x14743a1819b05f1)) (q (w 0x1720cdc5590a2e 0x5fa0cdc19b0806 0x56a0bfc40309ae 0x5fc26b820505aa) (w 0x56e0cd805d0806 0x56c42c894b0129 0x4e43d688eb097e 0x15642ad81b3149a))) (q (q (w 0x100c26b817f05ea 0x256007819b00ba 0x1ac400a816704ad 0x21c43d89e88273) (w 0x173c2538099006e 0xb4c02882a6810f 0x1ecc154850e8133 0x27a409a874308b2)) (q (w 0x11c32680990e1e 0x10aa04cc0870012 0x2c40438009008e 0x21740eb847c8013) (w 0xb4c02884471032 0x2411580470772 0x3a2004c099010e 0x1de421d404785a6)))) (q (q (q (w 0x2164028c70f13d2 0x11c47d80878742 0x121204cc0090e36 0x1463bc8051068e) (w 0x82c00a816704b1 0x2e41fc864d10f6 0x1c3c35880990c56 0x2660078009008e)) (q (w 0x26408a80510e35 0x291a004c009008e 0xda4196804786e2 0x14c417860902b2) (w 0x100401084f500be 0x222c31540218772 0x3c358802100a3 0xc09283390012))) (q (q (w 0x8607d8009000a 0x1ac4010885900a1 0xff2010c0fb001e 0x35438d82c9010e) (w 0x2e409c40518012 0x1c3c04a874104e2 0x1c6c00786b10c56 0x113c14f405180a2)) (q (w 0xee427a84470806 0x26004802100a2 0x100c1dc8849088d 0x36c131402189ea) (w 0xd4c0544051844e 0xc14029884f0e86 0x474326888b0c56 0x100c38d802101f6)))))) (q (q (q (q (q (w 0x1fe402886b109ea 0x3fc2e740218772 0x8601b83b90042 0x14636f803b0099) (w 0x138426f84ab0aa9 0xd2c1a681790392 0x15141d087271042 0x17428b874308aa)) (q (w 0x25dc197833f00a2 0x2438d870f0b9e 0x841ff83fd077a 0x234c0c7844080a3) (w 0x23441bd8015138e 0x1d0c1a7845510d6 0x1c9c02e851703c6 0x1c6c38786df0cea))) (q (q (w 0x13401087370012 0xe84028802b0d62 0x1b7c1ff83fd0636 0x6ac04640098012) (w 0xb6c0e380f90212 0x4424484850716 0x2420186750e4e 0xae38d80210e1e)) (q (w 0x100c02e803b0589 0x1c6c010870f0012 0x2600a89330056 0x29a010c00f0bd1) (w 0xa340a6402b80d6 0x1aa451185fa809b 0x101406e40518d62 0x121c244830b080e)))) (q (q (q (w 0x21e1dc844680bb 0x97a046c105027d 0xb611384fd005a 0xe3c03b80611135) (w 0xc2c0cf40618e0a 0x30c1f6814100ef 0xc844608296812b 0x63c2c0409986ee)) (q (w 0x19d439386c90556 0x4161c6832a8187 0x1ac208ac10d014d 0xd7c243412586ce) (w 0x6209ac3870702 0x43c35c413983f2 0x3e416d413f8daa 0xdfc1c080170666))) (q (q (w 0x56e0e38109086e 0x3c2066c1170199 0x71c0c7825d0822 0xab40d18202822f) (w 0x16b424e87890556 0x5fe068853682f3 0x2b617b80ad0961 0x19320c7c91b04b1)) (q (w 0x13ca049c6510126 0xf0a0b6c16d02d6 0x5dc0b6419b81a2 0x17bc273862a82ef) (w 0x68e2ad878f0806 0x10ea0d5c4eb0995 0xd420d9c14b1152 0x6c20e3c09f0b8a))))) (q (q (q (q (w 0x4240a541d780da 0x80e0d3822283c7 0x50606083ed0281 0x11d2077c12101dd) (w 0x6442d782590416 0xf41b181e6840b 0x53c2428331002e 0x108c38383f30296)) (q (w 0x5e44486670e12 0x79e42683a50e31 0x19c0a68045126d 0xc2c1c584d30506) (w 0x21342428489018e 0x1da438342238642 0x98e175848084bb 0x662138c0c906d5))) (q (q (w 0x1edc1c683210616 0x2ae20480ab0e76 0x88a0ccc25109ce 0x66405587370e4e) (w 0x195c11140ab84a2 0x66606486ab0192 0x1de0a080770f6d 0x12220a0c19903cd)) (q (w 0x641aa4199872e 0x7de00a81f7062a 0x98e44f826301c9 0x1cea14fc0c90705) (w 0xe92162c67d0122 0x242162c2c50812 0x29c2eb429f853e 0x28b439742c9891a)))) (q (q (q (w 0x1a84421811685a7 0x1b040cb86c30d9a 0x65e3558232822f 0x806100839b0f09) (w 0x954208823903f5 0x139c08b849d05de 0x1a84366865b0d86 0x7ee360838d10d6)) (q (w 0xada119c3870649 0x9cc2c38239813a 0x227c4f542738466 0x6c4119819e85ab) (w 0x53c1d2814b00da 0x19c036829a85b7 0xacc0a781fd03fe 0x1b344b986c083fb))) (q (q (w 0xace0cf82b68537 0x20d209cc0710271 0xada16ec4970932 0x8cc42180f30822) (w 0xabc50587dc856f 0x3a413b42af8202 0x52c07d83fa85bf 0x57c0f2867485d7)) (q (w 0x53c0eb814a83cb 0x31405f80a683af 0x4e43a042f183ae 0x1b2217ac72f0cfa) (w 0xbee361865b0272 0xa34502826f11a5 0x21c13b428d829a 0x4040f0844885fb))))))))) (q (q (q (q (q (q (q (q (w 0x74413f41e181f6 0x210c1c684510746 0x1b3404084e7106a 0x1afc25a86c90d82) (w 0x157436686c90d8e 0x9fe17a801483a3 0x5401c848f07a9 0xbfe1d682f584fe)) (q (w 0x43c13787090b01 0x74617f81d08603 0xbfe20884170179 0xe34361808109ce) (w 0x1b1c13f855d0d92 0x2ae05582768103 0x42c08388d70199 0x11040388039051a))) (q (q (w 0x92c1768011002a 0xc0e1f487270cea 0x634417810b0185 0xcdc4868179055a) (w 0x1ac40a381250b5a 0x1cdc055830300d2 0x1eda034c6750e4e 0xb741c684e705fe)) (q (w 0x10c40d780688157 0x20604081d104fe 0xd2c1fa8149126d 0x11bc0a284490742) (w 0xc8407d81010c8a 0x1c5433581388187 0x6be38d801502f3 0x104414240818102)))) (q (q (q (w 0x115443588571086 0x90e121856483a3 0x153a030c0610c1d 0x1dbc208841705ae) (w 0x1b3c36384b50a3e 0x1b0c32d86cd0d92 0x1d240558742850b 0x28a400a42d78e7a)) (q (w 0xbd4218827f00d2 0x1a6040828505ae 0x1894105898704ed 0x9d413e8291044a) (w 0xbbc35481ff079e 0x17b42d6889f0b46 0x147c3b784b50562 0x1c6438d87210886))) (q (q (w 0x1b0433587150e3e 0x90a034c08100d2 0xbbc22f827504f6 0x206158889f1146) (w 0x1b8c36f80ab0dad 0xb8a112c0690dba 0x69435184af0636 0x92430e817113f2)) (q (w 0x105c20d82770452 0x153c2a684030812 0x117c22d82b9041e 0x197c1e285650f16) (w 0x83e28f86b90db2 0x4400a826f0071 0x3cc4fc86a305da 0x104420b84e501e2))))) (q (q (q (q (w 0x1b6432f820f057e 0x1dbc4cb84b50d72 0x89428f86dd0dbe 0x1a436b80690dc6) (w 0x1b3405583d480d3 0x1eda055c6c10d8e 0x1e220adc38d02b6 0xa2c0628301031a)) (q (w 0x16b419b81cf0556 0x43c333849d04da 0xed4182821e831b 0x1fbc13b80cf01e2) (w 0x6842048411082e 0xc008826f0e1e 0xb9c384866705da 0x43c388870d031a))) (q (q (w 0x2ae03480ab04ba 0x6840738a19010d 0x1b2436086cd0d86 0x242067c0690d8e) (w 0x1c7a0c6c6b50192 0x21c13b87410482 0x1d240f0864f08de 0x73e08080fb0e76)) (q (w 0x7862278853088d 0xcda107c1450c89 0x87e3d286a90192 0x51422787b70c99) (w 0x520a2c3b9010e 0xf4c2a88275051a 0xe841f7833101ba 0xd8c0a480c7088e)))) (q (q (q (w 0x25cc16983fb089e 0x51413b840910ca 0x33c0e781010862 0x37603480ab01f6) (w 0xee413b80c30e31 0x3ec080820f00d2 0x2ac07d80cf01ba 0x4dc024822c8187)) (q (w 0x34401d879702a6 0xee404380e90982 0x6a41c482e50c1e 0x1cf40d082010806) (w 0x242024c7430e66 0x1c8206ec9370292 0x73c06186510092 0x1a405580cf0202))) (q (q (w 0x36c176404981f6 0x32416f40ab81d2 0x1243e740c38162 0x1d04082871e8093) (w 0x100c227829c819f 0x1c7a09bc4e70f6e 0x1241588711016a 0xbba05ac0690d9a)) (q (w 0x29a0a2c6b51416 0x97417682b70022 0x1afc086810902a7 0x54a084c6c30cb6) (w 0x42c08386670e12 0x2d43e78109021e 0x151c11f41098092 0x21ac0e882330252)))))) (q (q (q (q (q (w 0x97408b81fb10ae 0x196c361826d093a 0x1b1c173817b0d7e 0x1afa094c2e702f6) (w 0x65a08bc65b022e 0x3940bd829504f6 0x19c08b82b105aa 0x5340a588cf0072)) (q (w 0x157408480b50252 0x100c0d940b58092 0x1b02084c45510ae 0xa6a08bc6cd0156) (w 0x3ec36380e703c2 0xb04170412984ee 0x112407c8113089e 0xd2c0228089018e))) (q (q (w 0x3ec21880dd0122 0x3ec08b812881bb 0x44e3e78069016a 0xe141ae8045038d) (w 0xd5c2e941179136 0x2ac46586248253 0x130406b80db0252 0x2ae07d811101d2)) (q (w 0xc840a480c7022d 0x1c7c39d867d058a 0x2ac13b81070862 0xb1438c40d78562) (w 0x202088c2510122 0x6fc24d87151452 0x85c43f81cb02e2 0x4052859f0b4e)))) (q (q (q (w 0x94408880c7013e 0xbbc13a889f034e 0x42c218824b0562 0x2ac06b8277020e) (w 0x12642b240018562 0x1a400040818936 0x60248113016a 0xcb41a589cf0029)) (q (w 0x100409180730636 0x2c407488fb1026 0x1692039c3b90296 0x30411b81cb0102) (w 0x52c1498295034e 0x1cc13b889f05de 0x92c08982b10002 0x605a804900d2))) (q (q (w 0x9540a7808f052d 0x196c2ae847d025a 0x20640ea80b10d42 0x1241dc80e9010e) (w 0x4ac03480b50862 0xbaa039c0fb0002 0x9dc06486c101ce 0x1a8405a8073011f)) (q (w 0x18ea039c14b0002 0xd4c427832d08da 0x186c20180530d82 0x1cc05880b90a62) (w 0x1a8405a804900d2 0x2d4350808f0002 0x3442e940738002 0x3ec10480e901aa))))) (q (q (q (q (w 0xabc0bd8a0b0b6e 0x23e15882ef009e 0x10c433e818d0e75 0xbbc1ac808f04ee) (w 0x12400080730562 0xfba04fc069016a 0x2ec1d082490662 0xfec2278149088e)) (q (w 0x87c3d0897310ca 0x42c04f817b0cae 0x23c13b808101f6 0x1cc15882ef06b2) (w 0x1a402480b50002 0x9d40458192811f 0x282c14982950296 0x69c040808f028a))) (q (q (w 0x1cc158889f05de 0x603480490002 0x4dc000813f0f9d 0x9dc00086df00d2) (w 0x1b5c371827910ca 0xd8c05e40018002 0x7fc17940498612 0x145c0d5805680d3)) (q (w 0x1a6134806880e7 0x52045c06d1449 0x130c00a408f85f6 0x4e400a409f811e) (w 0x1c3c33387090157 0x145c367409f813e 0xa64273886b0806 0x28aa05ac6bf0d92)))) (q (q (q (w 0x6c415940bd88de 0x1d0c16d8233018e 0x88a060c6750e4e 0x2dc0ce40d1833e) (w 0x7cc0f787270c56 0x1104502804d03f2 0x5415280710072 0x342026c08f0002)) (q (w 0x220c06381b10e4e 0x31e09a814f029a 0x344096838700b9 0xc8446087270026) (w 0xb7415d805c8027 0x4e1908013071a 0xac4119808101a1 0x1b403380a70026))) (q (q (w 0x4e19088c1018e 0x4c39180ab0e6d 0x23c026827704a2 0x139a026c09f0862) (w 0xa64190809100ee 0x94436186c70d92 0xd2c05e844880bb 0x53449c80fb0182)) (q (w 0x414364406d9106 0x11ac08d40778772 0x3ec06e84490d9e 0x24401c834b1382) (w 0x1b1c03b8277126e 0x1c421886c30cb6 0x176449980e880ef 0x1b413b409180e2))))))) (q (q (q (q (q (q (w 0x5403880770122 0x13604f804d0002 0xee425c805906e9 0x13602681ae80b3) (w 0x29c14183870575 0x23041fa80670132 0x221c41e808b080e 0x1a840a083210192)) (q (w 0x1b6361865b0d8e 0x17ac05084951159 0x75c08381a504ca 0x32441e82710f2a) (w 0x20416d40778426 0x1de06480770562 0x1aac32b80ab0d61 0x9ac25981a28123))) (q (q (w 0x594338890d095a 0xa24486409982be 0x7e4137872702ce 0x5404581550072) (w 0x134048808f0132 0x195c009408f8002 0x57c03b40138d5e 0x9dc036801304e2)) (q (w 0x10c40008545011e 0x9da009c04d013e 0x1abc32b804f053e 0x7c40b7406d8862) (w 0xf341d7407783ea 0x121a047c50b0a0e 0xffa024c3930092 0x24d418d862b084e)))) (q (q (q (w 0x6c42e38351139e 0x31405c8a05026a 0x24608580b10292 0x99c11e88ab019d) (w 0x24340dd81a7060e 0x6140c887d7138e 0x2442eb85cb011e 0x41c0a48a050362)) (q (w 0x9dc06284310216 0x5410984410192 0x271a048c0150072 0x52400f81590ffe) (w 0x1f2c0c082590c06 0x3c087877107aa 0xe4050c213002a 0x1dd2048c0150122))) (q (q (w 0x110203bc28f00ee 0x2ae01c80fb0186 0x12b453384b30f1d 0x94c180848d04ce) (w 0xa3c0dd81f50bae 0x7c3eb89c70362 0x1dc40a480c5146a 0x43c333800f0f96)) (q (w 0x9640358076817b 0x1f2c38480bd029e 0x43c085877107aa 0x5941644077801e) (w 0x2ac03b8038817b 0x24600a809100ef 0x7b402986950159 0x19140dc89c710be))))) (q (q (q (q (w 0x4040508a2f0292 0x604302814301f6 0x2c424887190e36 0x84c0c780b90c4a) (w 0x5448d827104ee 0x540488039001e 0x1eda03bc01500ee 0x3ec1738071063e)) (q (w 0x105c0cc4091802a 0x5404880388143 0x1dc354800f0d62 0xf242c84077801e) (w 0x5c411e8509075e 0x271c48681bb034e 0x12540c281910fae 0x2942eb85cb011e))) (q (q (w 0x3140a48a050362 0x41c085810f0426 0x23e00a89310192 0xbf2048c0bb01a1) (w 0x56c22786bf00ba 0x196c36184e70f6e 0x86202ec0fb0d92 0x1ac12c8257046e)) (q (w 0x70201ec03d0322 0x271c02181cb014a 0x2fc06281490fae 0x24d2035c0390087) (w 0x19e033814d008a 0x1b1c32d806b0029 0x24c400780770d42 0x52c01e814e80d7)))) (q (q (q (w 0xc8416e82d0807b 0x101c202838d0f6e 0x104402480f080ef 0xfd2024c0a10342) (w 0xf2c05e80cb040a 0x64419085af037a 0x122445a8a728143 0x2b653187d8814b)) (q (w 0x122000c06b0001 0x6a024c4b5056a 0x255a03bc13700ee 0x2ee2ad8559143e) (w 0x16603980590039 0xf2c0b080cb045d 0x1ce0c8877504b2 0x271c3ba803f02f9))) (q (q (w 0x23ca01fc65b0d8e 0x84c15680730ce2 0x1a43bb823b007e 0x1452039c1f91246) (w 0x2fe49182a9027a 0x100c04a80bb0035 0x64427387b704b2 0x1b5c36f82790426)) (q (w 0x1ae432f86d90dba 0x141a04ac24b00d6 0x163a060c49b092a 0x1d3401f85e10132) (w 0x13ec24c81d306ca 0x92c0d184b309fe 0x26611d81f90aba 0x1cc24b89710e45)))))) (q (q (q (q (q (w 0x1a43bb80990036 0x1514125890f1246 0x2ea039c0950aba 0x32c07c4099884e) (w 0x18ac04c801b0796 0x96414481bd04d6 0x1b240b38125121a 0x1cc33a87270e6e)) (q (w 0x1b72039c24b012a 0x25603586b90142 0x2fc15484eb0a05 0x2b439b40999246) (w 0x16400d80950132 0x92c03981b50916 0xfa039c001002a 0x7e4491806904ca))) (q (q (w 0x1b0c35c86c90306 0x4c360403f80d6 0x96a034c06b0d72 0x19c435845b05e2) (w 0x1b9413c82330f6e 0x19e36e86d70dbe 0x304039806b0cbe 0x1c8204ac0690426)) (q (w 0x30404a82630026 0x1a4109807300d6 0xf9c047803880d3 0x1a401f807300d6) (w 0x20f409b801a807f 0x1b04364805d016a 0x17601f824b0002 0x1ac32f86d900cd)))) (q (q (q (w 0x1dc273406780e6 0x10c4390873d0e86 0xac404081fc80d3 0x75c05e833480ef) (w 0x42c03b87370116 0x93c12681631416 0x69c13282910422 0xac404080e5113e)) (q (w 0x151404f824b00d2 0x19c01f800100e6 0x2ac04f400180ba 0xfc000805d00ce) (w 0x1b9413c8a108003 0x1354307403f8dae 0xc6c1ff405d8e7a 0x4c35440678806))) (q (q (w 0x4e000806b0d46 0x1ac351806d013d 0xffc13b40018002 0x220c05884030636) (w 0x1c422084e70316 0x1ac36f86d704f2 0x1ac026c04d002a 0x13400040138026)) (q (w 0x19b2000c06b0026 0x18439e401385da 0x1861438000809b 0x2034c44b0001) (w 0xb1c000406b8442 0x1ce0e2800080db 0x203bc1c90001 0x47c00040818242))))) (q (q (q (q (w 0x23e08e80008117 0x204ac2cb0001 0xa8400040998546 0x2861538000813f) (w 0x2055c2270001 0x70c00040ad8456 0x2ee4118000816b 0x203ac0750001)) (q (w 0x12dc00040bd914a 0x30e3f28000817f 0x2062c8850001 0x254c00040c790ba) (w 0x33e27780008197 0x2068c8090001 0x3fc00040d791be 0x39642c800081bb))) (q (q (w 0x2073c5710001 0x146400040e99376 0x3e652d800081e3 0x207fc5210001) (w 0x46400041018626 0x42e2828000820f 0x2087c7f10001 0x21ec00041118756)) (q (w 0x45e29480008227 0x208cc3eb0001 0x1ec4000411b882a 0x47e2978000823b) (w 0x2090c2cd0001 0x236c000412386e6 0x4a62918000824b 0x2095c4fd0001)))) (q (q (q (w 0x544000412d8d26 0xa60148000826f 0x1ba09ec7e10001 0x61c000406f80c2) (w 0x5061068000827f 0x2004c0090001 0x3bc000402d805a 0x10e03080428003)) (q (w 0x5b201ec0610079 0xee404684e908e6 0x136026872080c3 0x1ada009c0130ba5) (w 0x2364b386a710d6 0x7e0a788ed003d 0x3be1df817301e1 0x7ac0b383270865))) (q (q (w 0x15405140f180e2 0x28e08e81210462 0x29654381d90149 0x3c40398a7f0019) (w 0x294217400d8372 0x112403f8026814b 0x24c052821b07ba 0x27c08980310552)) (q (w 0x136c03b823102d2 0x28c0788a33040e 0x1cc07580150372 0x103c0d68194804f) (w 0x7a018c13d0036 0x34049803100e2 0x3ac0788a33004e 0x6e400a807309b6)))))))) (q (q (q (q (q (q (q (w 0x102c081400d8146 0x5c0a587bf01da 0x6c53f8a33137a 0x14d4242891e802f) (w 0x149422785590806 0x249200fc44d0892 0x9e2018535090a 0x15642ad852512ad)) (q (w 0x7c00b8713004e 0x3c453f8a3309b6 0x6e400a807301d6 0x79a006c00d0146) (w 0x6c51989bd081e 0x14050809b11f6 0x168c02e401f822e 0xdc06181dd089e))) (q (q (w 0x23b4188402780e2 0x7c0388093004e 0x15404d88fb0036 0x28403d82a9000a) (w 0x2f40858111022e 0x7e00680c7002a 0x260a013c1591489 0x9c00b80c307ee)) (q (w 0x1564263807c802f 0xc606183f70aae 0xe9c28e886304c1 0x1c401883110df2) (w 0x26c47d801b002e 0x141058055012e 0x42c08b80a100f6 0x6043074005817a)))) (q (q (q (w 0x7a00bc6b70e7a 0x1600a800d000a 0x532006c1f913f5 0x1c400fc14f0086) (w 0xde36e865f0063 0x7a400a80050d46 0x19d40184005802a 0x5439b86b10063)) (q (w 0x4e43514005800a 0xc6018873680ab 0x32a00fca05003d 0x7a02ec1b9059e) (w 0x3f404e407b80e2 0x192c445884f025e 0x55c0f686290e32 0x181c09182f902b2))) (q (q (w 0x19c439b873d064e 0x44060806d00f6 0x82c035816b00ba 0x49404f81b900ee) (w 0x1ae00a800500da 0x6e4018800d006d 0x1ac00a8005024a 0x13941238280801b)) (q (w 0x80c1e4821d09c6 0x12d42bc89970ede 0x1aac32b86b51326 0x91402e86b70ab2) (w 0x49404f81b90416 0x14d411a82e900da 0x1abc35880550d62 0x1400686570d56))))) (q (q (q (q (w 0x1600a86e7002a 0x195c35580550d61 0xc60ac812c801b 0xde0b081e50cbd) (w 0x1562ed806502e1 0x1761ab80770a25 0x35a032c08d0d51 0x2c4033406980d2)) (q (w 0xe3422084e70316 0x2640ef84f080cf 0x2ec040807700ba 0x1b7c03386d680bb) (w 0x1de033866c80d7 0x4ec03b847b0001 0x124403a80570a72 0x144a000c01501b2))) (q (q (w 0x1cc05f84ed01c6 0x1f606c80770052 0xc020c4350081 0x5406c800100fa) (w 0x12c488855a8003 0x1d603a815d00ae 0x1d438781150585 0x2c405980b701f6)) (q (w 0x1c6c315814f0072 0x4393867500e2 0x5400282a50922 0x15c1a981008003) (w 0x36c28682150aaa 0x1dc21681370052 0x15e00a80d900ba 0x36c28682150aad)))) (q (q (q (w 0x15c020842d026e 0x106002800101b2 0x9cc17782bd0471 0x4d451381db03de) (w 0x1c43a1871b0c56 0x1ac02087270cea 0x5400782a50002 0x7e45134001800a)) (q (w 0x54007806b0083 0x21202ec00500af 0xb641a08345060a 0x574408804b00b6) (w 0x12e001800f00d2 0x43405382c30199 0x1cc09f405b8112 0x4402d870f0096))) (q (q (w 0x7dc01d81ed01f6 0x1c6c0a780190072 0x1c9c33a80710dbe 0x14007824b00ba) (w 0x4600083e9002a 0x6446781cd056d 0x1c43a1871b0e82 0x1ac01b80570e4e)) (q (w 0x5400780010022 0x220c3694001800a 0x4636f80710dae 0x4d40a680450121) (w 0x1c6c37f87371272 0x44020872700e2 0x1400a800f006e 0xec36b40018002)))))) (q (q (q (q (q (w 0x1644d94005801e 0x37c07f40118002 0x4a40a080590052 0x5d2008c0110002) (w 0xd6400080090eee 0x278a00cc0150022 0x6c1ac81750eee 0x6600880150032)) (q (w 0xb2002c12b0009 0x400a81f90a4e 0x18ac47286fe8053 0x14014800900e2) (w 0x3fa002c001002a 0x400a84410162 0x4400280188053 0xfc0478086800b))) (q (q (w 0x1b5c3db844f0312 0x22008c0010012 0x4400a800103d2 0x1601489b3000a) (w 0x412008c0430211 0x6600a871900e2 0x48407384cd09ed 0xedc058803c805b)) (q (w 0x13c0168019097a 0x16400480150772 0x14000800f0242 0x24b43b78328805b) (w 0x12fc21e80330806 0x134428e80e90416 0xb400e80c5021e 0x484007800900b2)))) (q (q (q (w 0x24c2016c0050002 0x1ec31440338172 0x192019c0150066 0xb40078033009e) (w 0x3c4d98001000a 0xf400a4005800a 0x2d4068402d8002 0xde00085168067)) (q (w 0x37401cca1902fd 0xee42988009053a 0xee0008005084e 0xec01fc9290035) (w 0x2902006c015001a 0x97c08f814101a6 0x3400080050156 0x14c401c829c801b))) (q (q (w 0x41dc80dd000a 0x100418d87d88073 0x1840bb848b01aa 0x14c21283530152) (w 0x66c06e80190072 0x1400083b90012 0x6601f8015001a 0x1abc0fc89670261)) (q (w 0x1a8c35486b50d62 0x6600680150032 0x47c0a0812b0025 0x36000800d0032) (w 0xe4029846b1059 0x1400083b90012 0x113c01f80f48027 0xdc21380790356))))) (q (q (q (q (w 0x5200cc0050002 0xde000800900ce 0x2401b81790dad 0x19201bc0150002) (w 0x640068037007e 0xde02a89228033 0xe4c0cf810d0055 0x215c0a581e3029e)) (q (w 0x1b9436a80c910d6 0x1b6435186d70dbe 0x49c01b402b8cbe 0x1c8c338870d0e6e) (w 0x1bc016826904ca 0xde00a80010192 0x12201fc1e90029 0x1b5c37186dd0322))) (q (q (w 0x5400086d90d46 0xfe01f855d0032 0x1ac40a3806f0035 0x5400086df0012) (w 0x46008802c8083 0x1b54372802b0036 0x197c35186d70dba 0x443a4402b802a)) (q (w 0x1cec33e871f0e22 0x4600a8589002a 0x4400d8589006d 0x3ca008c02b002a) (w 0x1ddc4918393142a 0x215c43584170822 0x1aa435386b70d6a 0xac00886570d56)))) (q (q (q (w 0x64020803f002a 0x1c32006c029001a 0x32401e401180f6 0x32a00cc001002a) (w 0x7406284e10fe6 0x422280090026 0x1400680310242 0x20408c800a8027)) (q (w 0x2ba005c00d0002 0x12ec01a8027012a 0x20408c80330016 0x3c00080e102ee) (w 0x2e002800d02b2 0x6c01080190b65 0x119c422812301f2 0x340ac800f0076))) (q (q (w 0x11c4164019800a 0xe402f802f00a6 0x66c06e800902ee 0x56400980010772) (w 0x7600c8005001a 0x405680ef019d 0x3dc1a184c88043 0x140128023036e)) (q (w 0x20a011c00d001e 0x1c10380231426 0x340ac8003005e 0x840054003800a) (w 0x405e81190006 0x56407c4007801a 0xbda005c00d000a 0xc036811b0266))))))) (q (q (q (w 0x140ac80150002 0x249c32c4003801a 0x6c00a800b0006 0x204045800d001e) (w 0x4c00c801d000e 0x18e423180508007 0x13400d8063124e 0x3c00280e50076)) (q (w 0x540018013001a 0x14c2ec8818800f 0x41dc80090072 0x2e00a8071000a) (w 0x24a435887a109cd 0x2c00d8063000e 0xe006800f0006 0x211409180f9020d))) (q (q (w 0x14006815901ca 0x21ac38c40058006 0x2400b8011003e 0x19422280710002) (w 0x4c0018015000a 0x194186800d001e 0x5403880030026 0xd001e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h92 h95 h97 h103 h112 h117 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570162 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1202,(R (R Z2222 u111 111) u123 123),Z3907⟩,⟨Z403,Z1415,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4015⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1663 1) 34),Z2912,Z4121⟩,⟨(R u82 Z912 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3323,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1267,Z2253,Z3929⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4034⟩,⟨Z664,(R u39 Z1763 39),Z2968,(R Z4140 u112 112)⟩,⟨Z970,Z2064,Z3524,Z970⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2307,Z3950⟩,⟨(R u15 Z525 15),Z1516,Z2665,(R Z4056 u112 112)⟩,⟨Z720,(R u98 Z1836 98),Z3016,(R Z4163 u120 120)⟩,⟨(R Z1048 u53 53),(R Z2112 u97 97),Z3644,(R Z1048 u53 53)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2344,Z3988⟩,⟨(R Z564 u79 79),Z1545,Z2753,Z4076⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z3197,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1132,(R u98 Z2158 98),Z3813,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1231 u87 87) u120 120),Z2229,(R Z3914 u120 120)⟩,⟨(R u1 Z417 1),Z1452,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z4019 u87 87)⟩,⟨(R u15 Z631 15),(R u34 Z1719 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4125⟩,⟨Z922,(R u39 Z2014 39),Z3424,Z922⟩⟩,⟨⟨(R u65 Z128 65),Z1277,Z2265,(R Z3934 u115 115)⟩,⟨Z497,Z1500,Z2604,(R Z4041 u112 112)⟩,⟨(R Z668 u79 79),Z1781,Z2978,(R Z4146 u120 120)⟩,⟨(R u18 Z985 18),Z2077,Z3560,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3954⟩,⟨(R u15 Z531 15),Z1528,(R (R Z2694 u115 115) u120 120),(R Z4061 u120 120)⟩,⟨(R u15 Z735 15),Z1850,Z3087,Z4167⟩,⟨(R u117 Z1069 117),(R u34 Z2119 34),Z3697,(R u117 Z1069 117)⟩⟩,⟨⟨(R u39 Z316 39),Z1399,Z2362,Z3998⟩,⟨Z593,Z1606,(R Z2778 u53 53),(R Z4085 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2170,Z3848,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2235,Z3918⟩,⟨(R u1 Z424 1),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2538 u97 97) u115 115),(R (R Z4025 u87 87) u112 112)⟩,⟨Z637,(R u98 Z1737 98),Z2948,Z4131⟩,⟨Z935,(R u39 Z2021 39),Z3491,Z935⟩⟩,⟨⟨Z173,Z1285,Z2276,Z3939⟩,⟨Z512,Z1504,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4046 u120 120)⟩,⟨Z703,(R u34 Z1800 34),Z2992,Z4150⟩,⟨(R u82 Z1008 82),Z2089,Z3604,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1349,Z2330,Z3960⟩,⟨Z542,Z1533,(R u119 (R u117 Z2730 117) 119),Z4065⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z1877 u53 53),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3765,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1404,Z2374,(R Z4005 u115 115)⟩,⟨(R Z612 u92 92),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R Z2805 u120 120),Z4099⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1186,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3868,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1260,Z2241,Z3923⟩,⟨(R u65 Z443 65),Z1478,(R u34 (R u18 Z2560 18) 34),(R (R Z4030 u87 87) u120 120)⟩,⟨Z652,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2961 u123 123) u125 125),(R (R Z4135 u112 112) u115 115)⟩,⟨Z940,Z2029,Z3505,Z940⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1293 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3944⟩,⟨(R u15 Z518 15),Z1509,Z2654,Z4050⟩,⟨Z715,(R u34 Z1811 34),Z3003,(R Z4155 u115 115)⟩,⟨Z1023,Z2102,Z3635,Z1023⟩⟩,⟨⟨Z282,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2339,Z3984⟩,⟨Z554,Z1539,(R u119 (R u117 Z2739 117) 119),Z4071⟩,⟨Z820,(R (R Z1900 u97 97) u103 103),(R (R (R Z3120 u92 92) u123 123) u128 128),Z820⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3793,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1411,(R Z2378 u112 112),Z4011⟩,⟨(R Z617 u92 92),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4116⟩,⟨(R u82 Z906 82),Z1955,Z3317,(R u82 Z906 82)⟩,⟨Z1191,Z2211,(R Z3900 u87 87),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1205,Z2223,Z3908⟩,⟨Z404,Z1418,(R (R (R Z2457 u16 16) u47 47) u176 176),Z4016⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1666 1) 34),Z2932,Z4122⟩,⟨(R u82 Z914 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3325,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1268,Z2257,Z3930⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z4035⟩,⟨(R Z665 u79 79),(R u39 Z1764 39),Z2969,(R Z4141 u115 115)⟩,⟨(R u18 Z971 18),Z2065,Z3546,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),Z2311,Z3951⟩,⟨Z528,Z1521,Z2671,Z4057⟩,⟨Z721,(R u98 Z1839 98),Z3017,(R Z4164 u120 120)⟩,⟨Z1057,(R Z2114 u97 97),Z3661,Z1057⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1393 u95 95) u123 123),Z2345,Z3995⟩,⟨Z565,Z1546,Z2767,Z4077⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1135,(R u98 Z2160 98),Z3816,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,Z2230,Z3915⟩,⟨(R u1 Z420 1),Z1453,Z2488,(R Z4020 u87 87)⟩,⟨(R u15 Z632 15),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4126⟩,⟨Z924,(R u39 Z2016 39),Z3445,Z924⟩⟩,⟨⟨(R u65 Z129 65),Z1280,Z2269,(R Z3936 u120 120)⟩,⟨Z498,Z1501,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4042⟩,⟨(R Z670 u79 79),(R (R (R Z1795 u97 97) u103 103) u115 115),Z2989,Z4147⟩,⟨(R u82 Z997 82),Z2080,Z3582,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1341,(R Z2327 u125 125),(R Z3955 u115 115)⟩,⟨Z532,Z1529,(R (R Z2696 u115 115) u120 120),Z4062⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1852,Z3091,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3706,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1400,Z2363,(R Z3999 u112 112)⟩,⟨Z595,Z1617,(R u117 Z2787 117),Z4088⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),Z3222,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2174,Z3849,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,Z2236,Z3920⟩,⟨(R u1 Z426 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2541,(R Z4026 u87 87)⟩,⟨Z643,(R u98 Z1739 98),Z2958,Z4132⟩,⟨Z936,Z2025,Z3493,Z936⟩⟩,⟨⟨Z175,Z1286,Z2281,Z3941⟩,⟨(R u15 Z513 15),Z1506,Z2647,Z4047⟩,⟨Z707,(R u34 Z1801 34),Z2994,Z4151⟩,⟨(R u82 Z1009 82),Z2091,Z3613,(R u82 Z1009 82)⟩⟩,⟨⟨Z244,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2331,(R Z3981 u87 87)⟩,⟨Z546,Z1535,(R u117 Z2732 117),Z4068⟩,⟨Z814,(R u117 Z1886 117),(R (R (R Z3096 u59 59) u64 64) u188 188),Z814⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3771,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1406,Z2375,(R Z4006 u115 115)⟩,⟨(R Z614 u92 92),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2871,Z4101⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),(R (R Z3226 u125 125) u128 128),(R u82 Z901 82)⟩,⟨Z1187,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3895,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,Z2242,Z3924⟩,⟨(R u65 Z446 65),Z1479,(R u34 (R u18 Z2561 18) 34),(R Z4031 u87 87)⟩,⟨Z653,Z1746,(R (R Z2964 u123 123) u125 125),(R (R Z4137 u112 112) u120 120)⟩,⟨Z951,Z2031,Z3506,Z951⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3945⟩,⟨(R u15 Z519 15),Z1510,Z2655,Z4051⟩,⟨Z716,(R u34 Z1813 34),Z3004,(R Z4156 u115 115)⟩,⟨Z1025,Z2103,Z3637,Z1025⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1388 u92 92) u95 95),Z2341,Z3985⟩,⟨Z558,Z1540,(R u119 (R u117 Z2742 117) 119),Z4072⟩,⟨(R (R Z825 u79 79) u112 112),Z1905,(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3799,(R u82 Z1115 82)⟩⟩,⟨⟨Z400,Z1412,(R Z2379 u112 112),Z4012⟩,⟨Z618,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4117⟩,⟨(R u82 Z907 82),(R u39 Z1962 39),Z3318,(R u82 Z907 82)⟩,⟨Z1192,(R (R Z2217 u111 111) u123 123),Z3901,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1222,Z2224,(R Z3909 u112 112)⟩,⟨Z405,Z1420,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z4017 u87 87)⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4123⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3327,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1273,Z2258,(R Z3931 u112 112)⟩,⟨Z455,(R Z1498 u125 125),Z2597,Z4039⟩,⟨(R Z666 u79 79),(R u39 Z1765 39),Z2972,(R Z4142 u115 115)⟩,⟨(R u18 Z972 18),Z2067,Z3553,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),(R Z3952 u112 112)⟩,⟨(R u15 Z529 15),Z1525,Z2673,Z4058⟩,⟨Z722,(R u98 Z1840 98),Z3071,Z4165⟩,⟨(R u117 Z1058 117),(R Z2115 u97 97),Z3665,(R u117 Z1058 117)⟩⟩,⟨⟨(R u15 Z314 15),Z1395,Z2354,Z3996⟩,⟨Z574,Z1548,Z2768,Z4078⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3823,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1236,Z2231,Z3916⟩,⟨(R u1 Z421 1),Z1455,(R Z2511 u53 53),(R Z4023 u87 87)⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),Z2946,(R Z4127 u115 115)⟩,⟨Z926,(R u39 Z2019 39),Z3488,Z926⟩⟩,⟨⟨(R u65 Z130 65),Z1282,(R Z2271 u112 112),Z3937⟩,⟨(R Z509 u66 66),Z1502,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4043⟩,⟨Z671,(R (R (R Z1798 u97 97) u103 103) u115 115),Z2990,Z4148⟩,⟨(R u82 Z999 82),Z2083,Z3585,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1343,(R (R Z2328 u111 111) u125 125),(R Z3957 u120 120)⟩,⟨Z536,Z1530,(R u119 (R u117 Z2727 117) 119),Z4063⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1854 39),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3745,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1401,Z2364,(R Z4000 u112 112)⟩,⟨Z598,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u117 Z2788 117),(R Z4095 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z3223,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2179,Z3854,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1251,Z2239,Z3921⟩,⟨(R u65 Z434 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),(R Z4027 u87 87)⟩,⟨Z650,(R u98 Z1740 98),(R (R Z2959 u123 123) u125 125),(R Z4133 u112 112)⟩,⟨Z937,Z2026,Z3495,Z937⟩⟩,⟨⟨Z184,Z1288,Z2283,Z3942⟩,⟨Z515,Z1507,Z2652,Z4048⟩,⟨Z710,(R u34 Z1802 34),Z2995,Z4152⟩,⟨(R u82 Z1012 82),Z2093,Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2332,(R Z3982 u87 87)⟩,⟨Z547,Z1536,(R u117 Z2736 117),Z4069⟩,⟨Z815,(R u117 Z1888 117),(R (R Z3118 u123 123) u128 128),Z815⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3773,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1407,(R Z2376 u112 112),(R Z4009 u120 120)⟩,⟨(R Z615 u92 92),Z1646,Z2872,Z4114⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),(R u82 Z902 82)⟩,⟨Z1189,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3896,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1264,Z2243,Z3925⟩,⟨(R u65 Z447 65),Z1481,(R u98 (R u82 Z2577 82) 98),(R Z4032 u87 87)⟩,⟨Z654,(R u39 Z1751 39),Z2965,(R Z4138 u112 112)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3517,(R (R Z966 u87 87) u115 115)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3946⟩,⟨Z522,Z1513,Z2656,Z4054⟩,⟨Z718,(R u98 Z1827 98),Z3013,(R Z4157 u115 115)⟩,⟨Z1037,Z2106,Z3639,Z1037⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2342,Z3986⟩,⟨(R Z559 u79 79),Z1541,(R u117 Z2745 117),(R Z4073 u115 115)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1906 34),Z3177,(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1119 82),(R u98 Z2154 98),Z3800,(R u82 Z1119 82)⟩⟩,⟨⟨Z401,Z1413,(R Z2381 u112 112),Z4013⟩,⟨(R u15 Z619 15),(R (R Z1656 u95 95) u128 128),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4118 u115 115)⟩,⟨(R u82 Z909 82),(R u39 Z1965 39),Z3319,(R u82 Z909 82)⟩,⟨Z1197,(R (R Z2219 u111 111) u123 123),Z3902,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1225,Z2228,(R Z3912 u115 115)⟩,⟨Z406,Z1447,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R Z4018 u87 87)⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4124 u112 112)⟩,⟨Z917,(R u39 Z2013 39),Z3328,Z917⟩⟩,⟨⟨(R u65 Z127 65),Z1274,Z2259,Z3933⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),Z2598,Z4040⟩,⟨(R Z667 u79 79),Z1770,Z2977,(R Z4145 u120 120)⟩,⟨(R u18 Z981 18),Z2076,Z3559,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3953⟩,⟨(R u15 Z530 15),Z1527,Z2693,(R Z4059 u115 115)⟩,⟨Z723,(R u98 Z1841 98),Z3085,Z4166⟩,⟨(R u117 Z1059 117),Z2117,Z3670,(R u117 Z1059 117)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1398,Z2361,Z3997⟩,⟨Z575,Z1551,(R Z2776 u53 53),Z4081⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3847,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1242,Z2233,Z3917⟩,⟨(R u1 Z423 1),Z1464,(R Z2513 u53 53),(R Z4024 u87 87)⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),Z2947,(R Z4129 u120 120)⟩,⟨Z934,(R u39 Z2020 39),Z3489,Z934⟩⟩,⟨⟨Z172,Z1283,(R Z2275 u112 112),Z3938⟩,⟨(R Z510 u66 66),Z1503,(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z4044 u115 115)⟩,⟨Z701,Z1799,Z2991,Z4149⟩,⟨(R u82 Z1000 82),Z2086,Z3602,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,Z2329,Z3959⟩,⟨Z541,Z1532,(R u119 (R u117 Z2729 117) 119),Z4064⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1867 39),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1087 18),(R u34 Z2128 34),Z3756,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 Z319 39),Z1403,Z2365,Z4002⟩,⟨Z600,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u117 Z2789 117),Z4097⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),(R u18 Z890 18)⟩,⟨Z1184,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3866,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1259,Z2240,(R Z3922 u87 87)⟩,⟨(R u65 Z440 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),(R (R Z4028 u87 87) u115 115)⟩,⟨Z651,(R u98 Z1742 98),(R (R Z2960 u123 123) u125 125),(R Z4134 u112 112)⟩,⟨Z938,Z2028,Z3496,Z938⟩⟩,⟨⟨Z185,(R u18 Z1290 18),Z2285,(R Z3943 u87 87)⟩,⟨(R u15 Z517 15),Z1508,Z2653,Z4049⟩,⟨Z714,(R u34 Z1810 34),Z2997,(R (R Z4154 u115 115) u120 120)⟩,⟨(R Z1021 u92 92),Z2096,Z3633,(R Z1021 u92 92)⟩⟩,⟨⟨Z281,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2333,Z3983⟩,⟨Z548,Z1538,(R u119 (R u117 Z2738 117) 119),(R Z4070 u112 112)⟩,⟨Z817,(R u117 Z1898 117),(R (R (R Z3119 u92 92) u123 123) u128 128),Z817⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3774,(R u82 Z1113 82)⟩⟩,⟨⟨Z353,Z1410,(R Z2377 u112 112),(R Z4010 u120 120)⟩,⟨(R Z616 u92 92),(R (R Z1653 u92 92) u95 95),Z2878,(R Z4115 u112 112)⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),(R Z3228 u125 125),(R u82 Z903 82)⟩,⟨Z1190,Z2200,Z3899,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,Z2252,Z3926⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),(R Z4033 u87 87)⟩,⟨Z663,(R u39 Z1752 39),Z2966,(R Z4139 u112 112)⟩,⟨(R (R Z969 u87 87) u115 115),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3521,(R (R Z969 u87 87) u115 115)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3947⟩,⟨(R u15 Z524 15),Z1515,Z2664,Z4055⟩,⟨Z719,(R u98 Z1828 98),Z3015,(R Z4162 u120 120)⟩,⟨(R Z1046 u53 53),Z2109,Z3641,(R Z1046 u53 53)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2343,Z3987⟩,⟨(R Z560 u79 79),Z1542,(R (R u117 Z2751 117) u125 125),(R Z4075 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z3194,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3810,(R u82 Z1120 82)⟩⟩,⟨⟨Z402,Z1414,Z2446,Z4014⟩,⟨(R u15 Z620 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4120 u120 120)⟩,⟨(R u82 Z910 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3321,(R u82 Z910 82)⟩,⟨Z1200,(R (R Z2221 u111 111) u123 123),Z3903,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
