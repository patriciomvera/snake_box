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
private def s2570162 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12953510041) (lf 57731273482279) (lf 15369683030)) (node (lf 3422773267) (lf 106115489988768) (lf 136905641320629) (lf 3422773267)) (node (lf 8117414157133615939732) (lf 7584096337) (lf 3260771) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 66526963769369) (lf 1335392) (lf 12684992653))) (node (node (lf 10134610055) (lf 33539064487963) (lf 1941731) (lf 917600)) (node (lf 1677910023) (lf 6912925767) (lf 136905574121688) (lf 1677910023)) (node (lf 811043) (lf 102157552558725185994768402) (lf 105562780467216) (lf 811043)) (node (lf 62126769446959) (lf 121510733439179) (lf 827438) (lf 62126769446959))) (node (node (lf 11476770955) (lf 35738222026805) (lf 16980484301) (lf 16241279088)) (node (lf 118209782161559) (lf 6107537483) (lf 3195139) (lf 118209782161559)) (node (lf 56628540153895) (lf 6241853525) (lf 119856968712216) (lf 56628540153895)) (node (lf 102816619602099) (lf 105181121517887267174711324) (lf 136351656640566) (lf 102816619602099))) (node (node (lf 122891) (lf 103916399665309) (lf 134706483585203) (lf 122891)) (node (lf 102814874558611) (lf 15906480331) (lf 3211569) (lf 102814874558611)) (node (lf 32438747488267) (lf 47834259308566) (lf 10469810204) (lf 32438747488267)) (node (lf 12148170901) (lf 6510313560) (lf 12885688384) (lf 12148170901)))) (node (node (node (lf 1204363) (lf 16711606425) (lf 57181517430822) (lf 136353804124246)) (node (lf 10403111059) (lf 811075) (lf 139104933028021) (lf 10403111059)) (node (lf 213014) (lf 53331750395921) (lf 3244397) (lf 213014)) (node (lf 26941189349391) (lf 136903762043081) (lf 16241279011) (lf 26941189349391))) (node (node (lf 13355901063) (lf 32989308665882) (lf 15906660523) (lf 1876070)) (node (lf 3691175955) (lf 1646665) (lf 68727262249052) (lf 3691175955)) (node (lf 1859747) (lf 133605361361107) (lf 9664593936) (lf 1859747)) (node (lf 62126769446929) (lf 120960977551514) (lf 16241279022) (lf 62126769446929))) (node (node (lf 13624369291) (lf 33539064504349) (lf 62129655578704) (lf 138555109113976)) (node (lf 963853893275631750) (lf 13758980235) (lf 3350935) (lf 963853893275631750)) (node (lf 56628540137479) (lf 14832804051) (lf 10201464856) (lf 56628540137479)) (node (lf 102816619585683) (lf 121510733389981) (lf 119859250413626) (lf 102816619585683))) (node (node (lf 3154239495) (lf 139101174472885) (lf 134156727763122) (lf 3154239495)) (node (lf 120409073885339) (lf 14832738445) (lf 3178821) (lf 120409073885339)) (node (lf 11611234443) (lf 118211594469526) (lf 138548935098396) (lf 11611234443)) (node (lf 16443220149) (lf 13060754226330580041762) (lf 12885819456) (lf 16443220149)))) (node (node (node (lf 1105927) (lf 12953395353) (lf 62129454243913) (lf 15369715802)) (node (lf 14161240211) (lf 1745097) (lf 9298276040562678857908) (lf 14161240211)) (node (lf 88521223381137) (lf 14027423944) (lf 3309941) (lf 88521223381137)) (node (lf 26391433494542) (lf 136903761928345) (lf 16912769148) (lf 26391433494542))) (node (node (lf 110511187435657) (lf 103916399648923) (lf 1663147) (lf 16242221170)) (node (lf 5838659591) (lf 7047159881) (lf 139104127525053) (lf 5838659591)) (node (lf 1417385) (lf 133605092909203) (lf 85772107743256) (lf 1417385)) (node (lf 105564995944616) (lf 53332555817045) (lf 105565330604086) (lf 105564995944616))) (node (node (lf 112711552966797) (lf 68723570860061) (lf 1990771) (lf 112711552966797)) (node (lf 6107144219) (lf 5436448843) (lf 3195173) (lf 6107144219)) (node (lf 1384489) (lf 16443482325) (lf 10469269532) (lf 1384489)) (node (lf 6863008549520194945170) (lf 1135028616763703500) (lf 12483084346) (lf 6863008549520194945170))) (node (node (lf 7674566190327676371080) (lf 139100905971869) (lf 66528306159701) (lf 7674566190327676371080)) (node (lf 981870491076804746) (lf 5369315342) (lf 3162443) (lf 981870491076804746)) (node (lf 4094042157) (lf 66526963769431) (lf 12215148598) (lf 4094042157)) (node (lf 3691298838) (lf 860261) (lf 14362001475) (lf 3691298838)))) (node (node (node (lf 2617434119) (lf 1116992775226982552) (lf 66528037642313) (lf 138553095848026)) (node (lf 99516339658901) (lf 1876181) (lf 8121122920) (lf 99516339658901)) (node (lf 105563922071704) (lf 63228026216531) (lf 3219847) (lf 105563922071704)) (node (lf 62125695688749) (lf 50583642456138) (lf 548910) (lf 62125695688749))) (node (node (lf 2885804043) (lf 103366643761306) (lf 68727060930637) (lf 917606)) (node (lf 100615582834835) (lf 14564335817) (lf 139104060407996) (lf 100615582834835)) (node (lf 1876149) (lf 1089990970819895442) (lf 102264782405656) (lf 1876149)) (node (lf 32439284424723) (lf 68725718605853) (lf 15369420854) (lf 32439284424723))) (node (node (lf 3154255887) (lf 106115557187765) (lf 63779392602162) (lf 3154255887)) (node (lf 6107127819) (lf 7315529805) (lf 3211559) (lf 6107127819)) (node (lf 1384585) (lf 48934106488855) (lf 10469531676) (lf 1384585)) (node (lf 4094074931) (lf 1135028616360984732) (lf 138550948364346) (lf 4094074931))) (node (node (lf 1204243) (lf 532540) (lf 112434528969722038816768052) (lf 1204243)) (node (lf 121506572230797) (lf 6510223437) (lf 3342675) (lf 121506572230797)) (node (lf 12684992683) (lf 53332287332377) (lf 14362001443) (lf 12684992683)) (node (lf 12953510069) (lf 1908965) (lf 16643981379) (lf 12953510069))))) (node (node (node (node (lf 1138823) (lf 16711688375) (lf 57731273252903) (lf 14362132566)) (node (lf 5570256915) (lf 581699) (lf 139104664576213) (lf 5570256915)) (node (lf 8117414157133615939724) (lf 6510223377) (lf 3309923) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 66526426767385) (lf 835619) (lf 15906349229))) (node (node (lf 11208351879) (lf 33539064422427) (lf 1941707) (lf 16241279072)) (node (lf 3691192343) (lf 6912794631) (lf 2072701) (lf 3691192343)) (node (lf 1368227) (lf 102158438020455122562727954) (lf 117657408552976) (lf 1368227)) (node (lf 62125695688721) (lf 121510733439131) (lf 1876014) (lf 62125695688721))) (node (node (lf 13624254603) (lf 35738222026797) (lf 16980484269) (lf 16643981424)) (node (lf 118209782145171) (lf 6107521035) (lf 3227907) (lf 118209782145171)) (node (lf 30239724199943) (lf 7852466261) (lf 10201333784) (lf 30239724199943)) (node (lf 100617462112403) (lf 139103053766869) (lf 138550679928886) (lf 100617462112403))) (node (node (lf 3154239499) (lf 139100906021045) (lf 133605898215603) (lf 3154239499)) (node (lf 120407060603027) (lf 13758980237) (lf 3309875) (lf 120407060603027)) (node (lf 10994520700901422022666) (lf 118761685926086) (lf 15369207836) (lf 10994520700901422022666)) (node (lf 16443154611) (lf 6510313552) (lf 12885729344) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 12953493657) (lf 56631426072614) (lf 138552827412566)) (node (lf 12013723795) (lf 630857) (lf 9298276040563618513076) (lf 12013723795)) (node (lf 213006) (lf 62128917192777) (lf 3309933) (lf 213006)) (node (lf 26941189316623) (lf 119311441666201) (lf 16241680498) (lf 26941189316623))) (node (node (lf 13356032135) (lf 32989308600346) (lf 15906463915) (lf 917605)) (node (lf 5838659603) (lf 5436416071) (lf 68727262117948) (lf 5838659603)) (node (lf 10773348927599370633250) (lf 120410819158163) (lf 133050571571216) (lf 10773348927599370633250)) (node (lf 91882494582086001678942224) (lf 990912328639266970) (lf 16643981358) (lf 91882494582086001678942224))) (node (node (lf 95118293049483) (lf 68723570860085) (lf 62129655578672) (lf 95118293049483)) (node (lf 1253401) (lf 14698504331) (lf 3211543) (lf 1253401)) (node (lf 88858040197222780681601030) (lf 16443416787) (lf 133051108442136) (lf 88858040197222780681601030)) (node (lf 133603213631667) (lf 139103053766813) (lf 12483035194) (lf 133603213631667))) (node (node (lf 385039) (lf 106115557073053) (lf 133605831098546) (lf 385039)) (node (lf 120409073868947) (lf 5436432399) (lf 3227973) (lf 120409073868947)) (node (lf 12550758539) (lf 1777753) (lf 376867) (lf 12550758539)) (node (lf 1499191) (lf 13060808269526108487714) (lf 133053792796736) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 16711688361) (lf 62129454243881) (lf 14630568026)) (node (lf 14161436819) (lf 1876169) (lf 2039929) (lf 14161436819)) (node (lf 106113677893785) (lf 1728595) (lf 3342709) (lf 106113677893785)) (node (lf 25841342136334) (lf 1117012018828214424) (lf 12214255662) (lf 25841342136334))) (node (node (lf 900812294652502150) (lf 103916399583387) (lf 15235375275) (lf 16643981413)) (node (lf 5838921751) (lf 14564270279) (lf 139104597410012) (lf 5838921751)) (node (lf 1876137) (lf 133605361344659) (lf 10939990040) (lf 1876137)) (node (lf 1466419) (lf 53332555817037) (lf 117659958689846) (lf 1466419))) (node (node (lf 918828892453707914) (lf 68723839311925) (lf 63228563054643) (lf 918828892453707914)) (node (lf 3959644179) (lf 6241755211) (lf 3260709) (lf 3959644179)) (node (lf 3288670247) (lf 14832803989) (lf 10469359644) (lf 3288670247)) (node (lf 8929061901273753084066) (lf 995415378645057692) (lf 12483166266) (lf 8929061901273753084066))) (node (node (lf 7674638247921714299016) (lf 139100905906333) (lf 66528306159669) (lf 7674638247921714299016)) (node (lf 981886983751221386) (lf 5369282574) (lf 3244363) (lf 981886983751221386)) (node (lf 7315267629) (lf 53332287348761) (lf 12482723875) (lf 7315267629)) (node (lf 30239925518358) (lf 893029) (lf 786499) (lf 30239925518358)))) (node (node (node (lf 4764917767) (lf 1116998272785121432) (lf 66528037642281) (lf 827488)) (node (lf 954862087250813074) (lf 125358554317000) (lf 8121122904) (lf 954862087250813074)) (node (lf 319523) (lf 50033618214931) (lf 83572547584016) (lf 319523)) (node (lf 35737416622121) (lf 50583642456090) (lf 14362001454) (lf 35737416622121))) (node (node (lf 5033287691) (lf 846779546229620890) (lf 68727060930605) (lf 16241279078)) (node (lf 118207768879251) (lf 15638143177) (lf 1139544861982818492) (lf 118207768879251)) (node (lf 1026919682631073954) (lf 1744981) (lf 105563317338136) (lf 1026919682631073954)) (node (lf 63225878470707) (lf 68725987057749) (lf 12214648886) (lf 63225878470707))) (node (node (lf 139279) (lf 106115557187757) (lf 63228495937586) (lf 139279)) (node (lf 6107389979) (lf 7315628109) (lf 3309863) (lf 6107389979)) (node (lf 1908905) (lf 48384350765126) (lf 117658213859356) (lf 1908905)) (node (lf 7852236853) (lf 53332555800657) (lf 12885450816) (lf 7852236853))) (node (node (lf 1812127763) (lf 4362567728) (lf 112434676543674628493180980) (lf 1812127763)) (node (lf 121508719730843) (lf 7583965261) (lf 3244381) (lf 121508719730843)) (node (lf 11611234445) (lf 66526426865689) (lf 14362632278) (lf 11611234445)) (node (lf 12282405017) (lf 1941733) (lf 119861129461846) (lf 12282405017))))) (node (node (node (node (lf 1204359) (lf 12282306713) (lf 57181517660230) (lf 14362214486)) (node (lf 5570453523) (lf 614467) (lf 139104664576181) (lf 5570453523)) (node (lf 8117414155484147122316) (lf 7583965201) (lf 3342691) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 136903762043093) (lf 917539) (lf 15906218125))) (node (node (lf 13355835527) (lf 32439015923739) (lf 1941675) (lf 16643981408)) (node (lf 5838675991) (lf 118210990497927) (lf 68727329366109) (lf 5838675991)) (node (lf 1400995) (lf 120410953392339) (lf 9664462864) (lf 1400995)) (node (lf 62126769446957) (lf 120960977617098) (lf 835630) (lf 62126769446957))) (node (node (lf 11476787339) (lf 35738222026781) (lf 15906480301) (lf 16912449648)) (node (lf 118209782145159) (lf 12175256454401242972170) (lf 3293443) (lf 118209782145159)) (node (lf 56628540203047) (lf 7852499029) (lf 15369175064) (lf 56628540203047)) (node (lf 133602945179827) (lf 121510733455517) (lf 105565599039546) (lf 133602945179827))) (node (node (lf 3154239495) (lf 139100906021037) (lf 134156727894226) (lf 3154239495)) (node (lf 102814874558603) (lf 14832771277) (lf 3277117) (lf 102814874558603)) (node (lf 102815948431499) (lf 118761685926038) (lf 10469900316) (lf 102815948431499)) (node (lf 1548469) (lf 6510280784) (lf 15369502784) (lf 1548469)))) (node (node (node (lf 1335443) (lf 16711688373) (lf 1908841) (lf 14630518874)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 14161207443)) (node (lf 180238) (lf 53331750363153) (lf 3285391) (lf 180238)) (node (lf 26391433527334) (lf 136903762043033) (lf 16643981347) (lf 26391433527334))) (node (node (lf 84122371432583) (lf 32438948806682) (lf 1859787) (lf 1876080)) (node (lf 47832446984211) (lf 5973286983) (lf 68726725247036) (lf 47832446984211)) (node (lf 1384611) (lf 133605361377491) (lf 136349106503696) (lf 1384611)) (node (lf 106114751766673) (lf 120410617757850) (lf 16912449582) (lf 106114751766673))) (node (node (lf 95118293082253) (lf 33539064438813) (lf 62129655382064) (lf 95118293082253)) (node (lf 1269787) (lf 119860459298954) (lf 3244315) (lf 1269787)) (node (lf 88859811120682653817520134) (lf 14832836821) (lf 136349643374616) (lf 88859811120682653817520134)) (node (lf 133602945163411) (lf 139103053717661) (lf 12483076154) (lf 133602945163411))) (node (node (lf 9597698182) (lf 139101174472877) (lf 2007157) (lf 9597698182)) (node (lf 120409073868939) (lf 5436399631) (lf 3293509) (lf 120409073868939)) (node (lf 1417261) (lf 53332287348821) (lf 1335342) (lf 1417261)) (node (lf 3691397158) (lf 133056209641634) (lf 136352327729216) (lf 3691397158)))) (node (node (node (lf 2617368583) (lf 16711688345) (lf 66527500755017) (lf 14630649946)) (node (lf 7748434236364146507923) (lf 1745101) (lf 66528306077785) (lf 7748434236364146507923)) (node (lf 106113677893777) (lf 50033618231379) (lf 3252619) (lf 106113677893777)) (node (lf 1450033) (lf 1794139) (lf 12482723886) (lf 1450033))) (node (node (lf 1138699) (lf 103366643826858) (lf 129757540335786) (lf 16644874360)) (node (lf 47832446984199) (lf 15638012103) (lf 139104597409980) (lf 47832446984199)) (node (lf 1482925) (lf 981902380739747986) (lf 10200924184) (lf 1482925)) (node (lf 32439284441139) (lf 68725987057755) (lf 119858981978166) (lf 32439284441139))) (node (node (lf 1171471) (lf 68723839311917) (lf 63779392733266) (lf 1171471)) (node (lf 6107127827) (lf 7315497035) (lf 3309861) (lf 6107127827)) (node (lf 1384615) (lf 1761367) (lf 102265050841116) (lf 1384615)) (node (lf 8929043885775664726162) (lf 1135028616763703452) (lf 133053390143546) (lf 8929043885775664726162))) (node (node (lf 7674638256168252850312) (lf 9298023808194401697964) (lf 68727597867093) (lf 7674638256168252850312)) (node (lf 1286173) (lf 4966629390) (lf 3342667) (lf 1286173)) (node (lf 7315365933) (lf 66526426882073) (lf 12885426211) (lf 7315365933)) (node (lf 12282388631) (lf 958565) (lf 917571) (lf 12282388631)))) (node (node (node (lf 11208302727) (lf 1531963) (lf 136904835670185) (lf 1876064)) (node (lf 1237015) (lf 1630279) (lf 8121024600) (lf 1237015)) (node (lf 352291) (lf 63227757748243) (lf 9664053264) (lf 352291)) (node (lf 62125695688745) (lf 50583642390554) (lf 14630469678) (lf 62125695688745))) (node (node (lf 2885902347) (lf 102816283967642) (lf 13429734148748914294828) (lf 16643981414)) (node (lf 100615582834823) (lf 14564270217) (lf 3162371) (lf 100615582834823)) (node (lf 30239724216359) (lf 5973385299) (lf 10201096216) (lf 30239724216359)) (node (lf 63225610002451) (lf 68725987057741) (lf 12214730806) (lf 63225610002451))) (node (node (lf 3154255887) (lf 106115557187741) (lf 134706483716307) (lf 3154255887)) (node (lf 50031738707987) (lf 14027432139) (lf 3326247) (lf 50031738707987)) (node (lf 1400875) (lf 48384350765078) (lf 119857237147676) (lf 1400875)) (node (lf 1482931) (lf 53332488683600) (lf 117660629778496) (lf 1482931))) (node (node (lf 3422740499) (lf 532528) (lf 139104933028083) (lf 3422740499)) (node (lf 6936696433977169445004) (lf 6510223433) (lf 3318163) (lf 6936696433977169445004)) (node (lf 11879686285) (lf 66526963769417) (lf 14630469667) (lf 11879686285)) (node (lf 16711606453) (lf 2007269) (lf 14362083414) (lf 16711606453))))) (node (node (node (node (lf 1335431) (lf 16711606441) (lf 57181517660198) (lf 133055269191766)) (node (lf 12013707411) (lf 680003) (lf 139104933028053) (lf 12013707411)) (node (lf 1812127759) (lf 62128917192781) (lf 3178861) (lf 1812127759)) (node (lf 8707709976289488486540) (lf 119311441764505) (lf 1335408) (lf 8707709976289488486540))) (node (node (lf 11208417415) (lf 32989308665898) (lf 15906660555) (lf 16912449632)) (node (lf 47832447000599) (lf 13423403142) (lf 68726792364093) (lf 47832447000599)) (node (lf 1466531) (lf 133605092925651) (lf 9664512016) (lf 1466531)) (node (lf 62126769446953) (lf 120960977617050) (lf 917550) (lf 62126769446953))) (node (node (lf 11476885643) (lf 68723839311931) (lf 62129722695761) (lf 136355683172466)) (node (lf 819738705199775878) (lf 14698520779) (lf 3326211) (lf 819738705199775878)) (node (lf 56628003266567) (lf 14564368595) (lf 10201382936) (lf 56628003266567)) (node (lf 133603213615283) (lf 139103053766861) (lf 117660227125306) (lf 133603213615283))) (node (node (lf 122887) (lf 139100906021021) (lf 134156727894194) (lf 122887)) (node (lf 120407060603019) (lf 15906611405) (lf 3350935) (lf 120407060603019)) (node (lf 12550774955) (lf 118761685827734) (lf 136349911810076) (lf 12550774955)) (node (lf 2007221) (lf 1859683) (lf 12885737536) (lf 2007221)))) (node (node (node (lf 89070240874630) (lf 16711590041) (lf 66528037642343) (lf 14630559834)) (node (lf 12013756563) (lf 1679561) (lf 9298262528114529304756) (lf 12013756563)) (node (lf 1745010702) (lf 62128917192721) (lf 3277173) (lf 1745010702)) (node (lf 26391433527310) (lf 136903762026649) (lf 16644333688) (lf 26391433527310))) (node (node (lf 92918464454791) (lf 103916399648939) (lf 1859755) (lf 16241279077)) (node (lf 3691175943) (lf 5973352521) (lf 139104664395965) (lf 3691175943)) (node (lf 1482915) (lf 120410953375891) (lf 138548129792016) (lf 1482915)) (node (lf 106114751733905) (lf 1810525) (lf 102266795671606) (lf 106114751733905))) (node (node (lf 112710479126669) (lf 68723570860077) (lf 62129386946608) (lf 112710479126669)) (node (lf 3959660571) (lf 1679437) (lf 3178789) (lf 3959660571)) (node (lf 92370185240710) (lf 16443449557) (lf 138548666662936) (lf 92370185240710)) (node (lf 133603213598867) (lf 139103053652125) (lf 15369453626) (lf 133603213598867))) (node (node (lf 6493974569610265067656) (lf 139101174472861) (lf 68727597867123) (lf 6493974569610265067656)) (node (lf 837755303000948874) (lf 5369315398) (lf 3342661) (lf 837755303000948874)) (node (lf 3288703019) (lf 53332287348809) (lf 12214255651) (lf 3288703019)) (node (lf 3691397142) (lf 827491) (lf 138551351017536) (lf 3691397142)))) (node (node (node (lf 4764852231) (lf 16711491737) (lf 66527500754985) (lf 136354072559706)) (node (lf 86321931657363) (lf 1876173) (lf 66528238960728) (lf 86321931657363)) (node (lf 106113677861009) (lf 63227757764691) (lf 3187075) (lf 106113677861009)) (node (lf 35737416622125) (lf 51133398212635) (lf 12885426222) (lf 35737416622125))) (node (node (lf 1812062219) (lf 103366643826842) (lf 1941613) (lf 16913309820)) (node (lf 84023517546404981246148614) (lf 13490512009) (lf 139104597278908) (lf 84023517546404981246148614)) (node (lf 1876141) (lf 1089988771796639890) (lf 100065759117336) (lf 1876141)) (node (lf 63225878454323) (lf 53332555816989) (lf 12214599734) (lf 63225878454323))) (node (node (lf 1140973575) (lf 95509714816837451367415836) (lf 63779392733234) (lf 1140973575)) (node (lf 3959644171) (lf 6241787981) (lf 3326245) (lf 3959644171)) (node (lf 1450153) (lf 48934106587159) (lf 105563585773596) (lf 1450153)) (node (lf 8929061900174174208146) (lf 1135028616763637916) (lf 136351925076026) (lf 8929061900174174208146))) (node (node (lf 7674638256168252833928) (lf 4362567728) (lf 68727597867061) (lf 7674638256168252833928)) (node (lf 121506840682651) (lf 1712209) (lf 3162451) (lf 121506840682651)) (node (lf 11879686315) (lf 66526963769429) (lf 12886237248) (lf 11879686315)) (node (lf 100617260679318) (lf 1876195) (lf 16241279043) (lf 100617260679318)))) (node (node (node (lf 13355786375) (lf 33539064487979) (lf 128108407095464) (lf 835680)) (node (lf 1677910035) (lf 6912811079) (lf 16712114393) (lf 1677910035)) (node (lf 417827) (lf 63228026183699) (lf 100065222246416) (lf 417827)) (node (lf 35737416622097) (lf 50033282596890) (lf 786478) (lf 35737416622097))) (node (node (lf 5033385995) (lf 1548349) (lf 13429788191944442740780) (lf 16912449638)) (node (lf 118207768879239) (lf 1663051) (lf 3187075) (lf 118207768879239)) (node (lf 56628003282983) (lf 7852433491) (lf 117657945423896) (lf 56628003282983)) (node (lf 92487031301390908245950482) (lf 68725987057693) (lf 133053121708086) (lf 92487031301390908245950482))) (node (node (lf 3154239499) (lf 139101174472891) (lf 134706483716275) (lf 3154239499)) (node (lf 85232590957988797898440714) (lf 14832738507) (lf 3309867) (lf 85232590957988797898440714)) (node (lf 32438747504683) (lf 48384350666774) (lf 10469769244) (lf 32438747504683)) (node (lf 12685058227) (lf 53332488683600) (lf 119859653066816) (lf 12685058227))) (node (node (lf 5570224147) (lf 12953460897) (lf 136905641320661) (lf 5570224147)) (node (lf 8117288054694580748428) (lf 7583965257) (lf 3162467) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 53332287234073) (lf 786467) (lf 15906250925)) (node (lf 12953510057) (lf 57731273482311) (lf 14362124374) (lf 12953510057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192e29281a30b3d 0x165a326c3f3087d 0x1482327c1a30352 0x1476327851d0342) (w 0x10fa327c30105dd 0xfcc224844f02e6 0xa0c14484048ca3 0x46c09084068ca7)) (q (w 0x195e02c818e8cab 0x196630f840f0c49 0x152232dc3810a8d 0x197632186210702) (w 0x175c32fc0db0211 0x196c30f46618c2e 0x33411b465b8c7a 0x199606d85ca8cc7))) (q (q (w 0x125a333c38b0535 0x36c2e84669881e 0x1454284466b8c26 0x10fe146843f09d6) (w 0x9f2284c1450319 0xedc2b2466d8342 0x9142b2466f8c2a 0x19ce05f83668ce3)) (q (w 0x3a33ac0db0215 0x9da33bc127039e 0x79c2484277848e 0x198e11f86628cf3) (w 0x74233dc0a30219 0x11f4234467d83ba 0x1a06105813a8cff 0x3a341c57b001d)))) (q (q (q (w 0x3a342c0e301ce 0x15dc00746878b22 0x16062c0800e8aef 0x135c14684c909dd) (w 0x1a0610886808d13 0x8a2333c3870ccd 0x15c4007468b8366 0x1a361e3829a8ae3)) (q (w 0x16dc2d983710b81 0x18dc2c886808d1f 0x4ea348c25b04be 0xa322bdc6010af6) (w 0x49c11a460189d2 0xff425a4693824a 0x1a4c340869587f6 0x18dc2c8813a8d03))) (q (q (w 0x82c10886810b23 0x4ac26484d68d27 0x135e1fe84668993 0x97c11b469787ee) (w 0x48c09381f68d33 0x1a76047800e8d37 0x102234fc47d08cd 0x15b400746a1881e)) (q (w 0x1a6e34d800e8d47 0x1192352c3c901fd 0x53a353c3f707fa 0xdc42d5414f8246) (w 0xee430646a98b36 0x1ba1dcc55f0c4e 0x184a020c041008a 0x8da022c5b5028a))))) (q (q (q (q (w 0x12f2355c1dd03ca 0x426786ad8a2e 0x12f400046af8256 0xd241ec44bd897e) (w 0x1ac60a28192897f 0xfb2359c1450815 0x7b21f6c12907ee 0x11b425946b58802)) (q (w 0x1ae612282788d6f 0xe94346c3c30d19 0x3ac19783ac8d77 0xe8e1d182388d7b) (w 0x12e235fc0eb074d 0x5140f646c1886e 0x1b161a884b88d87 0x13c227bc51709ed))) (q (q (w 0x97c25b44f18a2e 0x169c0cf85288d8f 0xcb41d6419f8342 0x9c01583688d93) (w 0x1b361a6829a8d97 0x79e25081e7091d 0x107e250815b083d 0x7dc0a7c155029d)) (q (w 0x14ce299800e891f 0xa3400086ad09d1 0x6d40dc86ae89d3 0x12bc0f484908d5b) (w 0x4b6096800e83d3 0x12be14081570431 0x8f2367c1cb03ed 0x96c11c46d18396)))) (q (q (q (w 0x1a26344812a8da7 0xf5a36ac34f0965 0xd921eac3d5052a 0xb1c1d443d7865a) (w 0x199c33946d7878e 0x10741c484a08ce7 0x56e0ad84a0883b 0x1b6617282e900e5)) (q (w 0x1b6e1d682df074d 0x11aa36ec0a50211 0x11bc24d46df8396 0xe661da83988dc3) (w 0x1b8e16082c309d1 0x1b960f184610919 0xce00f82b70065 0x13a2373c0db0739))) (q (q (w 0x52a18ac31b062a 0x1ba620584050826 0x127202dc05b0215 0x42a375c40f0702) (w 0x72c23346ed80d6 0x104418584488ddf 0x1bc618084488823 0x120c2d683b50951)) (q (w 0x34408446f388da 0x1bde059835e8deb 0x33437cc0b30211 0x1bf60b586d08df7) (w 0x169a37fc2fd07c9 0xf82380c3e50602 0xa841af4703875e 0x1c1e1df83e08e0b)))))) (q (q (q (q (q (w 0xf82384c65f0b29 0x13bc146470b876a 0xbbc27382f909df 0x10540a586e309ba) (w 0x1014205831b082e 0x1bcc23283e706b6 0xcec2d0856b0b32 0x334084414b8542)) (q (w 0xcee37b85928637 0x1bc226ec40f0809 0x72c38446f7881e 0xe1c234808b018e) (w 0xda41b1809d069e 0x1c3e1b5841e8e1b 0x11fc388c42108c9 0xcee150833a8e27))) (q (q (w 0x52c0588067021d 0x72c2ca843701b6 0x1bcc234833b03d6 0x166c354814b886e) (w 0x1c34389859f0b56 0x1bce2d2859d054e 0x8a2386c2a706c5 0x3c076859504a2)) (q (w 0x154c06681b3011e 0x16b4234856d0d0a 0xeb41d283c306a2 0x52c2d543c38de6) (w 0x1194342c47f0297 0x16742d2859f084e 0x1bcc354859e8de7 0x166c213846508fe)))) (q (q (q (w 0xb2c34e83a68de7 0xd3c1a8870d0de6 0x109c2b6846508d6 0x1c2c2cf43c38786) (w 0xd8c0148364884f 0x1a741b584268d3b 0x1694342859e884f 0xf0c213859b0e22)) (q (w 0x168c20f46858b3a 0xf0c21386a908fe 0x1674342859f06d6 0x1a1637b85aa884f) (w 0x1bce34e83850b3e 0x1c2219dc33b0b49 0x107c1c78535014a 0xcec0e5814b0b46))) (q (q (w 0x1bcc2cd84690b3e 0x16941e185a70906 0x107c354414b886e 0x168c2cf814b06d6) (w 0xf0c2d384830de6 0x109c2d685a5086e 0xd44388414b8b3a 0x52e211814b074a)) (q (w 0xf7219dc69d0e19 0x12a21e1c5a30e1e 0x16b4232842788da 0x16ac20784488de7) (w 0x1bcc22f83010786 0x16b41da85a50b4e 0x52c14d8441086e 0xc041f146f38b46))))) (q (q (q (q (w 0x1bcc21384688e13 0x11042d68437076a 0x167c2d1814b0536 0x1bcc1d2859c8de7) (w 0x52c14d82e705c2 0x109c1e1414b8b46 0xed42d384370602 0x107a1e1c4410b5a)) (q (w 0xf0c14d83470696 0x1bc21e1c14b0b46 0xf0c2d5840f086e 0xf0e2d285a70b3e) (w 0x4ea213c2a106b5 0x107c29a8481042e 0xa841ad836b06e6 0x52c18985a30ada))) (q (q (w 0xca414d84450b4a 0x1674196859b0b46 0x1a142cf814b0786 0x169421b859f0b4e) (w 0xca6275828c8297 0x10d21e1c30107b9 0xed41ee42c98592 0x12ca2b6c30109d7)) (q (w 0x15b42d6847d0e06 0xcec1b585a70296 0x1a1623e84b28adb 0xcec180836b07b9) (w 0x167416383a5075e 0x169c2d1829b0ada 0xed41f1456d8b3e 0x1c361b583e08de7)))) (q (q (q (w 0x2b41b0470f875e 0x102c0a483150dc6 0x13b427e850307d6 0xdbc1b682c3051a) (w 0xc0415083dd0c9e 0x16842b58599062b 0x169c2d1829b059e 0xed42cd85930b4a)) (q (w 0x167437d86da8dc7 0x166c2d1829b0dc6 0x15b4228859f0b26 0x167418a859e8dc7) (w 0x16b434283af0d1a 0x15ac2cc85930dc6 0xa6c16784510b42 0x169c2b6859b0b46))) (q (q (w 0x102a18ac5a50296 0x136c1f586e9002a 0xa3427684fd0a06 0xf74179836f06da) (w 0xa842d0856b0b32 0xb3c22880158602 0x166c0f585a50b4e 0xebc00a44db876a)) (q (w 0x136c2ce82c7074a 0x168c14d82cf08a2 0x16942d3856d0b36 0x562cf831503d6) (w 0xebc1b583c30b3d 0x16b423e8685083e 0x52c2d385a3002a 0xa36276828c802b))))))) (q (q (q (q (q (q (w 0x167418ac2c70749 0xdac1f083af076a 0x168c14d859f0676 0x11b41f3846489b7) (w 0x13b62078669080a 0x119423581e30921 0x1b8e354870a8adb 0x1ba626d80150b3e)) (q (w 0xebc2cf86a907c1 0x1ba42ce82c7074a 0x542d1829b09b6 0x169c27685a489b7) (w 0x19a41d786b689db 0xcec180836b07ba 0x542d5814b0b3e 0x136c2d685a50b4e))) (q (q (w 0x1aa415084ec89b7 0x167c2cd85ab0b4a 0x1bca00ac01509b6 0x5cc21f44db8602) (w 0x10161508404887f 0xd3434284eb0b59 0x169c20f830106d6 0x167c23f814b0b46)) (q (w 0xd341d244eb802a 0x1ade216841f09db 0x1672374c0ed0759 0x11942d184eb0d6e) (w 0x7ba23fc01508fe 0xcec37144eb8166 0x120c2d6834f08fe 0x193c2d346b7802a)))) (q (q (q (w 0xafc19d859b0542 0x169435b859d074a 0x167c00a8351069e 0xe94385859c8d6f) (w 0xdac232859f085a 0x541a684b30b5a 0x101200ac14b0d6e 0xcec2d3859b081e)) (q (w 0xf9c23f85ab0b4a 0x5600a86b708ca 0x19a20a5c34f0675 0x10161f086f7094a) (w 0x8da23fc4db0b4d 0xa8432746b784ba 0x1bde14e82f28dc7 0x12320ebc12703ad))) (q (q (w 0x49c0ea448d87fa 0x122e1fe848a83ab 0x7420e9c12703a5 0xff433c41d1824e) (w 0x12461fe84908cf3 0x1b9233ec1270cf9 0xd440f446e587fa 0x11ee1fa847a83d3)) (q (w 0x58a162c2850589 0xfd423c4163823a 0x6fe08f81be88f3 0xc8a21ec3f30879) (w 0xa1c1904323850e 0x53608d814c8643 0xfaa1f4c12107d1 0x1a4434943eb8242))))) (q (q (q (q (w 0x131626280008d23 0x2263c4c70001 0x130c00044c18982 0x130e267812a8003) (w 0x4aa267c4d10255 0x135409544d189a6 0x134e28b84fe8257 0x133a260c5190981)) (q (w 0x145400044cf8a32 0xca628a83288003 0x134226ac50d0a01 0x13f426244d18a1a) (w 0xa3627e828c898b 0x3a263c4e7098d 0x4bc00741238246 0x4a6094800e825f))) (q (q (w 0x3a092c125001d 0x162c0074127824e 0x13f62c3800e89cf 0x4ea007c58f001d) (w 0x2c09d4007800e 0x36006813a8017 0xfaa09dc28907d1 0xfbc09d43e98512)) (q (w 0xfa61f783e88277 0x7a21f5c34b0dc9 0x97c34041e987fa 0x2c003812689ff) (w 0x105420b86888a03 0x14046848e882b 0x8dc02380f08a1b 0x12ac331839a8a2b)))) (q (q (q (w 0x119c1a5846a8a2f 0x2c405584c68697 0x9542644519821a 0x161e135828084ab) (w 0x13e219ac0930669 0x1c351458b898e 0x11a22c7c00b001a 0x97c25c46638626)) (q (w 0x1a4e059810c8d03 0x422372c0e90b29 0x29c1ae46fb8146 0x1c4e23684548e23) (w 0x5d421e828d0a15 0x1a7404486a282eb 0x124351443d86ca 0x1a741d283a70112))) (q (q (w 0x1c5e192871586ca 0x1c6621d84390d11 0xd9238dc2a105e5 0x24c286471d8626) (w 0x1c7e01283688a1b 0x165a2c7c5a30b1d 0x12e411f826f04f2 0xf341e7829a8e43)) (q (w 0x1c9638485a68e47 0x1b52393c23f04f1 0x103c2d246d5869a 0x169c21b83db0892) (w 0xedc2a983af0e42 0x1c942d583b50b5a 0x1cae207849c8e53 0x1ca42d585a70b4a)))))) (q (q (q (q (q (w 0x120c19384648e53 0x1cbe15085a48e5b 0x7160e2848508cd 0x1cc616b82d305dd) (w 0xbbc01d8013098d 0xc8c27c873385e6 0x1cd61ad835f00fe 0xf92138c2710b1d)) (q (w 0x1aa438047378602 0xca427d83c08d53 0x115404283208783 0x199c21e408588ae) (w 0xe941d382cb058e 0x39c351443d8b46 0x11561d283a9065e 0xbcc177803b0589))) (q (q (w 0xb8e171807089f7 0x10f4339832f0d45 0x10f616582c70b46 0xd9c21e80bf08a9) (w 0x13cc1ed84fb053a 0xddc2cc85a10652 0xdac1c0853506fa 0x154c1de859d075e)) (q (w 0xb6c21f4455877e 0x103c16dc449089e 0x16642d085a7087f 0x1aa422a85a50b56) (w 0xf6c1bb837d0e52 0x1c521edc5ab0e02 0x39c1ec4455865a 0xb2c14782910d92)))) (q (q (q (w 0x1c92354c32d002a 0xb2c1d443db87b6 0x1ca615f82f08e2b 0x8f411c81df03a9) (w 0x1cee15283668e73 0x121624281c708cd 0x1cf60b580e50471 0x1cfe05f80bb0d45)) (q (w 0x1d0612d81670471 0xbec3a1c4390891 0x1d1e04e871c8e8b 0xe9c3a4c31308b1) (w 0x1d260d987488e97 0x167a3a6c2bf0751 0xefc1f143db87b6 0xf241e2829a8e9f))) (q (q (w 0x13ec2788600878b 0xdbc15082d30ea3 0x1d4e1a083010dc6 0xa6a3aac3af0e49) (w 0xe1414d4757858e 0x1d4c1f143858712 0x12f21c4c30107ca 0x164c3008459037a)) (q (w 0xf8c0628379094a 0xc4c19786a307ca 0x10f41b183670a6a 0xa74151829f00c2) (w 0xa8e1b583e4837b 0x12961dd836d07b9 0xe3e1c8838f0535 0x16642d083890b4d))))) (q (q (q (q (w 0xbc40de82ee8723 0x16642d082bf0596 0x8ac37241bd8ad6 0x3341df84a70aa6) (w 0xea421a815d07c6 0x11243a28437037a 0x16b42d181e7081a 0x1c5c2d383010b52)) (q (w 0x169c18082a307b6 0x16742cf83910b36 0xf8a0dec5a507da 0x1c942cf41e7877a) (w 0x6f60de83af0547 0x1cda1c8c1e50b1d 0x1c4c25045a386d6 0xde416d840d07fe))) (q (q (w 0x14d418983e507c6 0xa7414f843d06c6 0x16642d082bf05de 0x194420842db8602) (w 0x13c419485070562 0xa7439884fb09e6 0xf8c04e834106ce 0x33418083e50212)) (q (w 0xe242cd82db0752 0x169c25185990b42 0x169c2d183db0b3a 0x6f42cf85a90b4a) (w 0x9e20dec59f0eaa 0x38c1d342b1848e 0x20403084bc85b7 0x12e21c4c10d0212)))) (q (q (q (w 0x10d21ffc44304ca 0x1b5c22084b90466 0x23c0ea4233858e 0x16b221ec2350472) (w 0x6f423fc59f08fe 0x141e0e481f689e3 0x9ce22182730971 0x9c625b815b04e1)) (q (w 0x110c0fe82070b1d 0x76435a84568b47 0x165c0d282790256 0x11242c9828d0426) (w 0x10dc2d18411089a 0x5442b585990b42 0x169c18087210b4e 0x9c423684890b1e))) (q (q (w 0xec41db855304e6 0xf6c2cf83af0766 0x16942d481bd09e2 0x167a0a8c59f0e4a) (w 0x5440dec36b0e02 0x9c624f846682a3 0x104600a82b506c5 0x12260e581670469)) (q (w 0x12ac11f82470b2a 0x80c10385970b1e 0x10461968410893f 0xb8617382e10749) (w 0xe12278c3c70d09 0x8da170c32d05c2 0xeec39a45538396 0x163e18082a10786)))))))) (q (q (q (q (q (q (q (w 0x13c22cac313084d 0x1802170c38505c2 0xbe41bc81490712 0xf8c29a81ef03e2) (w 0xaa42d2859307c2 0x1aa400a849f0e7e 0x16b42b585990b42 0xcb41b2809d08aa)) (q (w 0x1044250848108da 0x167c0de847f0b3a 0x13ea00ac3db02a2 0xdbc19484f30e5e) (w 0xc041e18745094a 0x167c2cc85a10b4e 0x542cd847f0b5a 0x10e43a84149881a))) (q (q (w 0xdbc250846d0952 0x168418083c3094a 0x6f42cf83db0b32 0x524397847f0b5a) (w 0x562d380150b36 0x16842d287530b1d 0x167c228856b0b32 0xebc22a859b0b5a)) (q (w 0x54423f859d002a 0x1ba00ac5a7037a 0x99c1e94149809a 0xca623e8685096a) (w 0x1a1425b81830721 0x11f40ad82a3075e 0xf6c0a881bd002a 0x119419a8466802b)))) (q (q (q (w 0x6f61f3843482a3 0x1382151c46d0955 0x107a0d5c1ab099e 0x12d219ac291090e) (w 0xdcc38843898886 0xf0e1e283a88723 0xf4a1edc46f0955 0x69c264440d8522)) (q (w 0x5042034411834a 0x144423c4417882e 0x6b43484455851a 0x115223cc25f0502) (w 0x1bf222ac1db0686 0x30c1b2447f81da 0x115425444818662 0x77c0e84455895a))) (q (q (w 0x127e0e7823c890f 0xb6a252c37107c9 0x28c0f742db8666 0x11dc23a8718899f) (w 0x9c046812288eb 0x2360b58238804f 0x1c62091c6f706cd 0x131a20cc4190836)) (q (w 0x9e2270c0d301ae 0x66c26144f184a6 0x90413c44f3832e 0x65c0cd812a89f7) (w 0x14d607482388a23 0x15ae1a7834708c9 0x163e1d480910749 0x161a2ccc0a50219))))) (q (q (q (q (w 0x73c11b4587835a 0x8e404782348b3b 0x168e068810a8b43 0x115a2d2c68d074d) (w 0x9c1b345a78376 0x22c093402786c6 0x11940f181d08b5b 0xacc153465188d6)) (q (w 0x1aa61b483650d47 0x11aa35ac32d08d5 0x1b96196846503c6 0xcb437281d108d5) (w 0x12d417383d28def 0x6ec0f64701896e 0xa241f786ae8e23 0xaec15a83668513))) (q (q (w 0x13b621684ec8577 0xda41b280250d45 0x10941f584b48d47 0x1262357c239046e) (w 0xd2419b471388de 0x1c5e0a2861e866f 0x1c660da824b044d 0x53626084d90299)) (q (w 0x74226cc47d0ddd 0xb7c0ef8435045e 0x77e22084b3096a 0x12d41d0822f0869) (w 0x12c41d1422f8966 0x12dc11883a88743 0x8bc21184250742 0x77c1c281510cfa)))) (q (q (q (w 0x11f423384650126 0x8bc19441518ad6 0x54409c83fb03a2 0x119404981df0ad6) (w 0x12d20a8c47d08ce 0xfe4280844304ca 0x56c250867d03ba 0x119c232809302a2)) (q (w 0x1ac086415188fa 0x150c117c0a303bf 0x1c5c2db42318b6e 0xe8e0d0827a8743) (w 0x54211c06b0d25 0x16f439b85b68963 0x1c5e39b86388967 0x1c862e980cf0ac9))) (q (q (w 0x77a392c1df0029 0x1cd600a872f813a 0xbd239fc30105e1 0x1d5631c87538542) (w 0x139a3acc66d0bb9 0x139e318800b000e 0x1d6e233834b0cf1 0x1d7611e8179046d)) (q (w 0x10f23afc1e50469 0x1b14246443d84ca 0x1b160ee875e891b 0x15a2245c48d0915) (w 0x1502246c3b5076e 0x1aa23afc6170702 0xefc30c47618662 0x12d22aec48d0aba)))))) (q (q (q (q (q (w 0x11b4331461988fa 0xee62ae83b88cc7 0x31e1b2869d018d 0x15760d0840f0895) (w 0x150a29ac2670a69 0x18921bac37106ea 0xdd61ba854d06e6 0x1d8e2fe83810a7d)) (q (w 0x78c230809303ad 0xdd43b1860883af 0xd8c15a833a83c7 0xebc360844c86eb) (w 0x1b0618085bc889b 0x1d8e277805f098d 0x14023b2c24504f5 0x4841444501801a))) (q (q (w 0x15b6353856c8513 0x106219ac2990669 0xfcc23a441987e2 0x10561f8841488eb) (w 0x119a119c3c70465 0x1c7a1a5c34b0922 0x14077471f8042 0xebc1d340ef8006)) (q (w 0x1da628283e88ecf 0xbca3b5c2a706cd 0x103c324476d8602 0xc14292476f8c7e) (w 0x18ec20786468ee3 0x2c006800e8c8f 0x182a3b9c635000e 0x8da3bac60708de)))) (q (q (q (w 0x72c3ad47778112 0x18c423786368ef3 0x3409446378c6a 0x1dee1fb80070016) (w 0x19020e0c1c10a01 0x13923bec64508de 0x103c24c44d189a2 0x1dfe196846489cb)) (q (w 0x1ba23c0c32d0d39 0xfb421a46e98596 0x1e160e582348f07 0x1b323c3c41109dd) (w 0x1b361b283690566 0x1d9a3c4c2b30725 0x198c25547678626 0xa8420546638736))) (q (q (w 0x1e2e1df87088817 0x7ba3c6c0a703e1 0x81c3bd478f8376 0x98c11b479183fa) (w 0x2c00685328f27 0x1e562a280070a8a 0x1e5e00680070249 0x80c0ff877b0695)) (q (w 0x1e6e12f82348f33 0x14fa3cec25f0969 0x16023cfc0b30146 0x1e86005800d000e) (w 0x1e7c29b80a50b65 0x1e7e30e87a08a6f 0x642273c00d09cd 0x1e8e02c87a1828a))))) (q (q (q (q (w 0xcb436d86cd074d 0xa8403582f48f4b 0x1ea605981f08f4f 0x1222225c64d0895) (w 0x6e40f9464d84ca 0xf423d6c07b0f57 0x1ebe08080fd009e 0x1c423d8c05f0989)) (q (w 0x8a2200c4990802 0xfe425047b3819e 0x14742f443f987fa 0x55c0d8419f833e) (w 0x1ed60e584688363 0xa023dbc08b06c9 0xeec14647b9835a 0x94e12982548f77))) (q (q (w 0x144a12ac3070e85 0xeec27745138822 0xdf437f4743877a 0x1eee1de87ba8dff) (w 0x169e30387750b4d 0x17723dec3330d7d 0x35c25e47bf8562 0x17ec06d82288f83)) (q (w 0x1f16108857a8f87 0x44c105828104d6 0x1f2605784bc8f8f 0x1e1a3e5c2790bb9) (w 0xebc3844787860e 0x1f3e11081ee8f9b 0x1f0c11480cd0e95 0x1f0e23e84b68e97)))) (q (q (q (w 0x18623e8c26d0af5 0x68413b47d38886 0x171c3df860a8fab 0x6e43d682288f7f) (w 0x140c1f484168f5b 0x1f5e25e84c50986 0x64c3ecc1450c05 0x43c05787d68fb7)) (q (w 0x1eb40f681b5044a 0x180c0af8161028a 0x17fc2f8806b0fb6 0x18242cd85b30af2) (w 0x6543e347ad88a2 0x1f1e3df859b031e 0x12f4261813d03d9 0x87c08780a9015e))) (q (q (w 0x14fc3e381610446 0x92c2ad806b0cf6 0x17c43d68251049e 0x166c2d985790bfe) (w 0x8b2128c5c70c16 0x7ca3d6c0d30372 0xa223e3c193020e 0x93c3e38143027a)) (q (w 0x1eb4116822701ae 0xebc3a541438e32 0x4f4388422787b6 0x100409d85050992) (w 0x15e42ff82270496 0x169c0dd814302be 0x182412886070eea 0x182c2e3859b0b66))))))) (q (q (q (q (q (q (w 0x19ec10a853e827b 0x16cc3df859b00d6 0x89e06987c08287 0x1f2209ec1430279) (w 0xfa420341438152 0xa261be83dc84a3 0x11d21eec3b50955 0x1da420b4401833a)) (q (w 0x6e60dc86ad098e 0x4c0cd805f0d59 0x7c410f8193031a 0x180c121814503da) (w 0x16cc2cd85dd0f96 0x17c42ff85790b8e 0x17e38886068027 0x8ac0c9810703e1))) (q (q (w 0x103c302421f828a 0x7c400d840908eb 0x87c0b0815f0372 0x5142bc85ff0be2) (w 0x1f4200dc6c30376 0x6c301415f84d2 0x4ec23984568037 0x171a0dcc5030256)) (q (w 0x18242cd85b30036 0x1354287847a8037 0x126424e83e906ee 0x1ac087421f880e) (w 0x57c3e9857a821f 0x51402f820d0426 0x166c2e386030b66 0x6e009813d0036)))) (q (q (q (w 0x87a0afc0650f61 0x128c23a8145036a 0x7b42fe860908a2 0x84c2bd41b5828a) (w 0x74210fc443041a 0x87c30c42698126 0x4c09e85c7036a 0x166c2d9801b047e)) (q (w 0x16cc2e3814500be 0x198a009c6030b36 0x144200dc3b501b6 0x1a2c00d405f8f76) (w 0xbf4177401b81b6 0x13d427782c5053e 0x6d604e8108827b 0x1a0a10fc1e30e6d))) (q (q (w 0x11341f1429f8172 0xb1613d823f0602 0x1bb2226c23f04f5 0xd0c23d4475819e) (w 0x11321a1c499093a 0x684162444d8342 0x17742fe859b0c0a 0x1ac33a42c58f7e)) (q (w 0x1356066810a88f7 0x43227ac0590d25 0x133406f450f813a 0xee41f040018002) (w 0x13360b5812481bf 0x95a29fc0cd0dd9 0xa84359425789a2 0x184033800089a3))))) (q (q (q (q (w 0x1446288827a8003 0x58a2bcc6ed0029 0xc04294416389be 0xd6417943038606) (w 0xf8226fc3e5021a 0x14dc0ef45a786e2 0x77a2fec0150be3 0x2c3cb45ff814a)) (q (w 0xd5e1ab839a8c0f 0x1a0e006800b01e1 0xcf416880650ec5 0xe6c1ce85a3063e) (w 0xedc1f183e1055e 0xd5c084431f81a2 0x1a9c318435787c2 0x139e31884e68e33))) (q (q (w 0x12e41f5842b0755 0x99c07484b7046e 0xdc424d43ab8796 0x1594068861487d7) (w 0x18ac18f86408857 0x15942fa86150b0a 0x181c341823c896f 0x47408d81928c63)) (q (w 0x1d2e37985de8d07 0x63a3b1c0cf0215 0xfc424b42238446 0x88c13d476987ea) (w 0x1dd623d860c8447 0x12a425582d902e9 0xf8c168839c82eb 0x7043c942d98766)))) (q (q (q (w 0x140431841c18016 0xc00280f2873b 0x12ae06d85ae81e7 0x2da269c4d304a1) (w 0x13ec26140b78996 0xba403844cb844e 0xa2617e82888c63 0x13f23c9c1c7046d)) (q (w 0x1e5e0058007001a 0x161431585f50d11 0x9d40c080fe8f5b 0x60618b84e881ff) (w 0x129213ac30109bd 0xf4c25c43178602 0x137e0bb86068973 0x1814305878b0ab5))) (q (q (w 0x174291455b8182 0x1ec612d87b88f17 0x1ee62a0847b0a71 0x18e23cbc62d0f2d) (w 0x46c0a647bf8542 0x68c22781910836 0x174c23d8614829b 0x1f1e39b87968f83)) (q (w 0x11ec3e4c3810bad 0x1e6a3dcc75f0f72 0xe0432447cb8c0e 0x1f2429c47d18a9e) (w 0x19141df85648f93 0x1f5e18183e48fa7 0x18523edc1ad0f2d 0xc0432e47dd8e12)))))) (q (q (q (q (q (w 0x6423efc3e107c6 0x1c242f447e18346 0x1a7e280869e8fc7 0x22424f842f0dbd) (w 0x1b7e064849f8a1a 0xeb23f2c25b0911 0x15ac2b647e78636 0x52e148814a8fd3)) (q (w 0x10b433c83510749 0xe923f5c75b08d2 0xe4c1e2856b085a 0xd9435480ef054a) (w 0x1fac0fa87a506d2 0x19e2216c32d0d4e 0x87c302414b8296 0x87c101842c843f))) (q (q (w 0x87e2ff80cb0406 0x10b62fd847b0b8d 0x3f22fdc3b90fbd 0x12c0c3827f0636) (w 0x4a404e85fb04d6 0x4543d7427f891e 0xac1b3836b0fae 0x9fc07980c503ee)) (q (w 0x1e64217842104d6 0x3ce0fc809b0eb6 0x1e5c3b986eb0c51 0x14fc082427f8a02) (w 0xf4417382c8820b 0x9ac0258169020a 0x61416684348097 0x1f7a028c17b00a2)))) (q (q (q (w 0x12c0288105075e 0x3cc231827f04d6 0xc9c0fc809b0bf6 0x10b410180cb0662) (w 0x17ea025c21f0bfe 0x1f5c0d68073009a 0xdac1c982950622 0xda41b282a50066)) (q (w 0x1dec0fa86a90d46 0x7e40a5846508d2 0x10b406582030096 0xce0ff85ff043e) (w 0xe4a025c1150b0d 0x7e43cc404d852a 0xce01981cb0fca 0x1902028c3010fa5))) (q (q (w 0x190a039c6450dc2 0x1cc321409b8e6e 0x42c066874080e7 0x80c39b807281e7) (w 0xfc27440338066 0xa7417a82f305a2 0x27c050810b06ce 0xdac0ef806b013a)) (q (w 0x32c0f1837f06f2 0xe04319858d0bf2 0x123a019c0330406 0xe22082c501000e) (w 0x1e241b4414b84da 0x1bac304416986ca 0x9ca0bdc6030c0a 0x41415980ef0d1a))))) (q (q (q (q (w 0x1aa41b283690f4a 0x12e2077c32d0d4e 0x41413684430096 0x9c1c9828f0526) (w 0x123c001802b0fae 0x52a013c0ef03ee 0xc9c013827f03ae 0x7fc0fc872f0196)) (q (w 0x17fc101817b0066 0x110c36a8392804f 0xd941b481050566 0x32c0bd80270d4e) (w 0x7e439780330bfe 0x1ee2013c1ff0406 0x80c0ff81e301de 0x32c013872f03f2))) (q (q (w 0x122c0a540278066 0x7fc3e3826d0886 0x48a077c1f90406 0x1ac0ef8301013a) (w 0x80c1b5865d03c6 0x3be01980cb01de 0x7fc3034027804e 0x1a543f2842f038a)) (q (w 0x9c082c25f0f0a 0x532013c0ef0066 0x68c22740198032 0x113a019c40f061e) (w 0x34c00c40ef881e 0x434085819101ae 0xcc02c81a3061e 0x15343ca804b0a36)))) (q (q (q (w 0x15240fc820303fe 0x7ac100853d0a72 0x11d42984019804e 0x80401385390032) (w 0x6403580f28033 0x9c0fc81ff0f2a 0xdcc30240198402 0x13b42b540278a92)) (q (w 0x12e196878102d2 0x1dda079c1af0fb5 0x47c35641238116 0x53628087ca823f) (w 0x12e196804b0d51 0x49a0bdc0e90d6d 0x1b4c11a85a101ca 0x1274370876e830b))) (q (q (w 0x189c1dc83da838b 0x172a0ebc6250c46 0x191a10fc5c706e2 0x1ce039849d038a) (w 0x71631383710c15 0x1262135c72b0c7d 0x189c237826d8cb2 0x188c139c6210c4a)) (q (w 0x112213fc0150032 0x195424c844f0802 0x189a14ac40f0ca6 0x4fc12842c98fa2) (w 0x13bc14684c90a06 0xdec3a2849908ee 0x15fc395816d0706 0x1e7c2a186590be6))))))))) (q (q (q (q (q (q (q (q (w 0x8040fc861f0c36 0x5400c845103fe 0x5400c862104fe 0x5b600a80190c4e) (w 0x5b400a80190c49 0x94619683a482db 0x126213fc36b0e39 0x1e7c32c814b08da)) (q (w 0x119a168c6210c4a 0x12d43bd83fb0a02 0x7fc16842f58296 0x5b400a801903f2) (w 0x18141b886208033 0x87c2eb416d8c86 0x7fe207871283f3 0x196c3e8865d0a96))) (q (q (w 0x5a210fc0730702 0x7340618469069e 0x13f2168c3310902 0x14ea187c5770cda) (w 0xc462a4854f0faa 0x1b7c1b9c14f0d9d 0x1f542ef437b843e 0xe0e135870b0b92)) (q (w 0xb5c1dd84770829 0x126c24e819707ca 0x18e42e9827707c2 0x17a42c285f50c8a) (w 0x6439b8389802a 0x37a1bdc1e306f6 0x37e37e80ed01ca 0xc6c37e43a5861e)))) (q (q (q (w 0x541d283810a66 0x72c168848f013a 0x87e1bd8019043e 0x541c083110f91) (w 0xc6e00c80730623 0x12c165809d0fcd 0xe0c19682d1061e 0xdec18d80190712)) (q (w 0x87c188821f002a 0x53c283404b8032 0x39438a414f8172 0xf842b28615075e) (w 0x13f432287070e16 0x87e025814f0e6e 0x1d0c3dd82530a21 0x1d24247430f87c2))) (q (q (w 0x11bc188c0c106ca 0x19b42f785eb0bba 0xc6e00a837106d6 0xc6a1bdc0c10d35) (w 0xc440b6431b8032 0x12c18d877d0c82 0x1de210fc21f06d6 0xdc406f83118252)) (q (w 0xc4437e80e50ab6 0x12c10f8373029e 0x17bc0ff85ea81bf 0x17a10fc66d0bce) (w 0x116413d83db036e 0x174c3be8641048e 0x16142fa862b0c8a 0xd94189821f0bd2))))) (q (q (q (q (w 0xdc41be82c50182 0x6400a807306d6 0x17ba02fc0df0096 0x1742039c5e7080a) (w 0x9ac3ea84a70aba 0x6403983a307c2 0xf0a039c0df002a 0x13f415482cb01ce)) (q (w 0x18540cd82db061e 0x9dc27883af0aca 0x16141f087070e16 0x174c316862b0bea) (w 0x1cc2f48645002a 0x1ce02f80df0032 0x18040a380dd0979 0xed412a86a10736))) (q (q (w 0x15dc2ef840f006a 0x15d42f385ef0b8a 0x5433685db0bc6 0xc4c240837d06ee) (w 0xd941968367053a 0xdac1b882c50182 0x12c06f805f00e6 0x4fc3d640358032)) (q (w 0x102413b817305aa 0xf7424a8477095a 0xdf41bb80150732 0xed42e982470c72) (w 0xd42f486450c2a 0xd9c189832d053a 0xdc416280c106ca 0x37c02f807306d6)))) (q (q (q (w 0x70201ac0190096 0x1cda025c23904ca 0x177a02fc53b0702 0x3940768557063e) (w 0x1ce2ba85e30bb6 0x12e02581650381 0xdcc2f58073040a 0x17740a780c10aee)) (q (w 0x179400a873706e2 0x1ce01a801900be 0xbca046c23f0119 0xa7418080dd80d6) (w 0x19b400a40df86ce 0x9ea039c073027f 0x492046c1a1011a 0x51e11c82370392))) (q (q (w 0x8e20a7c0c1053d 0x642f4816b0e4e 0x1c9c0a3417380e6 0x1cc00c85e902e6) (w 0xdcc04e86f482e7 0x3b42b28615096e 0x12da0dbc01501ca 0x22407580e106e6)) (q (w 0x540b981b709fa 0x19b402f407380e6 0xea202fc0150032 0xc5c16241738e06) (w 0x1cc00c805f0182 0xdc406f82c480bf 0x6402f873706d6 0x1c5202fc073002a)))))) (q (q (q (q (q (w 0xd9416240df8796 0x520dbc36b06e2 0x62411541c18f82 0x159408582450eca) (w 0xea41e587210313 0x17a400a81c10596 0x1cc01a85d30032 0x39c0c4403580be)) (q (w 0x174c2f480150382 0x17c00c8035019a 0x1e9c162403580e6 0xea41d382bf065e) (w 0x6da0c4c3e1075e 0x19740b6814f065e 0x643e0818906e2 0x5401a853f09fa))) (q (q (w 0xd602f863900e6 0x14ca02fc5130685 0x32c10d407386f6 0x1ce039812d025e) (w 0x16aa065c3cb074d 0x51a046c643011a 0x16ac04683a3047e 0x9dc324408d8c86)) (q (w 0x11ec2d5412d8342 0x37c0a3c6170bae 0x16ac0d087650ace 0x175c00c85ed0c86) (w 0x175c32185ab025a 0xd400c85ed011a 0x4ac209844a81bf 0x19d416c815f0a16)))) (q (q (q (w 0x18cc2fc858d01b6 0x90412187d500f2 0x16ac0d085d70746 0x1822095c0190bda) (w 0xe9c15f832f0dc6 0x4ac30b83cb0b1e 0x1d943ea85670c92 0x642f685ab0342)) (q (w 0x23406f800f0bae 0xd42f6863d0c86 0xedc384408d8032 0x4ae1e5856681bf) (w 0x4b61f0827f0735 0x185a0afc109013a 0x394076856701be 0x37e04680350c86))) (q (q (w 0x626185836f07c9 0x51a0dbc6b90acd 0x6da0a3c03501be 0x37c2eb814701ce) (w 0x23400c80350bda 0x39e1ab860881bf 0x159c30b83b702be 0x3c06680e101d6)) (q (w 0x51e046803501be 0x8b418c8241037d 0xec01c839f0456 0xa3427784e3098e) (w 0x39c33a80b10762 0x182416c81890cc2 0x33431985f90b1a 0x1aa430b85d700f2))))) (q (q (q (q (w 0x642f6864303d6 0x37c00780910112 0xee01a8147011a 0xec07181b70bad) (w 0x17b406f800f028e 0xd60468019006a 0xce414883470ed5 0xb7c166403b8d52)) (q (w 0x17bc1df8556811b 0x39e1da812c81bf 0x246047809108d5 0x602096c34d0675) (w 0xac1b34147863a 0x16f436186388303 0x9401083668313 0x16e405185448043))) (q (q (w 0x6de06d839a804b 0x1e820afc0db02bd 0x28c32f41bf80d6 0x86e34586628383) (w 0x87e147829107a1 0x74210dc0db0435 0x5040f841d18662 0xcec18981b68457)) (q (w 0x107a12ac21f075e 0x8340e8426b87f2 0x746101846508ce 0x9de30a87cd0c19) (w 0x1c24313425584aa 0x91c10d429f8c8a 0xdac1d7870b0bc2 0xb341f0860c859b)))) (q (q (q (w 0xb3612a836b075e 0x105c26181430cbd 0xb0c189856d07ce 0x1b9c0db824b049e) (w 0x187c31285b70436 0x183430d85f30afe 0x86e1b583e10032 0x150c10181c10b6d)) (q (w 0xd3410d838d0c1a 0x1c3c16683af04aa 0x1c3c31341c184aa 0x19ca0e0c1c104aa) (w 0x22c235421b854a 0x17a125c3650ca2 0x9f412086210cb2 0x15fc30d84a304f2))) (q (q (w 0x1ae42af405f8c4a 0x114402f85e0849f 0xa3c206405f8382 0x57c1d787dc84ab) (w 0x1cea02fc05f075e 0x95413542a5818a 0x197c30642c388fa 0xb340af87dc859b)) (q (w 0xb0c39182bb013a 0x11f425083f9075e 0x43a02fc1c100be 0x1374309410f81b6) (w 0xf9c08786170c2a 0xd8c125809d053a 0x43e10e801506ca 0xc4c0db87dd0c19))))))) (q (q (q (q (q (q (w 0x17c00c83af021e 0x8340a5877a821f 0x43c23e815b03a2 0x17e0e0821d00be) (w 0x52087c6710bd1 0xebc1b583e10eea 0x19e4377405f80be 0x1b3c0c0837282bf)) (q (w 0x34606886fa8303 0x147a0dbc06b0d61 0x16c20e0c527028a 0x74603585e70d62) (w 0x492063c7b7018d 0x1e142a9804701c2 0x187c0df85b68497 0x16f41178548837f))) (q (q (w 0x9c60e58270845f 0xaee19d846104d5 0x4b2161c66d0ba5 0xc0414a412d8692) (w 0x172c2e882890ba6 0xebc2ec85d7002a 0x3ec11a428980be 0x6cc0c9815d047a)) (q (w 0x16f40c4814500d6 0x10bc1a542358c72 0x98611b823d04c2 0x8d600a866d0469) (w 0xa562de87090b6d 0x5140ae81bd080d 0x17b42d881d1081e 0x5411a85e90bce)))) (q (q (q (w 0x4b41e882e705be 0x6f610f828907aa 0xe6c189867908d1 0x9741d78237019a) (w 0x192c0df41d1825a 0x12bc08a822f0fbe 0x39c31f422f802a 0x39e0f68145037e)) (q (w 0x16f42db80330b75 0x334073851f0b82 0x6540038741035a 0x44c05f82810422) (w 0x6cc0e38677045e 0x97439e83af03a2 0xa240de821f002a 0xa641e8403387aa))) (q (q (w 0x3ec3c240e7852e 0x4b40af8261085e 0x57e0e5821f07aa 0x6f61a483510f69) (w 0xa24073815f0065 0x39e38485d28067 0x57e02f85cb075e 0xc4c2368517053d)) (q (w 0x6fe19d826b0576 0x74631c81450b79 0xdac1c683e10461 0x6fe00a83af037e) (w 0x8be19d845d04d5 0x87c0af81bf0065 0x18e40db85bc837f 0x8c61f08620836f))))) (q (q (q (q (w 0x10d2073c0e70b95 0x8bc24080c5099a 0x3ec368422f8302 0x8bc138842f0f0a) (w 0xb7c173821f07aa 0xcc0df81bd07a2 0xbd2019c27702be 0x8436c40fb841a)) (q (w 0xd9c153801f0043 0x67c0f8809d0e1a 0x18840a2827d032a 0x95433683af0c72) (w 0x4b41e98015052a 0x1f8a0dfc255075e 0x6fc106c5e1075e 0x8ec0d98188837f))) (q (q (w 0x86c27e816b01ca 0x28c36685490662 0xa5433681df013a 0x1c8c1e783af002a) (w 0x6fc0af82670d2a 0x1e6a0c4c20d0066 0x1e720dfc25f0a2a 0x10bc210879b08be)) (q (w 0xcc423081be841b 0xcec3488392837f 0xb7c21a8167037e 0x9541e9870105ce) (w 0x97c251820d0e5a 0x6fe019818902be 0xa0427f81770309 0x5de12f81130436)))) (q (q (q (w 0x1abc035850f0d99 0x5424284af01ee 0xf3c3918177041a 0x62412f8695037e) (w 0x1a7a0bbc03302be 0x9ec2f041858ef6 0x56403b83e1033e 0xdac1c6811902ae)) (q (w 0xb94174877b02b6 0xf4c11f826304ca 0x5412a812d0e02 0x54423e815f075e) (w 0x3ea0c4c03302ee 0x1a54173838502b6 0x57c0c4825f0f3a 0x3ee019817708fa))) (q (q (w 0x110c21486c50ef5 0x1c8c23e841d02a2 0xf3419482670d2a 0x57c0bb80fb079e) (w 0x11c3c240fb8066 0x1784310844d0aa6 0x604062803500e6 0x11e00a82d10726)) (q (w 0x7ec102800706e5 0xf4c14b80470182 0xcc32681bd04aa 0x63a023c0fb02be) (w 0x8c037806b033e 0x5436781b1003a 0x3dc07c80c502ba 0x99c2a9824b0f0a)))))) (q (q (q (q (q (w 0x3ec0af864d008e 0x1f241f0401d8066 0x3ec00e85cb0402 0x7408283af00be) (w 0x1e4200ec0fb0066 0x740af84d90c9a 0x13ba00ec03301f6 0xf8a011c37906fe)) (q (w 0x1aa2019c2f90766 0x139a023c0050a1a 0x195a02fc2110416 0x64400a406f8346) (w 0x3060dd85d280e7 0x172a07bc3750941 0x8e207cc5e1049e 0x24c0ea40fb84ba))) (q (q (w 0x148c3c587e0820b 0x5de10587c482bf 0x6420afc11702bd 0xa043d881950f16) (w 0x5dc009859b02be 0x57e2cd85b30fb2 0x17c20c0c53703e1 0x16ca0afc59b02be)) (q (w 0x57c12d81770302 0x166c2d987d90026 0x4e302859b0eb2 0x57e1b6836f09dd) (w 0x5de17f82fb09dd 0x606140815709bd 0x18020c4c46f0951 0x13f20c7c309061a)))) (q (q (q (w 0x1e5a070c0e101ca 0x174a072c1fb040a 0x8b20c8c61501b6 0x6840c641b18376) (w 0x6f616e82e2831b 0x53a0dfc28f0435 0x12fc1d6414f817a 0x1d9c1ae42018752)) (q (w 0x9c310420d87c2 0xc0c3b886208437 0x8b633685e4843f 0xbca117c7370c59) (w 0x1aac3034235860a 0xa4367423b82aa 0x1dec26b40298056 0x72c36881790476))) (q (q (w 0x7dc2a981e502aa 0x127c1b9402b8396 0x4d421e4155800a 0x1de08c807682f3) (w 0x46614883250b49 0x8ee14d83850549 0x4b208cc2990231 0xa1c0a3412d8522)) (q (w 0x92e2498034828f 0x11a0dfc293037d 0x82c00340478186 0x98c3bd40c38422) (w 0x1a540a6424f84ca 0x80c00c414d84be 0x80e0cf827c8033 0x9562a080a30b69))))) (q (q (q (q (w 0x40212dc4cf0a85 0x96c2db40ff81fe 0xcc40e7846a84b7 0x1884136862484c3) (w 0x14ec37585e884c7 0x9ae2f085e70bda 0x9b6321865d0935 0x60e3e181830d09)) (q (w 0x2520d4c1a904f9 0xbac08542718176 0x9ee027810284ef 0xa1e1d483370759) (w 0xa2616280190025 0x174a148c3010bd1 0x4a423542938602 0xd941d385ad0112))) (q (q (w 0x944196869d0596 0xb4c1428750852f 0xbf43a1429985de 0xa2214fc3e107ca) (w 0xaee1b583710f02 0x56a02ec05d0e35 0x12ac2da415b88fa 0xb2e0ad8184858b)) (q (w 0x1892101c2030bd1 0x143b0409b8136 0x8e40e38180859b 0x18c3584181846e) (w 0x2b43d5416182c2 0xfe40f28184815b 0xd920c2c7c302b6 0x16da0e3c327070e)))) (q (q (q (w 0xcb438f42d18df2 0x60e0c1818485ab 0x14a20c2c2590f25 0x1fa434e42d980b2) (w 0xf7c223818885b7 0xb7e370856685bb 0x13dc272813b0109 0xdf43dd86010a06)) (q (w 0xeec1de82df06e2 0x128c2ac8561091a 0x2162af856708de 0x106c20c81d90371) (w 0x10ec237849909ca 0xf6c0c48439051a 0xdf42ac85510ac2 0x2142af856706ee))) (q (q (w 0x62416e84968313 0x159c237855f010a 0x121c0f48468810b 0x16dc3c685428313) (w 0x42402b82268373 0x1ec402f4057821a 0x68c3d0405f822e 0x642df86410c76)) (q (w 0x17c29580590a56 0x19ec2df40598b52 0x1ac02c854b0032 0xab430040598b52) (w 0x1c2406e834105a6 0x1ac18087370e7e 0x2bc08582270c82 0x17dc2c4806b021a)))))))) (q (q (q (q (q (q (q (w 0x175400c85bf0c5e 0x16631185a900b2 0x1642f5866d0b51 0xec417e84ee80b3) (w 0xcc01183e107ca 0xa360cd827c80bf 0xb761d7874d0e7d 0x354084807f073d)) (q (w 0x16602c864080ff 0xb7e26a87290759 0xf9408682ed06bd 0xddc0ed868885c7) (w 0x127424c8171055e 0x1f3c13c41db84f2 0xecc30042af8212 0x54402c42e78762))) (q (q (w 0xba635a805882a3 0x5e200dc01b00b1 0x17020bcc01902ce 0xb4616883eb0df2) (w 0x5fc06684b508da 0x4c1408181042a 0x640bc825f0d2a 0x854168801282ff)) (q (w 0x13ac2db41818032 0x33434c81b307d6 0x60600c80130302 0x6060c0846d0295) (w 0x6042e084f50a59 0x6400a8013042a 0x52a0bfc17f022e 0x5e40bf821908fa)))) (q (q (q (w 0x4d600c81350262 0x167c30f805d0a49 0xe840dc405d843e 0x5e600c85fc8297) (w 0x29e2a480a70b79 0x4d609a84ff02f1 0x114c0bcc46b00b1 0x1620bfc31307ce)) (q (w 0xb3402c41818cfe 0x86619680588373 0x16212fc46900b1 0x117402c42cd8cee) (w 0x75622881d485a3 0x162175c47d00b1 0xccc02c42f38906 0xbee198805885eb))) (q (q (w 0x16217fc46100b1 0x11440e941cb8396 0x73e0e7805883a7 0x1620e6c1cd00b1) (w 0x11441f643038d92 0xc3634280588613 0x162170c2e100b1 0x1bdc02c430f8902)) (q (w 0xc5e37280588623 0x16218cc59d00b1 0x1e0402c431b8696 0xc7e3bf8058863b) (w 0x162193c4510c6d 0x122402c43298c32 0xcc63d28058865b 0x162199c4510f05))))) (q (q (q (q (w 0x1ef402c43378f86 0x75e22881d68673 0xea19dc37300b1 0x24402c403b88a2) (w 0x7600e80588123 0x162128c25100b1 0xac02c43418c9a 0xd0e22887388057)) (q (w 0x1620aac15500b1 0xa402c43478d2e 0xa1e22882868053 0x162165c2cb00b1) (w 0x56c02c4297852e 0xaee15d805882b7 0x162130c26100b1 0x62402c4185830a))) (q (q (w 0x60e0c180588313 0x1621a4c47f00b1 0x71c02c434b87ae 0x4162288104838f) (w 0x16216dc2db00b1 0x1474039405985aa 0x43e08785d280e7 0x1e1a16ac1110d49)) (q (w 0xf842db434d8616 0x1321abc3af06d6 0x1a4c009404d851e 0x82c108800a851f) (w 0xd7605f85808017 0x179a1b1c4a308f1 0x113c03982350806 0x14841828597033e)))) (q (q (q (w 0x244045833080e7 0x12ca048c31105d2 0x1d5a11ac31d06d6 0xd2c12f82b3069e) (w 0x15c4044808f06d2 0x9441d38049046a 0x1261ab82190b72 0xf84384837902e9)) (q (w 0x77c2c9408f87c6 0x126024834b013a 0xa84035876d0b6d 0x4c2dd85bd0b26) (w 0x21c0ea42358092 0x40611b810103c2 0x1c620f0c2bf0dc5 0x9a609c834704d2))) (q (q (w 0x52159c34d07c5 0x158a116c62d045a 0x8fc1378229019e 0x16e413486950376) (w 0x8b400c814d0b9e 0x5360998139026e 0x4cc0a684db0b21 0x15ea137c139026e)) (q (w 0x44c080831f09d6 0x642dc83fd07ee 0x9740bd81b301d2 0x4e409b8133045a) (w 0xba401281ee85d3 0xefc2b1817b0366 0x9bc3088709075e 0x164411680190b72)))))) (q (q (q (q (q (w 0x4e409b8133029a 0xdac11740258c5a 0x1394314413387f2 0x9a40998635064e) (w 0x8b400c862d004a 0x68c3d14025829a 0x96012861c8267 0x97a09bc1c50c91)) (q (w 0xd4c04c84910cfa 0xa6a04cc10301fa 0x9433340fd804a 0x36012800c8207) (w 0xe12003c025000d 0x941704139804a 0x5ee01283c4829b 0x14020d1c025071d))) (q (q (w 0x9435d41c5804a 0x8be01286cc845b 0x181a134c0250661 0x94025426f804a) (w 0xa6e012839c8097 0x8ea061c0250185 0x94165423b804a 0x2e012800a8597)) (q (w 0xc8a012c0250121 0xd8419e80830b16 0xdc03382a10e0a 0x60a01bc10d0212) (w 0x7a412f4083875e 0xa0c32785f28123 0x1eca0f4c5f5050a 0x3640854245848a)))) (q (q (q (w 0x81c003428380c2 0x65c0cd84c8850b 0xc9409683a685c3 0xedc0f482b2825b) (w 0x6960d281a704ae 0x7a403480630979 0x1bb401e814280c7 0x13cc031819303d2)) (q (w 0x7b413e807d03b2 0x16142de81d103e2 0x18e13c866d0c56 0x43413e818b0f51) (w 0x7f414240698166 0x62e132823880fb 0x160a0d3c2cf01f9 0x7f608d81210816))) (q (q (w 0x95e141814305cd 0x7a41f283e105fa 0xebc2d3862084cb 0x1ac132810c850b) (w 0x16f41b5862b0b0a 0xace00a86210c2a 0x87c322811706c5 0x185431083e50e16)) (q (w 0xb643d042cf86d6 0xa040ca80150c72 0x642de825d0226 0x3ac07684fc8503) (w 0x17a4087827885b3 0x6435c85e8821f 0x38c2b280eb0ba6 0x130c0a0871085d3))))) (q (q (q (q (w 0x1d8c0578039097a 0x6c412682490212 0x161403c81bb0452 0x3ac2e980cd0c56) (w 0x16f431c80e30aca 0x6e201cc1e905d2 0x1be430240798112 0x16f406680790113)) (q (w 0x188201cc03905d2 0x9b40c08645011e 0x11b41a880fd0552 0x2ec045854904be) (w 0xebc36d862b04d2 0x7a417a8039074e 0x29c013820c80f3 0x9e03c86050072))) (q (q (w 0x15e0f48057031d 0x83c0ab817d0f2d 0x444018807500e2 0x1c840bd80570a52) (w 0x42417b836d00aa 0x16141f183e1021a 0x2cc2e983af0c56 0xe9c03c86050c42)) (q (w 0x188401382f50072 0x2cc10640278b7a 0x5b431086050072 0x169c321405580f2) (w 0x97c12382a280af 0xbd400c81cd0bd2 0x9c02a40718c8a 0x1c42e940278b7a)))) (q (q (q (w 0x60401a862080ab 0xe9c1d7800500aa 0xbd401381cd0072 0x5e4219823c804f) (w 0xeb40138005059a 0x9e004803905ea 0x86c1af82ed07c9 0x18142a480a5021a)) (q (w 0x82432140558c42 0x3fc12383af07b6 0x159406581110c8a 0xe400a8203048a) (w 0x174c04980870366 0x642f481c3004e 0x18841d7805680e3 0x9c0ee81d280af))) (q (q (w 0x86c1f0407180e2 0xe41d383af0c42 0x16b435480710126 0x1c604980050012) (w 0x8ba03cc0630029 0x1b6c35f80050b5a 0x1c401c80930012 0x72425885bc810f)) (q (w 0x1c604380710c0a 0x1e5c1c882170a91 0x17a400c82590b7a 0x1814310823f04f2) (w 0x10c41d640878626 0xe411c80930072 0x242d686a8811f 0x23c11b4093800a))))))) (q (q (q (q (q (q (w 0x5740db408f8072 0x29601c8047047a 0x152410480570d7d 0x181405985ff0b7a) (w 0x15e00a81df014a 0x18141d482bf0ea9 0x190a052c01500d6 0x4c40528285010e)) (q (w 0x15c1978605011e 0x79404740578072 0x21c3ae8796810f 0x15e038803900ae) (w 0x9c02b878f0ba5 0x392043c6050166 0x44401881950292 0x54036820304fa))) (q (q (w 0x642f48009000a 0x80c02782d48063 0xcac00a803101fa 0x2e40878097012a) (w 0x15404385bd0032 0xc603880570072 0x43c06582b10c89 0xcbc01c80190bd2)) (q (w 0x15602b85d30062 0x16f40dd84cf0a91 0x25c3908578810f 0xe402a808704e2) (w 0x1c401380570ba6 0xf82013c031065e 0x1401a40318cde 0x191201cc2090c42)))) (q (q (q (w 0x9c30a81810e16 0xdac17d8621039a 0x18840028035061e 0x15436e860480ab) (w 0x16f201cc0390a92 0x95a02ac0390112 0x18ac2c286ff03d2 0x188432181090c2a)) (q (w 0x8c401c85bd004e 0x1c605d836480af 0xbec02b836b0cba 0xe34038405780aa) (w 0xbec02b86fb0a92 0xe601c85bd00aa 0x131a02ac1e90989 0x7a428c405783d2))) (q (q (w 0x21e0f4843e80e3 0x1802044c1e90781 0x7a4277408f83d2 0x25e0f484bc812b) (w 0x1cca052c1e90981 0x7a422a40a783d2 0x38e0f484e08173 0x50a072c1e90279)) (q (w 0x7a408f40ff83d2 0x47e0f48226821f 0x2098c1e902e9 0x7a4011400183d2) (w 0x4f60f4815e8047 0xa7a0a1c1e902ed 0x7a402f414983d2 0x55e0f484ca80bf))))) (q (q (q (q (w 0xb9a0afc1e903b5 0x7a401b416d83d2 0xc61338030806f 0x19140188703066d) (w 0x7c2018c70b072a 0x5d62de801503a2 0x9a20bbc6b70855 0x19bc1cd417985b2)) (q (w 0x1020bdc6150856 0x44c14080fb01e6 0xd9c15382b702f6 0x5e435482cf0626) (w 0x10639a8621030a 0x19bc0bd827f07c1 0x540e881f281e7 0x3442b286b70366))) (q (q (w 0x16f402085490146 0x6439a81790c2a 0x38407986208083 0x10639a81790082) (w 0xb3401c80cd02ed 0x1cd40bc804109fa 0x10617286308073 0x14a408b81bd04a2)) (q (w 0xc7402c810300b6 0x7e10c8369003e 0x7c068c6fb0a91 0x6d401c80190b7a) (w 0xe4002800301e2 0x1c741cd401f819a 0xd8c32283b5059e 0x188430a81130502)))) (q (q (q (w 0x7c07481b501a2 0x7e06680190b7a 0x974089827b0501 0xd94189801d02f6) (w 0x71c07e8621059e 0xe400f81bf017e 0x1524051817481a3 0x34606880190b7a)) (q (w 0xe9c1b583af0461 0x7c0688219063a 0x1c0c1d3401f8072 0xe618e836b0432) (w 0x3460e580c503ed 0x1c1c32282c70459 0x1bec2a481bf0206 0xe406680e90aca))) (q (q (w 0x16f418e836b0c42 0xe610c86cb01a2 0x86401c86e909f9 0xd403c4039804e) (w 0xb4425040d18bd2 0x2e40b58437086a 0x18ac1cc82bf0582 0x19141da84930626)) (q (w 0xad406880310306 0x185427e876b0552 0xbec00e801f0c42 0x2e601c836706ca) (w 0xd9c05c802900f1 0x1fa00fc01f0bd2 0xa0c04b80d504ee 0xf941f082fd02da)))))) (q (q (q (q (q (w 0xdac2c2862b0022 0x188401c8615003e 0xc401a82b28053 0xe430a801f06d6) (w 0x5439780290c42 0xa60328056803f 0xe9a018c2230215 0x98401240398432)) (q (w 0x1e6398813c804b 0x174c12080ff0985 0xb7a03fc5850c56 0x36402b40b98602) (w 0x30606085bc81a3 0xbe417882d307c5 0x177c06d85c481c3 0xab404b816c81e3))) (q (q (w 0xe5c17782f1002e 0x2da00bc28301aa 0xddc0474097814a 0x29614180ff04ca) (w 0x90412181530355 0x2de13c827d03da 0x1592079c0bb06b9 0xc6a042c569010a)) (q (w 0x6e207dc129024e 0x4bc07d40ff8176 0x49e220830c8227 0x4a608487470735) (w 0x422033c06701c5 0xd64053412f81aa 0x3b402540a78156 0x7cc0d9817e8097)))) (q (q (q (w 0x187a055c14509a2 0x1d4a0a9c70505c6 0x51c030810b007e 0x2c439882fd084e) (w 0xa8438283e107ca 0x51e332860c8163 0x1c22013c02709f9 0xf9203cc0a700f2)) (q (w 0x9f403940a78616 0x1ce00a819f0406 0x5b601b80b30469 0x5d61f480570a09) (w 0x2920bbc7690c65 0x17342eb85af0dfe 0x692019c5cb0066 0x9e40f7837703b2))) (q (q (w 0x173439b803304fa 0x1bcc2d785d70ae6 0x79a052c5cb0602 0x8c0a4417985f2) (w 0x175c2d385ca8047 0xfc41f986f082f7 0x2541bb814882fb 0xa2204ac1790dfe)) (q (w 0x334106414984d2 0x6342c2417f8212 0x19c084411b8236 0x2a402b4067821a) (w 0x190a033c067015e 0x47c27941818cda 0x61608582230d06 0xea20c6c0390511))))) (q (q (q (w 0x4ae06680cf0256 0x6420c0c1810029 0x63e00a86ed0cda 0x36c08f860f0985) (w 0xddc1be8086833f 0x17340738737034b 0x60425185d30602 0x13ec0c240e78ba2)) (q (w 0x92c008801500d6 0x35c03f41858c56 0x2dc121814100b6 0x30413c82af0e22) (w 0x18e40c280630b7a 0x1c2202dc5850c56 0x5f41808737034a 0x60409f805a80c7))) (w 0x41c3a9405b81ce 0xea418982bf06c2 0x33c2af83cb0196 0x3fc2a1019a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970916779489044348943),(3,98967590600839),(5,106114416058507),(6,98967590600851),(7,1116972981198831736),(9,14362787926),(10,46),(11,247617327739705983947015208987),(12,1581239),(13,4612199482117329485883),(14,121510666362994),(15,118210050277488),(16,547234787291420557866320330887),(17,15053106169082507001881),(18,8338914727844826472562),(19,120405785362544),(20,15089648340169805389834),(21,842273745968218226),(24,292766414593712142),(25,74960263824607592638070807),(26,136351723864161),(27,4206321569051258929174),(28,990912328974418034),(29,8043748772530420236403),(32,8154384206473894936712),(34,981884780365078567),(35,14429905043),(36,986406528108871734),(37,9335038892432046751883),(38,136354006147224),(40,1134992874514653265),(42,1823976541990764550),(43,1841990940500246534),(44,986406525491798130),(45,9335169496266920697921),(46,9664462935),(47,1837523630058856473),(49,558512881831567457),(51,1842004686878818314),(52,47833118335023),(55,62125561430033),(56,1842020078632157194),(57,12886081550),(59,515041091276016255618669183112),(60,2292159902540230871918049751220247),(62,136901479989383),(63,76472638228453124100022299),(65,1139547609418842205),(66,1135043456009134108),(67,2515318406498269078399538766151752),(68,307039356319764441765379637276),(70,121510666264714),(71,1747451636638908488),(72,9150580471538992431218),(73,118211594313875),(74,1837537375564890209),(75,212942008510136900825406062598),(76,23021416366234767603445686192931508802038426337394),(77,16643981400),(82,74960263824619689480822842),(83,62128917250121),(85,3800421137985172791318),(86,391845606865551379),(88,34760417793613067897724962),(92,986403774699151374),(97,106114416058503),(99,7969961829223347151000),(101,1139531116342124698),(104,15089846498554013696006),(110,5369282607),(111,9298023790046486437952),(112,6510190606),(113,1842004685469474822),(114,1010190205586511094408360329226),(119,544997684231667760),(120,981890284365807643),(121,968358042658750560),(123,1121530462131118290),(124,105565599793248),(125,76171477031510404481728626),(126,14228750536),(127,118207768846450),(128,544750443698991235197847158899),(129,119311441690777),(130,950359589014364275),(135,247605841542286926641138581510),(137,9298275986130812846194),(140,1139531116678127770),(141,35737282363427),(143,1751932692922064902),(145,103366643605651),(146,94018043199622),(147,1139547609688023154),(148,972895723186774042),(149,76473708662085232359858203),(150,120410953392282),(151,6107086867),(152,309520072802634976027696832584),(153,508963386433069073),(154,139102583791803),(155,1135043459901522009),(156,136903762043084),(157,23757373539),(158,15052993577442018517068),(159,925761),(161,1837530777085706321),(163,119859250462747),(164,8080511658487937122390),(165,819738701508304943),(166,9335174018015335997554),(167,824242854582894678),(168,1139547610090487922),(169,5906292758),(170,102816619323506),(171,247607655078558773777759690758),(173,1139547609419292786),(175,20106683054462959648310731288229511202),(176,463903200903553035),(177,1819486138248028170),(180,9150553451042148909206),(182,66195403752210766001528866),(185,986399379404103768),(186,4206303523861793161222),(187,16643825752),(188,8389402701),(189,1116994968343994426),(190,7584129121),(191,986341650614378518),(192,16643981377),(193,1139547609688113266),(196,614085060385566118166249226354),(197,1139513521673158810),(198,8117553783015513931862),(199,14631256129),(200,119859250593819),(207,539759690702924679678257225734),(209,136903761952921),(211,14228717645),(212,7583834129),(223,118210990121095),(224,819734300173066256),(226,98968060395688),(227,968391028141899890),(231,102816350888050),(232,100063074705447),(234,819754100241612915),(235,76171477202652686336131132),(239,385046),(240,914292853676187735),(241,136353804386393),(252,1117010367815032890),(254,712739),(255,563016481593237607),(256,9298145413631751454874),(268,120410953375858),(271,1179729),(277,56628540153878),(278,1139531116342493384),(281,1139534965237194939),(285,9187446939189165613191),(293,100614307520609),(295,1139535512979595432),(296,990912328974811250),(297,123617277192009961460531234),(298,981884784526180375),(301,100065759461426),(305,16643948640),(308,986406526230118514),(309,136352327991360),(311,98967590625448),(313,138555109040224),(314,62128917241870),(323,8080637785666051260531),(324,14362820694),(326,4362461225),(327,117659958435854),(328,105559626489920),(329,102261091606586),(330,12214566966),(331,990912329042026610),(332,30226576990133590665265222),(333,8043622688235273388188),(338,972895730502393991),(343,35738087776278),(344,8389140539),(349,66195551420748845068066905),(353,102258943934511),(354,981886985562406939),(356,1135043455740772441),(357,9335174016363585175666),(365,76171477238713925323776114),(366,8080367520756315955214),(368,123616354697173141394153506),(373,139104933027954),(377,139104664330354),(378,120410684416114),(383,134704335839346),(385,986406529451376754),(388,1859699),(394,120960977617101),(395,1017933926738862194),(396,846779544618819698),(399,1099002568590942322),(400,12470404365078758055954),(404,1139547610761625714),(406,846779546565189746),(409,129755929460851),(410,139104932790485),(412,990912327095312498),(413,842273745699651698),(416,1139513522344271986),(417,6899902032168378056819),(420,986391135013396594),(421,986407080079573106),(469,9335169514413695000733),(511,139102986395821),(520,123616834470152191827386402),(529,5838921775),(594,66526963753040),(600,712759),(616,463924643527843887),(617,1751962934190071846),(618,1269774),(626,66528239034471),(632,8389140533),(639,1139516821147582617),(644,463901001410535466),(666,1139531114798727325),(667,117659959230487),(671,1269807),(696,819735405792378934),(700,26),(704,80273610948704),(714,116005389664343),(716,5838675982),(721,6107144206),(723,66526963794007),(766,14362787992),(820,544999334170386520),(821,119859250511899),(822,7583834159),(832,1139540462862344379),(833,3154403342),(835,1134987379708313724),(839,1117010367546597430),(844,1139516821147631770),(852,118211594076294),(853,12550840474),(856,463901001343385614),(857,463924642386993199),(859,869297544366366874),(862,986406529451647123),(864,100062068351030),(867,1139544860908855483),(873,869297544030929050),(875,139102919434394),(877,120410617782426),(884,120410617634955),(886,385050),(889,68725987041360),(892,5838921754),(895,8120967241),(899,68725987016733),(900,7584096348),(901,68725987041368),(904,63225878470694),(907,6845898840),(914,22),(917,66528037625944),(923,7584096344),(926,103366643654795),(927,62128917135374),(928,106115422855322),(933,8043645175991806591040),(935,68725986951197),(938,61578490232846),(943,9150566928848098377817),(973,1139516821147631786),(974,1139544861982597307),(976,463901001410535438),(984,869297544030847121),(991,7516905543),(998,14831984737),(1000,9298275989428407902297),(1007,136349643186268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2570162,get4 s2570162 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2570162 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x104421b81430891 0x11cc238823f0976 0x9f413c83cb08da 0x186c2bf80f904c6) (w 0x63c0c0861f081e 0x4c202dc05b0c42 0x1bcc38586ff06ee 0x7fc2e840b7876a)) (q (w 0x3062eb85d30bb2 0x18fc32480630c89 0x9cc02d80c10562 0x18c2f0405b80b6) (w 0x16c2f385ed0bd2 0x179c27285e88183 0x16c2f680c108de 0x175c031819080b7))) (q (q (w 0x1c22031c5cb0ba2 0x7b200bc301002e 0x884057819f0282 0x9e415781710482) (w 0x30606d857d04fa 0x23c0e381bf034d 0xdf43af8289029e 0x1854395837106ee)) (q (w 0x92c0018011023e 0x304162860f0afa 0x51c06d86170c26 0xe2031c05b00c6) (w 0x175c39581f90f9a 0x16c2e885d30b96 0x190c0f086248183 0x159c1e580390512)))) (q (q (q (w 0x33431e86490256 0x16541d340e7819e 0x32c2af40f9875e 0xebc3848564823f) (w 0x32e10c80390196 0xaac04483450935 0xb5c1d3831306b6 0x12942d38177075e)) (q (w 0xe54065828906e2 0x33406080e7019e 0x187a044c05b00c6 0x16c10c828900fe) (w 0x22406680cf023e 0x1fe03180cd0182 0x4440c480430131 0xc0c05d80350d0e))) (q (q (w 0x14bc10c803904d2 0x6a409b82c90576 0x189c322863f0e56 0x33c073807f0ad2) (w 0x33402d80630182 0x9a4062824a8087 0x274059814880c7 0x10e021857880ff)) (q (w 0x1c241b583af052d 0x6c31240898e6e 0x175c02182470c2e 0x4402b401b80b6) (w 0x2660a3824b012a 0x15cc2e480d901aa 0x183c04c40bb8b9a 0x36c06b80d30afa))))) (q (q (q (q (w 0x10c00d85790176 0x8ac24a815e8133 0x1c2c37980b702f2 0x9f40a38033014a) (w 0xac42e485730b9a 0x29615885d1058a 0xac42b980330b91 0x26400d80a50212)) (q (w 0xdac094401b8086 0x172a019c3b50e16 0x5ea031c5d700c6 0x3342e881f901f2) (w 0x6c06680630512 0x10c158857900b6 0x434040800080c7 0x128c1ec80f503de))) (q (q (w 0x4b404e85af0ae6 0x86413480390db6 0x16c00d83950086 0x5fa000c0cd00c6) (w 0xa2405985cb03f2 0x16bc00d80010103 0x1552000c10900c6 0xb1c38382510792)) (q (w 0x14e41b581030b96 0x404e80a30696 0x16bc00d804300b6 0x6c2d7808100c6) (w 0x602182b100c6 0x22400080f10af1 0xa2400085e900b6 0x17842f68291094a)))) (q (q (q (w 0xb5c04340018002 0x49c09c401b8516 0xb0c00a40438306 0xdac04185d880b7) (w 0xa4c39b86f307c6 0x2c2031c5c90ba6 0x2840ab4081827a 0x66c0cb862b0a92)) (q (w 0x77c34180310342 0x54104806b0dda 0x1cda018c05b0002 0xa4c150803700f2) (w 0x7f42e685d10ba6 0xbac0a680f6806f 0x4fc2de40798432 0x21e0e887108107))) (q (q (w 0x16c00a827d0342 0xa2202dc0310106 0x16ec2b7804902da 0x6640874083872a) (w 0xcfc1904099833a 0xf8a052c45b08ae 0x1c4200dc3070036 0x29409d80b1828a)) (q (w 0x1a0c071850509f2 0x2bc1ca80d3020e 0x540dd81df0166 0x1c42052c0150dda) (w 0x5400c80db008a 0x29600a80a50dda 0x26611280990a11 0x1bb4066807f03bd)))))) (q (q (q (q (q (w 0x1ac411281ec80ff 0x64022866b020e 0x19404c40b781b6 0x183c05b810d03e6) (w 0x35c3358191008a 0x5d2022c01901b6 0x11437640658242 0x11600a80a500fe)) (q (w 0xb1403582dd0e11 0x29a03fc015019a 0x1fc376409986fa 0x16dc00c85bd002a) (w 0x202022c019008a 0xdc0c6407180e2 0x1c2400b83af0b92 0x174c2b985cd0e6e))) (q (q (w 0x5140f84017819a 0x5bc02a8162806f 0x41c35887a1007a 0x1bb401ec0a9015e) (w 0x42c01f873e80ab 0x15400a406180c2 0x1142d785d10ae6 0xa62022c7250032)) (q (w 0xc0438482a102fa 0x23a02ac36f06da 0x26439583770036 0x2d405583608037) (w 0x13440b080ad00ca 0x1f42032c1450542 0x1aca03fc3e50e9e 0x11400040818f7e)))) (q (q (q (w 0x103c269801a8003 0x22402a80128037 0x10c03c801c80ab 0x171405885e68087) (w 0xfbc22b4079808a 0x19b403c408f87ea 0x1e404385d280f3 0x1942f3407983d6)) (q (w 0x18e2032c0450b8a 0x4c032866d0102 0x1e40a883e70086 0x196000801503d6) (w 0x1e6022805b0b89 0x1bcc1dd806701c9 0xa440bc870900c2 0x179c2f085e90bde))) (q (q (w 0x194022857500c3 0x16c03c81bb011e 0x2240094067808a 0x174c00b80630df2) (w 0x19c0f580010b96 0x15d42f180608003 0x1cda00bc065008a 0x189c31f864500aa)) (q (w 0x63c0f582b1072a 0x400b806700ca 0x17bc148874a8003 0xa741b340178bc2) (w 0x16c2d8405586d6 0x63a02dc001008a 0x402285b10106 0xa741b382888003))))) (q (q (q (q (w 0x37413a809d06d6 0xa4403581df0e6e 0x5402285e90bc2 0x16c02280318062) (w 0x16c018800080b7 0x92c2c04001808a 0x11610e80008063 0x202dc3ab0001)) (q (w 0x5ac000406182ce 0x196076800080c7 0x2033c0eb0001 0x974000407981d2) (w 0x20e11b80008103 0x2043c23d0001 0x5940004089839e 0x26627f8000811f))) (q (q (w 0x2052c73d0001 0x1d0400040a78466 0x2ae1ff80008153 0x2056c6810001) (w 0x1b4c00040af8632 0x2d629a80008163 0x205bc6ab0001 0x48c00040bb8dd2)) (q (w 0x3163ce80008183 0x2065c32d0001 0xce400040cf8f36 0x3563d8800081a7) (w 0x206bc33b0001 0x1b1c00040db8536 0x39635b800081c7 0x2073c24f0001)))) (q (q (q (w 0xd0c000402b8056 0x3ae34c800081d3 0x2076c3490001 0xd0400040f1826a) (w 0x3de080800081eb 0x207cc6bd0001 0x55400041018316 0x7e00f8000820f)) (q (w 0xf2000c04b0001 0xb6c07d403d808a 0x9610c8025062e 0x170a007c031001d) (w 0xc636085b50de6 0x7d408480cd010d 0x168c12a4045813a 0x244069404b821a))) (q (q (w 0x1bc0e0409185ea 0x1be035819303a2 0x3c40ea81050125 0x14403f409381d6) (w 0xf7c0a540518fbe 0x1aa417b801303c6 0x56408283af00ea 0x84407280c101ee)) (q (w 0x240368081022a 0x18400681af000a 0x75a004c15d00de 0x134010400d80a2) (w 0x3414382010752 0x394017823f010a 0x18c0ea81250106 0x1bc10881af0862))))))) (q (q (q (q (q (q (w 0x9bc00a815d0126 0x5cc0a5400d80c2 0x8607c801303c6 0x214010806b0095) (w 0x9bc108800d0012 0x24c00a80610862 0x184109826e8013 0x78c0a940098012)) (q (w 0x1aa400982110a6e 0x3a400280870116 0x2a404381c5020a 0x84c0e240058012) (w 0x14ba006c0a9010e 0x862e1863f0266 0x16004800d0009 0x26086803d0215))) (q (q (w 0x179c2ba800d80d6 0x19b400a80050b62 0x16140064005802a 0x1400a86390b7a) (w 0x3633685b0800b 0x1ac004c6830011 0x14fc05b8004805f 0x342de4005802a)) (q (w 0x47408d8574801b 0xc601885b68097 0x152026c05b0169 0x77c39b80dd013a) (w 0x17a42f080518602 0x6103800080ab 0x4028c0510b01 0x29c09c83350476)))) (q (q (q (w 0x16e00a80470612 0x2ac221808d0665 0x11c028807d00c2 0x18c022803a80a3) (w 0x11c02d80510006 0x4013403b802a 0x605381190476 0x430a80d100bd)) (q (w 0x1bb404f80a1019a 0x1ac3108549021a 0xc2401d862b0b0a 0x600a80050412) (w 0x64013c66d00a9 0x11600a80050077 0xa3413c82530045 0x1914310854901c2))) (q (q (w 0x114315858500d6 0x64104800100aa 0x52000c005002a 0x6fc03b40238076) (w 0x14c15282b9057a 0x13408c86d701fa 0x25a001c0030032 0x1ec06c805700be)) (q (w 0xc03081008077 0x334008803b0c2a 0x1bb40398035032a 0x17a4310810d04fa) (w 0x114315858500d6 0x54002801903d6 0x252001c00106aa 0x190c13e84f105c2))))) (q (q (q (q (w 0x8c31586450c42 0x400180550096 0x600280150032 0x1ac2f082750bb9) (w 0xfc03840038bd2 0x18e43aa80e10216 0x18ac03586210c0a 0x6402580030cda)) (q (w 0x60008005002a 0xe00080430bf9 0x10c03e80c901ad 0xc00080f5020e) (w 0x15242cc86048007 0x9ac09f801f00d6 0xaa002c001002a 0x77c085809d019a))) (q (q (w 0x540358001002a 0xe00180048023 0x37c00b80790071 0x7c2f08709075e) (w 0x19b400f40058002 0xc00280150002 0xca001c0110bfa 0x1ac05c4005807a)) (q (w 0xc7a00bc0150c3e 0x8e07880c50842 0xbcc0b4809d006d 0x8640248023002e) (w 0x3c4021801f002a 0x8e00180010032 0xdac38b86690135 0x6cc17f80c704b6)))) (q (q (q (w 0x38c212846d019e 0x10c011801d015a 0x40788019003e 0x28c39240238006) (w 0xcc01785468067 0x1240184033802a 0xc01180190066 0xc00c85fd0002)) (q (w 0x8e01b80148007 0xca2019c08f0161 0x56c16580e70886 0xd60018001041e) (w 0x2ec01bc7cd01e5 0x8641a5801f052e 0xe60008003071a 0x4a01dc0df0e11))) (q (q (w 0x3401c803d8962 0x824001400d802a 0xdc14b400d801a 0x86405d80030696) (w 0xa7435940378002 0x44c1f380bf06d2 0xe2c163822d004a 0x2ec00b80370206)) (q (w 0x410c801f01fe 0xf400a800d0006 0x68436080ee802f 0x16dc2e085bd0b76) (w 0x3400a80170b62 0x178401d85e8802f 0x3d4065823f04f2 0x7ec015800700f2)))))) (q (q (q (q (q (w 0x41c00780bd040a 0x4006801701da 0xf1c18a40078006 0x86400f80370206) (w 0xa52006c0030002 0x68c09383af007a 0x40a88035071a 0x9c00f400f8006)) (q (w 0xc200bc0150002 0x3c0038017007a 0x4f406c8028801f 0x424097810d060e) (w 0x177c05986f30e16 0x16c42f085e90bde 0x6a00bc5750bc6 0x17842f685e7028a))) (q (q (w 0x5400085e30b62 0x3e09f84a3001e 0x7c2de80690025 0x6e00a80010bd2) (w 0x5c00980050045 0x17842f385df0bde 0x4fc00a85750b62 0x44003801b001e)) (q (w 0x1e0178612800b 0x3400e80ab0131 0xc00280f10002 0x194019800a801b) (w 0xc00280010226 0xc10a80048017 0x40c0208314801f 0x44c01b8059005a)))) (q (q (q (w 0x86407f80bb003e 0x1408b800d0002 0x2ba008c00f0006 0x5e00080890122) (w 0x6e00180c30009 0x2a400d80170015 0x45c06a400b800a 0x15c200bc0050006)) (q (w 0x5400b801b0846 0x19c00280190026 0x3c008800b00ca 0x135436d400b801a) (w 0x86400f80370206 0x5403580030002 0x16f434787368023 0x4c02e800f0962))) (q (q (w 0x1400c800b0022 0x35410580da8017 0xc00281170422 0x11140c340118016) (w 0x13c00d81ad00c2 0x2fc0df81c701fa 0x4404080a50226 0x3c001800101fe)) (q (w 0xc401e8005001a 0x1400c800b001a 0x24379861e8007 0x400f8021000e) (w 0xc018821f00d6 0x64006800b002a 0x34018828f000a 0x6400a806b0016))))) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2570162 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 Z1426 92),Z2598,Z4117⟩,⟨(R u1 Z423 1),(R (R Z1656 u95 95) u128 128),Z2995,(R u1 Z423 1)⟩,⟨Z720,(R u39 Z2019 39),Z3771,Z720⟩,⟨(R u82 Z1119 82),Z2242,(R Z4000 u112 112),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1453,(R u119 (R u117 Z2727 117) 119),(R (R Z4137 u112 112) u120 120)⟩,⟨(R u15 Z517 15),(R u39 Z1763 39),(R (R Z3118 u123 123) u128 128),(R u15 Z517 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2086,Z3903,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1191,Z2307,(R Z4026 u87 87),Z1191⟩⟩,⟨⟨(R u65 Z226 65),Z1501,(R u117 Z2787 117),(R Z4162 u120 120)⟩,⟨Z548,(R u39 Z1854 39),Z3319,Z548⟩,⟨Z926,(R u34 Z2128 34),Z3930,Z926⟩,⟨Z1262,Z2354,Z4048,Z1262⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1532,Z2948,(R u39 (R u15 Z315 15) 39)⟩,⟨Z650,(R u98 Z1937 98),Z3546,Z650⟩,⟨Z1037,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3953,Z1037⟩,⟨(R u82 Z1322 82),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z4070 u112 112),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1430 92),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4122⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),Z3004,(R u65 Z443 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2026,Z3813,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1132,Z2257,Z4011,Z1132⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u117 Z2733 117),(R Z4142 u115 115)⟩,⟨(R u15 Z524 15),Z1799,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u15 Z524 15)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2096,(R Z3914 u120 120),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1202,(R (R Z2326 u111 111) u125 125),(R Z4031 u87 87),Z1202⟩⟩,⟨⟨(R u65 Z238 65),Z1506,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4167⟩,⟨(R Z560 u79 79),(R u117 Z1888 117),Z3328,(R Z560 u79 79)⟩,⟨Z937,(R u98 Z2148 98),(R Z3936 u120 120),Z937⟩,⟨Z1273,Z2364,Z4055,Z1273⟩⟩,⟨⟨(R u39 Z319 39),Z1539,(R (R Z2961 u123 123) u125 125),(R u39 Z319 39)⟩,⟨Z654,(R u98 Z1949 98),Z3632,Z654⟩,⟨(R u117 Z1059 117),(R (R Z2222 u111 111) u123 123),Z3960,(R u117 Z1059 117)⟩,⟨(R u82 Z1332 82),(R Z2511 u53 53),(R Z4075 u120 120),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1437 92),Z2653,Z4126⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),Z3017,(R u65 Z450 65)⟩,⟨Z814,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3848,Z814⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2269,Z4016,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z185,Z1479,(R u119 (R u117 Z2742 117) 119),Z4148⟩,⟨(R u15 Z530 15),(R u34 Z1813 34),Z3223,(R u15 Z530 15)⟩,⟨(R u82 Z906 82),Z2106,Z3918,(R u82 Z906 82)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2330,Z4035,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z293,Z1510,Z2912,Z293⟩,⟨(R u15 Z622 15),(R u34 Z1906 34),Z3489,(R u15 Z622 15)⟩,⟨Z970,(R u98 Z2160 98),Z3941,Z970⟩,⟨Z1282,(R Z2376 u112 112),(R Z4059 u115 115),Z1282⟩⟩,⟨⟨Z401,Z1545,Z2968,Z401⟩,⟨(R Z666 u79 79),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3661,(R Z666 u79 79)⟩,⟨(R u18 Z1087 18),Z2229,Z3984,(R u18 Z1087 18)⟩,⟨(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u34 (R u18 Z2557 18) 34),Z4081,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u92 Z1444 92),Z2664,Z4132⟩,⟨Z497,(R u98 Z1742 98),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),Z497⟩,⟨(R (R Z826 u79 79) u112 112),Z2076,Z3868,(R (R Z826 u79 79) u112 112)⟩,⟨Z1186,(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z4020 u87 87),Z1186⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1497 u95 95) u125 125),Z2767,(R (R Z4154 u115 115) u120 120)⟩,⟨Z541,(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),Z541⟩,⟨(R u82 Z914 82),(R Z2115 u97 97),Z3924,(R u82 Z914 82)⟩,⟨Z1247,Z2339,Z4043,Z1247⟩⟩,⟨⟨(R u15 Z308 15),Z1527,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u15 Z308 15)⟩,⟨(R u15 Z633 15),(R u34 Z1917 34),Z3500,(R u15 Z633 15)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2179,Z3947,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u18 Z1293 18),(R Z2381 u112 112),Z4064,(R u18 Z1293 18)⟩⟩,⟨⟨Z406,(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),Z2989,Z406⟩,⟨Z706,(R u39 Z2013 39),Z3706,Z706⟩,⟨(R u82 Z1107 82),Z2236,Z3995,(R u82 Z1107 82)⟩,⟨(R u92 Z1421 92),(R u98 (R u82 Z2583 82) 98),Z4099,(R u92 Z1421 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 Z1427 92),Z2604,(R Z4118 u115 115)⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z2997,(R u1 Z424 1)⟩,⟨Z721,(R u39 Z2020 39),Z3773,Z721⟩,⟨(R u82 Z1120 82),Z2243,(R Z4005 u115 115),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1455,(R u119 (R u117 Z2729 117) 119),(R Z4138 u112 112)⟩,⟨(R u15 Z518 15),(R u39 Z1765 39),Z3177,(R u15 Z518 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2089,Z3907,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1192,Z2309,(R Z4027 u87 87),Z1192⟩⟩,⟨⟨(R u65 Z227 65),Z1502,(R u117 Z2788 117),(R Z4163 u120 120)⟩,⟨Z554,(R u39 Z1867 39),Z3321,Z554⟩,⟨Z934,(R u34 Z2131 34),(R Z3931 u112 112),Z934⟩,⟨Z1264,Z2361,Z4049,Z1264⟩⟩,⟨⟨(R u39 Z316 39),Z1533,Z2958,(R u39 Z316 39)⟩,⟨Z651,(R u98 Z1938 98),Z3560,Z651⟩,⟨(R Z1048 u53 53),(R (R Z2217 u111 111) u123 123),Z3954,(R Z1048 u53 53)⟩,⟨(R u82 Z1323 82),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4071,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u92 Z1432 92),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4123⟩,⟨(R u65 Z446 65),(R u34 Z1719 34),Z3013,(R u65 Z446 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2028,Z3816,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1135,Z2258,Z4012,Z1135⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u117 Z2736 117),(R Z4145 u120 120)⟩,⟨(R u15 Z525 15),(R u34 Z1800 34),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u15 Z525 15)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2097,Z3915,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1205,(R Z2327 u125 125),(R Z4032 u87 87),Z1205⟩⟩,⟨⟨Z281,Z1507,(R (R (R Z2881 u55 55) u64 64) u184 184),Z281⟩,⟨Z565,(R u117 Z1898 117),Z3424,Z565⟩,⟨Z938,(R u98 Z2151 98),Z3937,Z938⟩,⟨Z1274,Z2365,(R Z4056 u112 112),Z1274⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1540,(R (R Z2964 u123 123) u125 125),(R u39 (R u15 Z320 15) 39)⟩,⟨Z663,(R u39 Z1962 39),Z3635,Z663⟩,⟨(R u117 Z1069 117),Z2223,(R Z3981 u87 87),(R u117 Z1069 117)⟩,⟨Z1341,(R Z2513 u53 53),Z4076,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 Z1438 92),Z2654,(R Z4127 u115 115)⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),Z3071,(R u65 Z452 65)⟩,⟨Z815,Z2064,Z3849,Z815⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2275 u112 112),(R Z4017 u87 87),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z191 u66 66),Z1481,(R u117 Z2745 117),Z4149⟩,⟨(R u15 Z531 15),(R u98 Z1827 98),(R (R Z3224 u125 125) u128 128),(R u15 Z531 15)⟩,⟨(R u82 Z909 82),Z2109,Z3921,(R u82 Z909 82)⟩,⟨Z1235,Z2331,Z4039,Z1235⟩⟩,⟨⟨(R Z298 u66 66),Z1513,Z2932,(R Z298 u66 66)⟩,⟨(R u15 Z630 15),(R u34 Z1910 34),Z3493,(R u15 Z630 15)⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),(R Z3943 u87 87),(R u18 Z971 18)⟩,⟨Z1283,(R Z2377 u112 112),(R Z4061 u120 120),Z1283⟩⟩,⟨⟨Z402,Z1546,Z2969,Z402⟩,⟨(R Z670 u79 79),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3665,(R Z670 u79 79)⟩,⟨(R u18 Z1089 18),Z2230,Z3985,(R u18 Z1089 18)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),(R Z4085 u112 112),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 Z1446 92),Z2665,(R Z4133 u112 112)⟩,⟨(R Z509 u66 66),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R Z509 u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2077,Z3895,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1187,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z4023 u87 87),Z1187⟩⟩,⟨⟨(R u1 Z207 1),(R Z1498 u125 125),Z2768,(R Z4155 u115 115)⟩,⟨Z542,(R u98 Z1839 98),(R Z3228 u125 125),Z542⟩,⟨(R u82 (R Z916 u66 66) 82),Z2117,Z3925,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1248,Z2341,(R Z4044 u115 115),Z1248⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1528,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z634 15),(R u34 Z1922 34),Z3505,(R u15 Z634 15)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3950,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u18 Z1306 18),Z2446,Z4065,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2990,(R u1 Z417 1)⟩,⟨Z707,(R u39 Z2014 39),Z3745,Z707⟩,⟨(R u82 Z1108 82),Z2239,Z3996,(R u82 Z1108 82)⟩,⟨(R u92 Z1423 92),(R u98 (R u82 Z2586 82) 98),Z4114,(R u92 Z1423 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z1428 92),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4120 u120 120)⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2998,(R u1 Z426 1)⟩,⟨Z722,(R u39 Z2021 39),Z3774,Z722⟩,⟨(R u82 Z1121 82),Z2252,(R Z4009 u120 120),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1464,(R u119 (R u117 Z2730 117) 119),(R Z4139 u112 112)⟩,⟨(R u15 Z519 15),Z1781,Z3194,(R u15 Z519 15)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2091,(R Z3909 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1197,(R (R Z2323 u111 111) u125 125),(R (R Z4028 u87 87) u115 115),Z1197⟩⟩,⟨⟨(R u65 Z232 65),Z1503,(R u117 Z2789 117),(R Z4164 u120 120)⟩,⟨Z558,(R Z1877 u53 53),Z3325,Z558⟩,⟨Z935,(R u34 Z2134 34),Z3933,Z935⟩,⟨Z1265,Z2362,Z4050,Z1265⟩⟩,⟨⟨(R u15 Z317 15),Z1535,(R (R Z2959 u123 123) u125 125),(R u15 Z317 15)⟩,⟨Z652,(R u98 Z1942 98),Z3602,Z652⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),(R Z3957 u120 120),Z1057⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4072,(R u92 (R u82 Z1325 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1433 92),Z2647,(R Z4124 u112 112)⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),Z3015,(R u65 Z447 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2029,Z3823,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2259,Z4013,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z172,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u119 (R u117 Z2738 117) 119),(R Z4146 u120 120)⟩,⟨Z528,(R u34 Z1801 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z528⟩,⟨(R u82 Z901 82),Z2102,Z3916,(R u82 Z901 82)⟩,⟨Z1222,(R (R Z2328 u111 111) u125 125),(R Z4033 u87 87),Z1222⟩⟩,⟨⟨Z287,Z1508,(R (R (R Z2883 u55 55) u64 64) u184 184),Z287⟩,⟨Z618,(R (R Z1900 u97 97) u103 103),Z3445,Z618⟩,⟨Z941,(R u98 Z2154 98),Z3938,Z941⟩,⟨Z1277,Z2374,Z4057,Z1277⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1541,Z2965,(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨Z664,(R u39 Z1965 39),Z3639,Z664⟩,⟨Z1076,Z2224,(R Z3982 u87 87),Z1076⟩,⟨(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R Z2538 u97 97) u115 115),Z4077,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 Z1439 92),Z2655,(R Z4129 u120 120)⟩,⟨Z455,(R u98 Z1739 98),Z3085,Z455⟩,⟨Z817,Z2065,Z3854,Z817⟩,⟨Z1182,Z2276,(R Z4018 u87 87),Z1182⟩⟩,⟨⟨Z194,(R (R Z1495 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),Z4150⟩,⟨Z532,(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),Z532⟩,⟨(R u82 Z910 82),(R Z2112 u97 97),(R Z3922 u87 87),(R u82 Z910 82)⟩,⟨Z1236,Z2332,Z4040,Z1236⟩⟩,⟨⟨Z300,Z1515,(R (R (R Z2933 u59 59) u61 61) u185 185),Z300⟩,⟨(R u15 Z631 15),(R u34 Z1911 34),Z3495,(R u15 Z631 15)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2170,Z3945,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1285,(R Z2378 u112 112),Z4062,Z1285⟩⟩,⟨⟨Z404,Z1548,Z2977,Z404⟩,⟨Z671,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3670,Z671⟩,⟨(R u18 Z1094 18),Z2233,Z3987,(R u18 Z1094 18)⟩,⟨(R u92 Z1370 92),(R u34 (R u18 Z2561 18) 34),(R Z4095 u120 120),(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1447,Z2693,(R Z4134 u112 112)⟩,⟨Z512,Z1746,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),Z512⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,(R Z3900 u87 87),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1189,(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z4024 u87 87),Z1189⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),(R Z2776 u53 53),(R Z4156 u115 115)⟩,⟨Z546,(R u98 Z1840 98),Z3317,Z546⟩,⟨Z922,(R u34 Z2119 34),Z3926,Z922⟩,⟨Z1251,Z2343,(R Z4046 u120 120),Z1251⟩⟩,⟨⟨(R u39 Z310 39),Z1529,Z2946,(R u39 Z310 39)⟩,⟨Z637,(R u98 Z1932 98),Z3506,Z637⟩,⟨Z1023,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3951,Z1023⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4068,(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),Z2992,(R u1 Z420 1)⟩,⟨Z718,(R u39 Z2016 39),Z3756,Z718⟩,⟨(R u82 Z1114 82),Z2240,Z3997,(R u82 Z1114 82)⟩,⟨(R u92 Z1424 92),(R u98 (R u82 Z2587 82) 98),(R Z4115 u112 112),(R u92 Z1424 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u92 Z1429 92),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4121⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),Z3003,(R u65 Z440 65)⟩,⟨(R u15 Z735 15),Z2025,Z3810,(R u15 Z735 15)⟩,⟨Z1126,Z2253,(R Z4010 u120 120),Z1126⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u117 Z2732 117),(R Z4140 u112 112)⟩,⟨Z522,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3197,Z522⟩,⟨(R u82 (R u65 Z864 65) 82),Z2093,(R Z3912 u115 115),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1200,(R (R Z2325 u111 111) u125 125),(R (R Z4030 u87 87) u120 120),Z1200⟩⟩,⟨⟨(R u65 Z237 65),Z1504,Z2871,Z4165⟩,⟨(R Z559 u79 79),(R u117 Z1886 117),Z3327,(R Z559 u79 79)⟩,⟨Z936,(R u98 Z2145 98),(R Z3934 u115 115),Z936⟩,⟨Z1268,Z2363,Z4054,Z1268⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1536,(R (R Z2960 u123 123) u125 125),(R u39 (R u15 Z318 15) 39)⟩,⟨Z653,(R u98 Z1948 98),Z3613,Z653⟩,⟨(R u117 Z1058 117),(R (R Z2221 u111 111) u123 123),Z3959,(R u117 Z1058 117)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2488,(R Z4073 u115 115),(R u92 (R u82 Z1329 82) 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u92 Z1436 92),Z2652,Z4125⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),Z3016,(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2031,Z3847,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2265,Z4014,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z173,Z1478,(R u119 (R u117 Z2739 117) 119),Z4147⟩,⟨(R u15 Z529 15),(R u34 Z1810 34),Z3222,(R u15 Z529 15)⟩,⟨(R u82 Z903 82),Z2103,Z3917,(R u82 Z903 82)⟩,⟨Z1225,Z2329,Z4034,Z1225⟩⟩,⟨⟨Z288,Z1509,(R (R (R Z2884 u55 55) u64 64) u184 184),Z288⟩,⟨(R u15 Z621 15),Z1905,Z3488,(R u15 Z621 15)⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z2157 98),Z3939,(R (R Z966 u87 87) u115 115)⟩,⟨Z1280,Z2375,Z4058,Z1280⟩⟩,⟨⟨Z400,Z1542,Z2966,Z400⟩,⟨(R Z665 u79 79),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3641,(R Z665 u79 79)⟩,⟨(R u18 Z1077 18),Z2228,Z3983,(R u18 Z1077 18)⟩,⟨(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),Z4078,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u92 Z1440 92),Z2656,Z4131⟩,⟨Z486,(R u98 Z1740 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z486⟩,⟨Z820,Z2067,Z3866,Z820⟩,⟨Z1184,Z2285,(R Z4019 u87 87),Z1184⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1496 u95 95) u125 125),Z2753,Z4152⟩,⟨Z536,(R u98 Z1829 98),(R (R Z3226 u125 125) u128 128),Z536⟩,⟨(R u82 Z912 82),(R Z2114 u97 97),Z3923,(R u82 Z912 82)⟩,⟨Z1242,Z2333,(R Z4041 u112 112),Z1242⟩⟩,⟨⟨(R u15 Z305 15),Z1525,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u15 Z305 15)⟩,⟨(R u15 Z632 15),(R u34 Z1916 34),Z3496,(R u15 Z632 15)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2174,Z3946,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1286,(R Z2379 u112 112),Z4063,Z1286⟩⟩,⟨⟨Z405,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2978,Z405⟩,⟨Z701,Z2011,Z3697,Z701⟩,⟨(R u82 Z1103 82),Z2235,Z3988,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4097,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1452,(R (R Z2696 u115 115) u120 120),(R (R Z4135 u112 112) u115 115)⟩,⟨(R u15 Z513 15),(R u39 Z1752 39),(R u92 Z3113 92),(R u15 Z513 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3901,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1190,(R (R (R Z2302 u47 47) u61 61) u173 173),(R (R Z4025 u87 87) u112 112),Z1190⟩⟩,⟨⟨(R u1 Z212 1),Z1500,(R Z2778 u53 53),(R Z4157 u115 115)⟩,⟨Z547,Z1852,Z3318,Z547⟩,⟨Z924,(R u34 Z2125 34),Z3929,Z924⟩,⟨Z1259,Z2345,Z4047,Z1259⟩⟩,⟨⟨(R u15 Z314 15),Z1530,Z2947,(R u15 Z314 15)⟩,⟨Z643,(R u98 Z1936 98),Z3524,Z643⟩,⟨Z1025,(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3952 u112 112),Z1025⟩,⟨(R u82 Z1319 82),(R (R (R Z2457 u16 16) u47 47) u176 176),Z4069,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u92 Z1649 92),Z2994,(R u1 Z421 1)⟩,⟨Z719,(R u39 Z2017 39),Z3765,Z719⟩,⟨(R u82 Z1115 82),Z2241,(R Z3999 u112 112),(R u82 Z1115 82)⟩,⟨(R u92 Z1425 92),Z2597,Z4116,(R u92 Z1425 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
