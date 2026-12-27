import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2521361 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 136351119769646) (lf 548875) (lf 548875)) (lf 11142112670088899674150) (lf 9003002018649834406036) (lf 1056863)) (node (node (lf 9731956871) (lf 16912449626) (lf 9731956871) (lf 9731956871)) (lf 1515577) (lf 68725718605909) (lf 3440955)) (node (lf 14429642899) (lf 56630687948871) (lf 128108608413863) (lf 3342701)) (node (lf 1466531) (lf 12322848423588720590862) (lf 70926084186161) (lf 123155503644696))) (node (node (node (lf 79187223900077411688054791) (lf 113262180548666) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879702701) (lf 118211594469526) (lf 3416479)) (node (node (lf 114908697059469) (lf 16912449637) (lf 114908697059469) (lf 114908697059469)) (lf 136901614280857) (lf 1008927826794610844) (lf 3490121)) (node (lf 101715094462601) (lf 7047094345) (lf 136904835915977) (lf 3408249)) (node (lf 56628003266567) (lf 62127843434513) (lf 6644457523) (lf 10469720092))) (node (node (node (lf 1138699) (lf 1876035) (lf 1138699) (lf 1138699)) (lf 92484965266054652776169490) (lf 123709622509781) (lf 3408153)) (node (lf 5570453523) (lf 2072763) (lf 106390194929471083827036192) (lf 3211609)) (node (lf 12550643867) (lf 58829979623499) (lf 62129722712141) (lf 3383707)) (node (lf 1400875) (lf 8855378520966094717072) (lf 136905641074869) (lf 13825064995))) (node (node (node (lf 24740957921293) (lf 14362034262) (lf 24740957921293) (lf 24740957921293)) (lf 1482901) (lf 9150562459341049888920) (lf 3408175)) (node (lf 954862087519248530) (lf 581699) (lf 958565) (lf 3359079)) (node (lf 10335993998) (lf 14027432139) (lf 9298240007367613317292) (lf 15369109520)) (node (lf 1417261) (lf 14228807826) (lf 136905574121688) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 12617996333166656897094) (lf 8658067577)) (node (node (lf 13892706443) (lf 128657893703776) (lf 13892706443) (lf 13892706443)) (lf 66524279136297) (lf 68725987057749) (lf 3211583)) (node (lf 14429905047) (lf 98530627489893313900199942) (lf 66528037642343) (lf 3441009)) (node (lf 1417379) (lf 114912858267791) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 16174686381) (lf 48934106603545) (lf 3547567)) (node (node (lf 114910844559497) (lf 136354877866086) (lf 114910844559497) (lf 114910844559497)) (lf 34638576115739) (lf 6510338139) (lf 3440975)) (node (lf 972861642219094152) (lf 15638012103) (lf 1117024664621449416) (lf 3506553)) (node (lf 127005875364007) (lf 123709085573325) (lf 203416228479026) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 16643981379) (lf 2885902347) (lf 2885902347)) (lf 819754100241744018) (lf 136904298930391) (lf 3391773)) (node (lf 10403111059) (lf 2072757) (lf 15101296856) (lf 3473755)) (node (lf 1286173) (lf 58829979607051) (lf 68727060930637) (lf 3506559)) (node (lf 32438747488267) (lf 50033618231379) (lf 1135041811574325428) (lf 737315))) (node (node (node (lf 918828891648401546) (lf 126458199326806) (lf 918828891648401546) (lf 918828891648401546)) (lf 30239992635415) (lf 51133398278219) (lf 3522863)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 2007269) (lf 3506535)) (node (lf 1228942) (lf 15906513101) (lf 1974447) (lf 136349106503696)) (node (lf 7315234829) (lf 7852433491) (lf 1121530463204868280) (lf 100067235512366)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 11879702671) (lf 119311441748119) (lf 8658034785)) (node (node (lf 7600842263877932630150) (lf 15435874405) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11511025036863824265240) (lf 68725718491165) (lf 3178821)) (node (lf 31338296188951) (lf 127008023109831) (lf 66527500754985) (lf 3539313)) (node (lf 1876149) (lf 13893165199) (lf 16175145169) (lf 10469269532))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 48934106505241) (lf 3211535)) (node (node (lf 936845489248256136) (lf 138554169589866) (lf 936845489248256136) (lf 936845489248256136)) (lf 1414164371814563866) (lf 6376087631) (lf 3162451)) (node (lf 1269787) (lf 14027399305) (lf 58830516477995) (lf 3375485)) (node (lf 1035927981061849222) (lf 132506252353743) (lf 8121131061) (lf 138548935098396))) (node (node (node (lf 10403029131) (lf 123159127523406) (lf 10403029131) (lf 10403029131)) (lf 7852171315) (lf 136903762043033) (lf 3195173)) (node (lf 14161240211) (lf 16979959965) (lf 7181492323) (lf 3408225)) (node (lf 10478164982626875817996) (lf 128656552321162) (lf 110016824881924623227781164) (lf 10939924496)) (node (lf 90067113590792198824411146) (lf 6107619411) (lf 66528306077753) (lf 1335397))) (node (node (node (lf 25839664226311) (lf 138552827412566) (lf 25839664226311) (lf 25839664226311)) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3424567)) (node (lf 10268893331) (lf 1745101) (lf 57731273252903) (lf 3309929)) (node (lf 53328528777233) (lf 8707854109071898132620) (lf 1892559) (lf 10939990040)) (node (lf 11879686285) (lf 14832804051) (lf 68727329366109) (lf 117659421818926)))) (node (node (node (node (lf 4764852231) (lf 131953610063926) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 972895731106496662) (lf 3195139)) (node (node (lf 44533509398543) (lf 16107044965) (lf 44533509398543) (lf 44533509398543)) (lf 12416639129) (lf 123709890863261) (lf 3293509)) (node (lf 84628054144109948558278664) (lf 1646665) (lf 108807456308923179341512744) (lf 3506547)) (node (lf 56628003282983) (lf 62127843434573) (lf 1085497268139327664) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 32439284424723) (lf 66526963769417) (lf 3522833)) (node (lf 1812127763) (lf 102816283967642) (lf 53332287299617) (lf 3424599)) (node (lf 50031738707987) (lf 8560262142083443769480) (lf 1630361895557480490) (lf 3473789)) (node (lf 3825606697) (lf 132506252353737) (lf 68727597867061) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 128656685744206) (lf 11476885643) (lf 11476885643)) (lf 12148170901) (lf 123709622395033) (lf 3309863)) (node (lf 46731190542357) (lf 4228309039) (lf 1876069) (lf 3514795)) (node (lf 14832345237) (lf 6241787981) (lf 130307900154029) (lf 113259361976336)) (node (lf 129205167022219) (lf 102157552558725185994768402) (lf 13872528070709319761976) (lf 15704342563))) (node (node (node (lf 9961593089371192508422) (lf 15435874394) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 101167352135846) (lf 53332555817045) (lf 3211577)) (node (lf 14429659287) (lf 1630279) (lf 1612345298024710182) (lf 3506539)) (node (lf 417827) (lf 44535523106831) (lf 1974385) (lf 10201096216)) (node (lf 1433647) (lf 16443449557) (lf 1711438235534458972) (lf 15369355310))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550143057966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11142112670088899674126) (lf 1761367) (lf 1056831)) (node (node (lf 11745239183) (lf 15033213024) (lf 11745239183) (lf 11745239183)) (lf 31339772813337) (lf 51133398294557) (lf 3473723)) (node (lf 118209782145171) (lf 47834057990151) (lf 15503777959) (lf 3285391)) (node (lf 1859747) (lf 12322848423038629232654) (lf 62129454063665) (lf 10201374744))) (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 11879702673) (lf 1777753) (lf 3449251)) (node (node (lf 97316511015049) (lf 16913309820) (lf 97316511015049) (lf 97316511015049)) (lf 16711622809) (lf 1135030266232471708) (lf 3162443)) (node (lf 119309428007063) (lf 99135754527527676485877768) (lf 136905372803273) (lf 3424633)) (node (lf 56628540137479) (lf 62128917192781) (lf 203417436569682) (lf 123155772080156))) (node (node (node (lf 5033271307) (lf 15435874371) (lf 5033271307) (lf 5033271307)) (lf 102816619602099) (lf 136903762043093) (lf 3473689)) (node (lf 10134659219) (lf 16980074669) (lf 106390194929469984315408416) (lf 3359067)) (node (lf 12550627475) (lf 58829979639883) (lf 62129722712109) (lf 3408255)) (node (lf 32438747504683) (lf 8855446076609906966672) (lf 1135043461982748884) (lf 13825761358))) (node (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 2007221) (lf 9150593986187843141784) (lf 3440943)) (node (lf 1237015) (lf 614467) (lf 1876195) (lf 3408231)) (node (lf 10335993998) (lf 14832738507) (lf 1974507) (lf 126453501706256)) (node (lf 3288703019) (lf 14363025554) (lf 136905574121656) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 11879702699) (lf 12617996333166656897046) (lf 8658067569)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (lf 66524279136281) (lf 68725987057741) (lf 3309887)) (node (lf 118209782145159) (lf 98531217821732469624815622) (lf 62129454243913) (lf 3457393)) (node (lf 1482915) (lf 14027448463) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 16174686353) (lf 53332287348809) (lf 3383707)) (node (node (lf 792713258540826760) (lf 138553901154406) (lf 792713258540826760) (lf 792713258540826760)) (lf 32439015923739) (lf 6510338135) (lf 3457359)) (node (lf 972878684850667668) (lf 13490512009) (lf 1925227) (lf 3539321)) (node (lf 127005875298439) (lf 114912858316945) (lf 2007157) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 16912449603) (lf 5033385995) (lf 5033385995)) (lf 837768498751226002) (lf 123709622509721) (lf 3490077)) (node (lf 12013723795) (lf 1417373) (lf 15101296848) (lf 3490139)) (node (lf 15944730714125) (lf 99740291179273090748661770) (lf 68727060930605) (lf 3539327)) (node (lf 58827831894059) (lf 5839167571) (lf 2039929) (lf 1335386))) (node (node (node (lf 918828892453707914) (lf 128657222615126) (lf 918828892453707914) (lf 918828892453707914)) (lf 11437260579666835947558) (lf 51133398278171) (lf 3309875)) (node (lf 47832446984211) (lf 1679561) (lf 1892455) (lf 3539303)) (node (lf 10335993998) (lf 14027432077) (lf 1925351) (lf 138548129792016)) (node (lf 11879686315) (lf 6241853525) (lf 2072701) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 11745452175) (lf 119311441649815) (lf 8657969249)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 11511308765289750364200) (lf 139103322218709) (lf 3195205)) (node (lf 48930482233367) (lf 127008023044231) (lf 66528037642313) (lf 3359091)) (node (lf 125356406571170) (lf 936862535504150670) (lf 16174948529) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 66526426882073) (lf 3375377)) (node (node (lf 936845489248239752) (lf 136355548954736) (lf 936845489248239752) (lf 936845489248239752)) (lf 11584834533905444192282) (lf 6376054863) (lf 3293523)) (node (lf 50029725442067) (lf 15638143177) (lf 1630362445917470794) (lf 3391869)) (node (lf 3288670247) (lf 123709085573265) (lf 8389566549) (lf 11677319203))) (node (node (node (lf 11476770955) (lf 13825253454) (lf 11476770955) (lf 11476770955)) (lf 7852204085) (lf 136904298930389) (lf 3260709)) (node (lf 14161436819) (lf 1135009372759752860) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 10537361557) (lf 1679437) (lf 139104396091627) (lf 95667175669776)) (node (lf 96218878664843) (lf 50033618214931) (lf 13872528070710125199448) (lf 1876131))) (node (node (node (lf 43431850270727) (lf 15033172058) (lf 43431850270727) (lf 43431850270727)) (lf 101717107859607) (lf 12765570287955624935450) (lf 3473719)) (node (lf 118207768879251) (lf 1876173) (lf 1612345848116297798) (lf 3359083)) (node (lf 53328528744465) (lf 1695823) (lf 1892527) (lf 95667712540696)) (node (lf 15906250925) (lf 16443416787) (lf 14020102025498824900700) (lf 11677679662)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 26941189365777) (lf 118761685926038) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 16108003440) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16711622839) (lf 139103322218653) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 5436416071) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 56628540153895) (lf 53331750412361) (lf 7852548179) (lf 10469531676))) (node (node (node (lf 40133852274697) (lf 737347) (lf 40133852274697) (lf 40133852274697)) (lf 3959873587) (lf 66526963769369) (lf 3277077)) (node (lf 3422740499) (lf 1532085) (lf 106390194929471084095537232) (lf 3473751)) (node (lf 50031738707979) (lf 1663051) (lf 1062978719843958954) (lf 3506557)) (node (lf 7046832169) (lf 123709085524113) (lf 112434676557187076642734132) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 16443154611) (lf 136904298930329) (lf 3162411)) (node (lf 10182981059645284720658) (lf 1432179320012849198) (lf 827491) (lf 3539297)) (node (lf 14832345229) (lf 7315529805) (lf 139104396091597) (lf 117657408552976)) (node (lf 6862972516324592599178) (lf 118211795902611) (lf 136905641238745) (lf 15704809578))) (node (node (node (lf 9731956875) (lf 15704342618) (lf 9731956875) (lf 9731956875)) (lf 101167352135830) (lf 53332555817037) (lf 3309881)) (node (lf 118207768879239) (lf 47834058006599) (lf 128108608643271) (lf 3178861)) (node (lf 811043) (lf 43435743043599) (lf 62129722695761) (lf 113259898847256)) (node (lf 26941189349415) (lf 14564368533) (lf 16980549853) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 11142112670088899641358) (lf 48934106488855) (lf 778303)) (node (node (lf 13892722831) (lf 15369764960) (lf 13892722831) (lf 13892722831)) (lf 66524279136309) (lf 51133398229021) (lf 3506491)) (node (lf 12282159239) (lf 56630151012359) (lf 1044962122311188646) (lf 3375473)) (node (lf 434221) (lf 14027448523) (lf 70926083956785) (lf 15369175064))) (node (node (node (lf 11208302727) (lf 12482986042) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 53332287348821) (lf 3482023)) (node (node (lf 114908697059465) (lf 128658296356966) (lf 114908697059465) (lf 114908697059465)) (lf 1116994424628740248) (lf 1135030266232406172) (lf 3359055)) (node (lf 119309428007049) (lf 14027399367) (lf 1080992019110461640) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 62128917192777) (lf 203417436569650) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 15704342595) (lf 1812062219) (lf 1812062219)) (lf 100617462112403) (lf 119311441764505) (lf 3490073)) (node (lf 10403094675) (lf 16980074653) (lf 123709890961617) (lf 3391835)) (node (lf 12550627467) (lf 50033081278475) (lf 68726792478797) (lf 3441023)) (node (lf 58827026571307) (lf 8855446076609906933904) (lf 1135043461982748852) (lf 14362001443))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 1499191) (lf 9150593986187708924056) (lf 3457327)) (node (lf 47830433718291) (lf 680003) (lf 1908965) (lf 3424615)) (node (lf 1261718) (lf 13758980237) (lf 1974503) (lf 128652524994576)) (node (lf 7315234859) (lf 1744981) (lf 136905573990584) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 12214550582) (lf 1335435) (lf 1335435)) (lf 97318524477583) (lf 12617996333166656798742) (lf 8658067553)) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (lf 66524279119897) (lf 68725987057693) (lf 3350935)) (node (lf 7896026202252887867526) (lf 118211393167559) (lf 62129454243881) (lf 3482023)) (node (lf 1482925) (lf 113813078204559) (lf 13577380161131920359472) (lf 136349643374616))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 1080961229026328720) (lf 66526963769431) (lf 3424519)) (node (node (lf 936828446616682632) (lf 131957099724906) (lf 936828446616682632) (lf 936828446616682632)) (lf 1414164371814629418) (lf 6510338127) (lf 3490127)) (node (lf 972878684850667656) (lf 14564335817) (lf 59930565173291) (lf 3187075)) (node (lf 819750800901554310) (lf 123709085573321) (lf 8389599349) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 117661569302606) (lf 5033517067) (lf 5033517067)) (lf 1482805) (lf 136903762043081) (lf 3522845)) (node (lf 14161207443) (lf 2072749) (lf 15101264080) (lf 3318163)) (node (lf 10477894764999764770828) (lf 99740291233316286277107722) (lf 110016382146554406048989228) (lf 83572547584016)) (node (lf 58827026554891) (lf 6107603027) (lf 70926621122665) (lf 15033172003))) (node (node (node (lf 1171471) (lf 131955757547606) (lf 1171471) (lf 1171471)) (lf 11437260579666835947542) (lf 52232909905947) (lf 3359031)) (node (lf 47832446984199) (lf 1745097) (lf 57731273482311) (lf 3211625)) (node (lf 18143888220177) (lf 15906611405) (lf 1925327) (lf 85772107743256)) (node (lf 1417387) (lf 7852499029) (lf 70926889558125) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 11745419407) (lf 118211661586583) (lf 3162371)) (node (node (lf 9346855575561) (lf 15704342629) (lf 9346855575561) (lf 9346855575561)) (lf 12416639157) (lf 123709890928797) (lf 3227973)) (node (lf 31337759301641) (lf 1035941177416278150) (lf 66528037642281) (lf 3391859)) (node (lf 1368103) (lf 1712209) (lf 132507057660081) (lf 95667980976156))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959857203) (lf 66526963769429) (lf 3457297)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 1843297) (lf 3359063)) (node (lf 50029725442059) (lf 14564270217) (lf 1630362445917470762) (lf 3416479)) (node (lf 3825541159) (lf 132506252353741) (lf 8389566517) (lf 11678277678))) (node (node (node (lf 10403045515) (lf 15369617486) (lf 10403045515) (lf 10403045515)) (lf 12416622771) (lf 123709622493337) (lf 3309861)) (node (lf 15944596496403) (lf 4228341815) (lf 126459139874978) (lf 3473761)) (node (lf 121506572230805) (lf 6241755211) (lf 139104127639757) (lf 100065222246416)) (node (lf 129205167038635) (lf 5839151123) (lf 13872528070710125199416) (lf 15435874339))) (node (node (node (lf 43433863553039) (lf 827482) (lf 43433863553039) (lf 43433863553039)) (lf 100617327796375) (lf 12765570287405265141786) (lf 3506487)) (node (lf 10268893319) (lf 1876181) (lf 1612345848116297766) (lf 3391851)) (node (lf 319523) (lf 44535523139655) (lf 1695919) (lf 100065759117336)) (node (lf 1417357) (lf 14295916693) (lf 1711438235534524524) (lf 123156980039726)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 972895731106496662) (lf 3326211)) (node (node (lf 82209907429036952849072136) (lf 16643981413) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416622745) (lf 139103053717661) (lf 3211591)) (node (lf 84628054252200188107210760) (lf 5973286983) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 30239724199943) (lf 62128917192783) (lf 7852548147) (lf 113260167282716))) (node (node (node (lf 109960827576454) (lf 15033172035) (lf 109960827576454) (lf 109960827576454)) (lf 3691405331) (lf 66526426767385) (lf 3277079)) (node (lf 3422773267) (lf 1532077) (lf 106390194929471084095537184) (lf 3490135)) (node (lf 10537361555) (lf 50033081294923) (lf 1941613) (lf 3539325)) (node (lf 7046897705) (lf 132506252353681) (lf 139104933028053) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 1515701) (lf 9150593986187843240136) (lf 3326251)) (node (lf 810733705035423890) (lf 1515697) (lf 860261) (lf 3309923)) (node (lf 990878240020267148) (lf 7315628109) (lf 8855504637150434525356) (lf 9664413712)) (node (lf 8633859947400709554314) (lf 117661972979858) (lf 136905641107641) (lf 16107044899))) (node (node (node (lf 96216999387275) (lf 16107044954) (lf 96216999387275) (lf 96216999387275)) (lf 101167352037526) (lf 68725987057755) (lf 3359035)) (node (lf 118209782161559) (lf 56630151028807) (lf 15638257863) (lf 3244397)) (node (lf 1368227) (lf 12322848423588720623686) (lf 62129722695729) (lf 117657945423896)) (node (lf 34637770743847) (lf 16443482325) (lf 16980484317) (lf 128654538260526))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 11142112669538808283150) (lf 52232641470535) (lf 210015311609918)) (node (node (lf 11745222795) (lf 126458870415456) (lf 11745222795) (lf 11745222795)) (lf 31339772715033) (lf 68725718605853) (lf 3522875)) (node (lf 14429642887) (lf 56630687883271) (lf 1908841) (lf 3408241)) (node (lf 10773348927599370633250) (lf 14027448519) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 66526426882133) (lf 3514795)) (node (node (lf 114910844559503) (lf 131956831289446) (lf 114910844559503) (lf 114910844559503)) (lf 1531963) (lf 1135028616360984732) (lf 3408207)) (node (lf 828746454143238280) (lf 14564270279) (lf 1117020816129425608) (lf 3473785)) (node (lf 100617059360903) (lf 62128917192721) (lf 203417436438578) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 102816619585683) (lf 123709622509769) (lf 3522841)) (node (lf 12013707411) (lf 1482909) (lf 123709823844560) (lf 3440987)) (node (lf 837755303000948874) (lf 58829174300683) (lf 68726792478765) (lf 3473791)) (node (lf 58827831877675) (lf 1728595) (lf 1117027413064843444) (lf 14362632278))) (node (node (node (lf 112709673787531) (lf 15369683030) (lf 112709673787531) (lf 112709673787531)) (lf 34638307680279) (lf 52233044189267) (lf 3506479)) (node (lf 47830433718279) (lf 811075) (lf 1941733) (lf 3457383)) (node (lf 1261710) (lf 14832771277) (lf 1974479) (lf 131951059927056)) (node (lf 7315267629) (lf 6241820755) (lf 136904768684216) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 12617996332616565440534) (lf 8658034801)) (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (lf 66524279021593) (lf 68725718556701) (lf 3547567)) (node (lf 1253401) (lf 127008023060679) (lf 66527500755017) (lf 3506545)) (node (lf 1876141) (lf 13893197967) (lf 16175177937) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 53332287348761) (lf 3522823)) (node (node (lf 936845489248256140) (lf 136355146301546) (lf 936845489248256140) (lf 936845489248256140)) (lf 1414164371814629402) (lf 6376087639) (lf 3539279)) (node (lf 972878684850651272) (lf 15638077641) (lf 59930564976683) (lf 3219847)) (node (lf 1035923583015338118) (lf 114912858284177) (lf 8121131093) (lf 136349911810076))) (node (node (node (lf 9597722763) (lf 13825163342) (lf 9597722763) (lf 9597722763)) (lf 3825639475) (lf 119311441666201) (lf 3178789)) (node (lf 12013756563) (lf 2072733) (lf 123709823844560) (lf 3375457)) (node (lf 10478164982626875818004) (lf 113263389532298) (lf 110016824868412175078228012) (lf 85771570872336)) (node (lf 58827831861259) (lf 5704933395) (lf 66528306077785) (lf 15033720928))) (node (node (node (lf 43431850270731) (lf 136353804124246) (lf 43431850270731) (lf 43431850270731)) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3408183)) (node (lf 10256632912558071889926) (lf 1876169) (lf 57731273482279) (lf 3228009)) (node (lf 53328528777241) (lf 14832738445) (lf 1925295) (lf 10200834072)) (node (lf 1450157) (lf 14564368595) (lf 70926889492573) (lf 113261375242286)))) (node (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 118761685926086) (lf 3187075)) (node (node (lf 26939175854093) (lf 15705350250) (lf 26939175854093) (lf 26939175854093)) (lf 136901614297269) (lf 139103322218701) (lf 3260741)) (node (lf 48932092911641) (lf 1035945575462789254) (lf 62129453998121) (lf 3424627)) (node (lf 30239724216359) (lf 53331750412365) (lf 132506789224625) (lf 100066027552796))) (node (node (node (lf 13745036271623) (lf 13825065027) (lf 13745036271623) (lf 13745036271623)) (lf 3557187603) (lf 66526426865689) (lf 3490065)) (node (node (lf 5570207763) (lf 138555109113976) (lf 5570207763) (lf 5570207763)) (lf 12550758555) (lf 53332555735073) (lf 3408215)) (node (lf 50031738724379) (lf 15638012041) (lf 1630362445917274154) (lf 3441021)) (node (lf 7046766631) (lf 123709085556881) (lf 68727597867093) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 1482931) (lf 136904298930377) (lf 3326245)) (node (lf 29139004497941) (lf 4228341807) (lf 128658163130530) (lf 3490145)) (node (lf 14832345243) (lf 7315497035) (lf 139104127639725) (lf 102264245534736)) (node (lf 102816082649227) (lf 6107586579) (lf 13872528070710125068344) (lf 15436374118))) (node (node (node (lf 43433863536647) (lf 1876058) (lf 43433863536647) (lf 43433863536647)) (lf 828762948696850582) (lf 1810525) (lf 3522871)) (node (lf 12282175639) (lf 125358554317000) (lf 1612345848116068390) (lf 3457387)) (node (lf 352291) (lf 44535523139599) (lf 1080992568866095278) (lf 102264782405656)) (node (lf 1941677) (lf 14832836821) (lf 1711438235534524508) (lf 11677769774)))) (node (node (node (node (lf 4765048839) (lf 12482797626) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 118761685827734) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 16644874360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711622837) (lf 139103053652125) (lf 3342663)) (node (lf 119307280507029) (lf 7047028807) (lf 136905372803303) (lf 3375481)) (node (lf 56628540203047) (lf 53331750412305) (lf 7852417075) (lf 117658213859356))) (node (node (node (lf 109961364447366) (lf 827459) (lf 109961364447366) (lf 109961364447366)) (lf 3959840787) (lf 103972048106303450790821912) (lf 3375385)) (node (lf 5570256915) (lf 1532061) (lf 106390194929471084095471648) (lf 3539287)) (node (lf 10537361547) (lf 58829174317131) (lf 68727060930667) (lf 3359103)) (node (lf 7046766601) (lf 8265082710607389065360) (lf 139104933028021) (lf 1335363))) (node (node (node (lf 15944059559947) (lf 138552290541646) (lf 15944059559947) (lf 15944059559947)) (lf 16443187381) (lf 9150593986187843240088) (lf 3359023)) (node (lf 954862087250813074) (lf 1507504) (lf 893029) (lf 3342691)) (node (lf 10403111055) (lf 7315496973) (lf 9298226494919463764140) (lf 123154966773776)) (node (lf 8633913990596238000266) (lf 117661972979858) (lf 136904835801273) (lf 16107462768))) (node (node (node (lf 113809185431691) (lf 16643981402) (lf 113809185431691) (lf 113809185431691)) (lf 100617260679318) (lf 53332555816989) (lf 3391803)) (node (lf 12282159251) (lf 56630687899719) (lf 15638257831) (lf 3309933)) (node (lf 1400995) (lf 12322848423588720623630) (lf 70926084186193) (lf 10201284632)) (node (lf 25841409253391) (lf 14832803989) (lf 139104597410012) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e63af821f0fe9 0xdf22a7c4df0a9d 0xbda45dc39d095a 0x1d0437048bd865a) (w 0x23063928662917f 0x142444648c38dca 0x10ec3c548c5910e 0x1c8a463c8b31116)) (q (w 0x1c9438448c98e4a 0x23362c688cb8e46 0x1fea467c7410cbd 0x1c9436948d18a12) (w 0x130446ac72311a7 0x174a46cc5d711af 0x1cfc30348db8a12 0x1d0436748dd8c56))) (q (q (w 0x23863a0873e91bf 0x1304471c6070d9e 0x239e3a0867c91cb 0x23a645383a70ec5) (w 0x13e4475c6250dcd 0x2386470871e91db 0xd8445e48ef8c0e 0x23ce3a0870491e3)) (q (w 0xebc17b48f58e7e 0x1b6431b48f78756 0x23e60cf82008c6f 0x1eb247dc8cf0e09) (w 0x181a47ec87d08fe 0x38c13d48ff8e92 0x240e07a81689203 0x24161d381730981)))) (q (q (q (w 0x241e25484ab10c1 0x241c43184af10e5 0x24260e58202920f 0x17d2485c10902d5) (w 0x107a486c6090b72 0x64a487c325065a 0x11642664911853a 0x245611282de9227)) (q (w 0x245e39987350da1 0x59248cc3b10999 0x3e40b4491b81f2 0x247e48d87f0923b) (w 0x59407b80f91015 0x248e04781669243 0x2022492c7c70021 0x42493c7e9011e))) (q (q (w 0x1fa43dc8929810e 0x1f9c49488029257 0x24be3158730925b 0x1aaa498c6d90dad) (w 0x116c2f446ab8e1a 0x1394274889f0546 0x24d61dc84cc9267 0x199c356c6d90d59)) (q (w 0x24e63118670926f 0x1b3c361c7410d85 0x24f631386849277 0x1b2a49fc7350cfd) (w 0x1f2c008493d927a 0x250e36187309283 0x251644084af10e1 0x424a3c7e70021))))) (q (q (q (q (w 0x1ef400849498f9e 0x253609e813f1297 0xb7c4a7c1ef05a5 0xba430f869a92a3) (w 0xeb417b49538cae 0x132426684970926 0x1d163a2860692ab 0x125c4abc3a90995)) (q (w 0x255422c845505ee 0x125c24982f692b3 0x12c4259886092b7 0x2504044884e92bb) (w 0x2586312866492bf 0x258e4a4808910a1 0x9ba467c8cf0e61 0xea417b49658502))) (q (q (w 0x202c257880c92cf 0x219c257887692d3 0x25b63e9801092d7 0x1d04336496f85ee) (w 0x25ce313867492e3 0x25d627384e90bfd 0x1ad24bbc7250d71 0x25e638f86b58e82)) (q (w 0x171c4bdc3690bfd 0x18a4388497d85ee 0x1ee4008497f8b1a 0x260e38687469303) (w 0x814332c6070cca 0xa6407b8126930b 0x26263148668930f 0x263635f898b840a)))) (q (q (q (w 0x206a4c7c9770d51 0x2646407880b085a 0x64a4c9c7350e65 0x208c43387c70576) (w 0x2240b3499583de 0x20724ccc145132f 0x266e409880912b2 0xb0445187e71221)) (q (w 0x8840c9499d857a 0x228c3f38803133f 0x1ee415e89109343 0x42488c8051026) (w 0x1ee63dc88091332 0x268e43387c70325 0x64a4d2c69105d1 0x64a3f3c8a30fce))) (q (q (w 0x20ac41a89a7859a 0x195a3dec29d0f7a 0x169a30fc1870c3e 0x59a32bc6210e2a) (w 0x3c40b249a9810e 0x1fba4d6c1431357 0x9fa4d7c089010e 0x25024d8c17d0302)) (q (w 0x5aa4d9c1450286 0x424dac145010e 0x19ba4dbc1450286 0x9c415789b9927e) (w 0x26f611d82ae9377 0x24a24dfc92f0d49 0x24a60b281670202 0x1b3c4e0c7410d49)))))) (q (q (q (q (q (w 0x1b124e2c3811387 0x272635b89c78e6a 0xf4423849cb88e2 0x217c1d888b4939b) (w 0xee442a895a939f 0x89445a49d18762 0x182444649d39006 0x184c44649d58c1a)) (q (w 0x184440d49d78c1e 0x269c44749d9901e 0x19c23e7c7cf110a 0x98c0c948c19182) (w 0x132a4d3c1ef0bca 0x182c3c549db86c6 0x60413c49dd8f1e 0x24cc4d389df82fa))) (q (q (w 0xa6416f85cb08b6 0xffc0ac80e0934f 0x95c13c415984c2 0x277c4cf820f13c3) (w 0x566061815893c7 0x2796097812d0992 0x277c0d489e1133d 0x3140a980e0933f)) (q (w 0x27940b283fb04c2 0x277e14c80f7130e 0x13da4f0c3d110f1 0x1ed400849e58a12) (w 0x26c64d8801093cf 0x3141ff815501c1 0x1f0e3e1801082ab 0x22a24f4c4d11111)))) (q (q (q (w 0x106a4f5c8870c22 0x111622283db87b6 0x1d224f6c17d035d 0x184445947498db2) (w 0x178a4ebc9d71116 0x1c2a4f7c4e509d2 0x10b4400470b8c4a 0x121c43949f18fe2)) (q (w 0x15824f9c7a3111e 0x175a4fac4e706d2 0x188c39189f78b5a 0x1bce3a086f293f3) (w 0x161c4fdc8cb0bb1 0x27fe0e582b093fb 0x1c5a500c18d0549 0x280e34087178e4a))) (q (q (w 0x14e02980570155 0x17da3a0c7410e25 0x18843998a058b5a 0x28260038146940f) (w 0x282e406819f10f1 0x1c54506c7350cdd 0x1c4e4978712941f 0x592497c4a912bd)) (q (w 0x974169495f827a 0x284e38f85d89423 0x1c8c2fb86230e6d 0x12b4254884e942b) (w 0x41c0808010942f 0x14fc28489fc9433 0x264c39049fd8c02 0x25c64b887309437))))) (q (q (q (q (w 0x13e250ec8c1040d 0x21ca203c5a9080e 0x185250fc8510962 0xc3278a218e5a) (w 0x7140e68a23830e 0x28962548824839b 0x9b2513c7350e29 0x28a630285a5141e)) (q (w 0x9c2515c1cb040d 0x283e30285a5141e 0xf2516c0a3024d 0x18540014a2f866a) (w 0x264c38346158c2e 0x28c62d685a68c2f 0x8ec1564a338476 0x28de39a8660946b))) (q (q (w 0x8ec1364a398cfe 0x20cc0e588009477 0x285e50b8a1e947b 0x287e302823b0565) (w 0x1a1a51fc19f040d 0x1cf450f86298c52 0x290608381688d0f 0x1352521c19f09f1)) (q (w 0x1cc226ac18309c6 0x2340b44a4591ce 0x292624685f2948f 0x17d2525c6250ce5) (w 0x14242ec4a4d8a7a 0x1a9647986a4949f 0x1632479c67f143d 0x26e413549fb93f6)))) (q (q (q (w 0x294e145877c94a3 0x59a52ac23b0b51 0x296602c8a5780ae 0xce251fc605147d) (w 0x28dc38a43398a0e 0x296e38686f6946f 0x171a525ca4b0dcd 0x1bd252ec5ff04c6)) (q (w 0x297e33786f58e6a 0xab22cac5950ab9 0x23ec1014a618c52 0x221c254887891f7) (w 0x2996080816494c7 0xdcc046892f12c5 0x2894413492f942e 0x18844794a258286))) (q (q (w 0x1cb435848f38cc2 0x1c5437284068d63 0x198433186210c46 0x1a8a203c605040e) (w 0x16b442f46a38e5a 0x23404789e68e2b 0x29a619a80b294cf 0x17e2527c601149d)) (q (w 0xc9c18a4a6b8a7e 0x29be210841b14db 0x1b92538c53f0b15 0xfdc17b4a738e4a) (w 0x29de1f884c894eb 0x80427a852d0b11 0x29e602d83508a5b 0x29ee220844705ed))))))) (q (q (q (q (q (q (w 0x1b1253ec45705ed 0x29ec26646c5941a 0x14ec2b584d4941b 0x2a061f882f694ff) (w 0x17842f3825f0b91 0x804277853484bf 0x1c1433086f70b12 0x1a0c31586210c4a)) (q (w 0x14fc158867d0cfe 0x13be0e586050c02 0x59233ec98b0e55 0x262e20d86f781a2) (w 0x9fc541c0cf02c9 0x2a1e21985d6950b 0xae2544c1ed042d 0x26e41364a8b845e))) (q (q (w 0x292e525826e9373 0x14b2546c5070bcd 0x189438286630dce 0x19c4339862b0c46) (w 0xa2c284826f0cda 0x14b60cf86050c02 0x1782312c3f107c1 0x87c2964a8f8a4a)) (q (w 0x17841fe84c89523 0x2a5652d85369527 0x17e24b3c3ad12cd 0x72c29f8203119e) (w 0xe4a467c6050c02 0x27d254bc3b3010a 0x19f452749f583ee 0x19a233ec605033e)))) (q (q (q (w 0x12bc492466992fe 0x27b413f497f9282 0x59454dc0cf1533 0x1dc40084a9d81fe) (w 0x2a7e10c82de8ee3 0x1f7c3ed82a50a5a 0x14b62e5818b0fae 0xe1c4b383f1082d)) (q (w 0x1f8c22484cd0992 0x260400887d30a5a 0x159c2b689e70ee2 0x12c43e185710aea) (w 0x3e408480e31282 0x1894264452d8202 0xe1c20b47d38822 0x2a4444f4aa1899a))) (q (q (w 0x1fe440988931136 0x259c3b08785112e 0x104c2208a970726 0x16c3e98aa10892) (w 0x159c2b6808902ce 0x42407185710aea 0x21da551c10101f2 0xac2552c8550962)) (q (w 0x80c33086210cfe 0x15ac43d867f8396 0x1d410f867d10f2 0x2a9e14584b10c0a) (w 0x2aa62ff826312f9 0x21e443d89fd1102 0x2a9c3f985730ade 0x20943ae887f0516))))) (q (q (q (q (w 0x12c443e880d0efe 0x2a9e17b8369072a 0x21644fe8aa910bd 0xe542b9856f10ae) (w 0x2aa642e82f706d2 0x181450f823b1371 0x287e12e82de9373 0x17da555c18d045a)) (q (w 0x9b424385ad12e2 0x2aac4be823b10be 0x1e7442d828b1552 0x2084404877b10ba) (w 0x26dc09f8aa7109e 0x3430286010262 0x72c4dc4971954a 0x2024410813712fb))) (q (q (w 0x18ac39885f89373 0x217c336853f090e 0xae411782c104da 0x215c2b588591372) (w 0x216c10f828b0cfa 0x1dec3ac885d0f3a 0x180442789af1012 0x26be02b806d0c0a)) (q (w 0x14fc31587050b15 0xb0413688810cda 0x181430082b9045e 0x26c0a5811a9373) (w 0x197c31586330c7e 0x2a9c41281cb0406 0x21e42b5887b1372 0x5b4145821f0cfa)))) (q (q (q (w 0x1e843ae887f0fe6 0x12c443e880d0efe 0x2aac06f815d135e 0x59c494806d00ae) (w 0xedc1da897106d6 0x38c3028395098a 0x3408080f90212 0x2a9417b84490846)) (q (w 0x111c29684411546 0x21e42b5887a8297 0x1d410f867d119e 0x27f443d465f8962) (w 0x1fcc2b9856f10f2 0x197e25883a10cbe 0x1ec467c03f0159 0x28fc460826e9253))) (q (q (w 0x21e403a81cb033e 0x158c2b287f310f6 0x181432f887d0ad2 0x2884348465f8962) (w 0xdc348c2e90006 0x47406c80d50076 0x18ac31f88c18236 0xae4117826d0cda)) (q (w 0x20944d9816700ae 0xa2c3ae816d0cbe 0x1dfc3d0887f1102 0x20ec43a87c9101a) (w 0x197e02086050962 0x27da336c16d1181 0x19b432286270e52 0x21743ce885f0516)))))) (q (q (q (q (q (w 0x214c404877b0eb2 0x24a432f87c1106e 0x11dc4ad849906de 0xbdc1a9814b0996) (w 0x108c2248441088e 0x3e408480e30c02 0x14b45518aa50082 0x189e145897c8297)) (q (w 0x217442c87ef1042 0x2092322c8090ef6 0x21fc43d87f30c4e 0x1914258880d0efe) (w 0x1ec0b38131136e 0x13f41fe83c10bc2 0xbdc2b585730aca 0x105c1928367062a))) (q (q (w 0x38c0a584cd0992 0x2a9400680f90212 0x288a0a5c52d1546 0x21fa118c2310472) (w 0x129a11cc85d0962 0x52a296c2c1057e 0x106a0a5c1010fa6 0x29ec17b862794ee)) (q (w 0xb7c12e82a48c8b 0x24422582110cbf 0x19141b383b70992 0x1541c5890f154a) (w 0x108406883e08c8b 0x1f4e0b28573062a 0x23064a084b10f85 0x72c2fb8a450559)))) (q (q (q (w 0x21ec44085ad0476 0x180440687f3104a 0x1a1c2fb49718c0a 0x217c41085ad0396) (w 0x12c440487ef10b2 0x108418a856b12e2 0x1f4c46080d10286 0x1804552823912b6)) (q (w 0xfdc23b80550262 0x191426684470996 0x8e60a5816902ca 0x1f7c145821f0cf9) (w 0x279c3f187510fae 0x34400887711302 0x159c04283910842 0x112c11c85710aea))) (q (q (w 0x1b432284cd0846 0x52c0b4816500aa 0x140c10a89ec8473 0x344067842104fe) (w 0x5a40b280551362 0xe4406888c08a07 0x8e4224841f0836 0x5a40b280550a06)) (q (w 0xee417b414b8296 0x1784274825e8473 0x19f603d81668c8b 0x107c343c3ef07c1) (w 0x230601684210fa7 0x1c4b8c10702d2 0x13220a5c14b12fb 0x11844d7c4cd06ce))))) (q (q (q (q (w 0x21324dcc2eb05e2 0x25764ae884f095e 0x2574044808d12fd 0x1334193839292ff) (w 0x15742ff49f7875a 0xea44fec2f707f2 0x25144ad8955059a 0xe4c3ad821f09de)) (q (w 0x208c4fb8317152e 0x25ac00889b700b6 0x1f1c4bf81670262 0x15d43f8856d10d6) (w 0x159c436857110d2 0x21ba277c14b12ba 0x1d6c4b38a9108a6 0x25744b58a970726))) (q (q (w 0xd441c289da8f8f 0x27dc29249db8ada 0x2a441fe886f0bc2 0x1f1c3ad89670992) (w 0x1df44ed8a970726 0xc408280f512d2 0x21a443684ef000a 0x15c44b5886b0fe2)) (q (w 0x25742b685670aea 0x52c4bf816901c6 0x188439985f889df 0x14fc10f858b0e0e) (w 0xecc23b89450eba 0x13342648955072a 0x21f42ba87f30c02 0x13bc257887b0ace)))) (q (q (q (w 0x52c4b5895d0ada 0x65414082788c43 0x1c8c12584f5149e 0x18ac31189b70dc2) (w 0x13443828709020a 0x1424548858d12d2 0x1d743bf887f043e 0xecc22a84531556)) (q (w 0x59c300839512ce 0x1fcc4bf816901c6 0x21ec2b3887d0aea 0x13bc25787cb10f2) (w 0x25ac4ae856d0ae2 0x180631084230296 0x16c4fb83170725 0x276c1c946219282))) (q (q (w 0x180431080050062 0x59c0b484ef095e 0x52c4ae857112fe 0x134411d840689df) (w 0x5a4412806d0396 0x21ec43080c90286 0x1fcc43c819f0ada 0x15c40038a9d12d2)) (q (w 0x52c4ae857509de 0xa0428385e2880f 0x1b942e4826f09ea 0x115c311895b0ce2) (w 0x81443f86018cc6 0x1d7410f8a9109a2 0x1b4042877f1556 0x5940b380e301e2)))))))) (q (q (q (q (q (q (q (w 0x21ec43c819f080e 0x159c30287f310fa 0x2a744b4896b0ada 0x15d42778571000e) (w 0x132c1fb814b12ba 0x18044374407899a 0x87c54884d1040a 0x2143be8aab0eb6)) (q (w 0x59c07180f100da 0xfdc4b5860502ca 0x15b443584cd0996 0x21a40cf856710da) (w 0x25a420384af0fe2 0x13bc2b88007153a 0x18060a5895d0aea 0x1b40e588f3040d))) (q (q (w 0x3240a181691046 0x21a40cf86010262 0x101c257886b0fe2 0x2a744b4856d0c0a) (w 0x15d42778571000e 0x5a2203c14b12ba 0x18860b386018192 0x257427784070716)) (q (w 0x23c4264414b8296 0x6bc13c44078996 0x254c0c341af852a 0x188e0f782de89df) (w 0x18ae265832d0991 0xbdc338c3f90bfd 0xf7a2c7c3b50b1e 0x12cc3f846e187de)))) (q (q (q (w 0x4dc3cf46e58fde 0x12bc3f9472390c2 0x12b43fa47c78fe2 0xbc425247cb8fde) (w 0xe9c26044a38946 0x23c636c870e894b 0x23ce21083270835 0x132a4a2c24504f5)) (q (w 0x23842eb4953876e 0x25a62d688e18c0e 0x1d0a4b5c8e30979 0x181c237897f938e) (w 0xe4147811c936f 0x11c4362826c93b7 0x1b1616a83d10476 0x27de19e83450d21))) (q (q (w 0x157a510c4490835 0xaac2d4455f86da 0x14fc2994a3f8a72 0x9c195803e949f) (w 0xf4c1e486908657 0x116422a82f687a7 0x29f62298a7c9523 0x176211cc3b50471)) (q (w 0x235e284843b11ae 0x2cc0578023007d 0x2a9618884209547 0x12f2553c47d08e5) (w 0x1c62554c4711276 0x2ab636585a30db2 0x1b5a557c08502d1 0xe942c346d791e2))))) (q (q (q (q (w 0x25cc35e48f18a16 0x12f2558c26d12e7 0x161a35cc6b911a6 0x4fc3ca48d3873a) (w 0x1d2435e4ab382de 0x1d0c30347498c0e 0x2ade246896a956b 0x11fc40182c50f29)) (q (w 0x11f44b54ab988fa 0x1ccc39a87429577 0x17cc3a1c6070e67 0x1a6e34d82e8957b) (w 0x1b9a55fc7310be9 0x142427986071306 0x48405546e78ffe 0x1cfc46f84ba9307))) (q (q (w 0x1af636c86bc8e7f 0x1cce30387330bf1 0x1d2a46fc39506f9 0x181c1598ac18c52) (w 0x236c46585869587 0x232e3fd87ff0a12 0x1d2c33bc68f0ced 0x106a562c60704da)) (q (w 0xb7a563c4170062 0xe542654ac98502 0x2b3633b82709597 0x2b3e5638315082d) (w 0x131a568c449151d 0x23bc46d4ad38892 0x9ec01789ec95ab 0x24ec25f4ad784f2)))) (q (q (q (w 0x23d647a86069277 0xba256cc50909e5 0x185c2f946958d2a 0x147c2f04adb8b0e) (w 0x1ed63da8a1895bb 0xba250cc395099d 0x6dc28e46998d32 0x2b3a0dbc4f309f2)) (q (w 0x1cfc3034adf8892 0x2b864e284c08e7f 0x181a365c6d90d95 0x2b543ff4ac19582) (w 0x1b9e37387fa95c7 0x1faa571cae30ff5 0x11045674ae585aa 0xaba372c7cb0dca))) (q (q (w 0x17fc40147cb9582 0x11c2560c47708fa 0x13324bfc60712fe 0x2ba62658ae787ee) (w 0x22ea575c30106f9 0xc4420b4aed8602 0x2bc60ca84f495df 0x2bce0b2805502d1)) (q (w 0xae257ac9790811 0xa6c2f24af78262 0x92e0c0824a95f3 0x170a0d6c17d0359) (w 0x13a42e345c389d2 0x172627485c88b8f 0x92226bc18309ad 0x5fc0ed42498302)))))) (q (q (q (q (q (w 0x77e0bf81de83b7 0x6c20eec17f03b9 0x13a42e241b182fa 0x1576273855c8b8b) (w 0x14a257dc4e50a49 0x139c2b0452989ca 0x149e27285268ac3 0x236a533c08914cd)) (q (w 0x137428c48db8c1e 0xc2e170830a8a33 0xd2a1a6c2e30699 0x137428d434b85c6) (w 0x147626e851c8a37 0x9022ddc4e10b75 0x5d40d2424182f2 0x154626f8550834b))) (q (q (w 0xf622a6c4df0a99 0x5dc0e843d985ca 0xc26170830883a3 0x2442269c17b09a5) (w 0x3cc22249118532 0x16562738594888b 0x2412553c4a9154d 0x184c25249058c26)) (q (w 0x267e16e899e894b 0x26ea0d7c18b035d 0x5dc0e649bb85aa 0x27de17189f6839b) (w 0x2aea2c7c4c50b1d 0xb941e94abb8952 0x2aa62548aa887a7 0xa46bc61111ad)))) (q (q (q (w 0x1874001461b8c36 0xe30c80028c3b 0x8230cc62d0041 0x193c0c340218c5e) (w 0x18be32881868c5b 0x61a327c653030d 0x1a2416d41878caa 0xb6e34582da8ca3)) (q (w 0xba2329c69305d1 0x1a8419142e98d2e 0x19563a586068647 0x1922303c7470c0d) (w 0x1c9430c46498e6a 0x18d638686348c33 0xc8a325c6d90c95 0x1a3c31c43238db2))) (q (q (w 0x191e34786468c73 0x82326c68f0c99 0x1cb432d40218d1e 0xe39780028cb7) (w 0x194a317c72f0c5d 0x1c7437746538e5e 0x1a2e38e86948d13 0xba2327c7030c9d)) (q (w 0x1b3435942e98e06 0x186e366861a8d1f 0x1972349c6cd0d31 0x1a3430e465d8d1a) (w 0x5f60be80108c3b 0x420c5c18b0021 0x5fc00841838306 0x6060c0801082ff))))) (q (q (q (q (w 0x420c4c1890021 0x1f44008468d8f7e 0x1a5e3eb80108d2b 0x4234cc7df0021) (w 0x1f8c00846a18f26 0x1b363ed80108d67 0x64a008c7510021 0x340c940098012)) (q (w 0x3e0078192801b 0x64e26d82e709a5 0x1652269c4e309ad 0xb744f144d786d2) (w 0x1b6616b89fe8b2b 0x2aea2c7c3b90b1d 0x12bc36246ef8c1a 0x1c0e57a88da8d8b))) (q (q (w 0x1a9a386c34315d5 0x1c343f7471d938e 0x1fa2392c3950762 0xaba396c2d50536) (w 0x4243f4472f826e 0x240c0473585aa 0x14442774747801a 0xa408645118a1e)) (q (w 0x1d4623b85f68e97 0x1e4e15c81ed03b9 0x19aa3dfc8f50b15 0x25e4205466b8c36) (w 0x263c1c147d18bae 0x1f6e4e484748faf 0x1b43efc13102cd 0x25e657787ee8fc7)))) (q (q (q (w 0x181a4f1c2cd13f9 0x1ff43ff8a4f14b6 0x2aee0fb855c93ff 0x17e4575c94308e5) (w 0x2ad257ac487026e 0x3341ee4afd938e 0x30c13080de95ff 0x254a061c16502ba)) (q (w 0x15c0ee40df8932 0x2c060b382b9057a 0x162c581c6170be9 0x3c00489e6960b) (w 0x42420f4b07801a 0x2c2e14588e09613 0x1ff43ff853f0e65 0x2c3629f8af48e67))) (q (q (w 0x279a3dfc53f0f7d 0x1082587c4210626 0xec42654b118626 0xb7c054812e9627) (w 0x103c13385a68153 0x1fa438f86b50e82 0x2a414082990baa 0xc0438184330ee6)) (q (w 0x1ffc28487ef0782 0x168c38985f284cf 0x2c562d684d10a7e 0x17543b982810151) (w 0x2374571871f0866 0x14242b683c104ce 0x2c543fe87fb0ffe 0x1ffc3fd85ad07a2))))))) (q (q (q (q (q (q (w 0x1fc45508ace8153 0xffc1fb84770152 0x1fcc249880307e2 0x1f1a054c7f905ee) (w 0xfdc05486e51542 0x2a63fc82f707e2 0x99e2d187170d51 0x158c3fe84d10e4a)) (q (w 0x1fec56787f107a2 0x1b961d887ef0962 0x1b92550c3d713ed 0x200c2d683f107ee) (w 0x1fcc40080a90926 0x1b8a054c7f905ee 0x2b9c17b46e39326 0x250c23846e58ff2))) (q (q (w 0x11c44e4840a95cf 0x2a605486e4962b 0xd0c2f9894308dd 0x15c43fe87ef0a7e) (w 0x26fc1be46e58ad6 0x26fe29f83430be6 0xbe44df856b0ff9 0x1fc457784170fde)) (q (w 0x200c23b86e507a2 0x1d0c2fb49bf872a 0xfc41fb89be962f 0x200c40085ad0fe6) (w 0x2a43fc82f70926 0xbdc1fb84cd0ffe 0x12c44bc49bf8ff2 0x1f424bcc7f30f8e)))) (q (q (q (w 0x15944df47d181d2 0xfc41fb80a912f2 0x2a3a054c7f905ee 0x1fe417b83fd07ee) (w 0x1b2c38749bf8152 0x14fc1a1858708de 0x15ac2b887fd0fde 0x200c1e8839508ee)) (q (w 0x1fc427e84169633 0x178426685071632 0xfc424983f7137e 0x1fe417b87f307fa) (w 0x2b4227ec7ff0152 0xfdc27e87c712f2 0x1fe417b83fd07e2 0x1b2c37444fd8152))) (q (q (w 0xd0c18084f308de 0x1ff43f784d10dd3 0x25e61e885630ace 0x1fc44dfc56715bd) (w 0x11dc2f0850712f2 0x2b743fd87f307e2 0xbdc1fe83f709fa 0x2c1a4bcc0a90ff2)) (q (w 0x1f1a58cc7f9053e 0x13f456e8979137e 0xff41f883f70152 0x2b22054c7f905ee) (w 0x2b9c2fb44fd8432 0x1a4c16d4979826e 0x1cd639a87ea85b7 0x11c2396c72d0fd5))))) (q (q (q (q (w 0x26fe2fb872f0b3e 0x17da56ec3950999 0x3fc4f34b1b8b3e 0x3fc5334b1d820a) (w 0x2a42644b1f82ce 0x2c8e074840a9643 0x1c2c2ff853d0b0d 0x10242d686bb1006)) (q (w 0x2c9628483010e06 0x2c9e2d684870dc9 0x1d0423a82a90b4d 0xafc3f58abf0d86) (w 0x16b429f8b270f2a 0x1ff41a189e31006 0x1fbc59287fb0ad6 0xbdc1fc84230ffe))) (q (q (w 0xaa61ca83d10ff2 0x200c2d6853f1195 0x15b42b887fd13c6 0x2a426583950552) (w 0x11043f884230ffe 0x2402154c7f905ee 0x1fa42d3840b045e 0x2c2c51386bd0502)) (q (w 0x16b455a88ff12d2 0x15ac46885869197 0x200c2ff89e30a7a 0x1ffc46e88cb0e0a) (w 0x1fe417b83f90846 0x1dcc05484cb072a 0x11043f883d108aa 0x200415487f905ee)))) (q (q (q (w 0xa2c3e842a99642 0x232e07181688fa3 0x27da468ca150bad 0x278e181890185f6) (w 0x1bc2585c5ab0b45 0x16b41334b298d26 0x1fec401872509a2 0x158c2b2858f0ffa)) (q (w 0x1fc41e887f90996 0x1fe417b8b210882 0x99e15488010152 0x1bfa154c2f91611) (w 0x1aea2a6c54d0d26 0x1344204853314b6 0x1aee1e883430602 0x27237fc08102d1))) (q (q (w 0xa0408a82df0432 0x2b1c06489e6822b 0x15ac57147258836 0x99c3f94ac78b5a) (w 0x132422087c684cf 0x2a43fc82f704ce 0x99e24389788153 0x1f1e17d80e513ed)) (q (w 0x1b446549798606 0x1aac4bb837f0816 0x11d4465c6c90d8e 0x152c2a484ee9613) (w 0xb7c10c858c9657 0x8b2596c2810ba2 0x1762597c2df03de 0x174c382871f165a)))))) (q (q (q (q (q (w 0x38c0b24b2d8e3e 0x102c599c1311663 0x23d647a8586966b 0xbdc05484531641) (w 0x2aec2ff40a98ff2 0x106a590c5bd1577 0x16ac2f24b37878e 0x121c09b89be9673)) (q (w 0x2cee4d780a8937f 0x1c0a2e3c2630b8d 0xf4437287fb0602 0x285446d46e58b5a) (w 0x16b42b587fb0e07 0x285640084770ffe 0x175c289828b05b5 0xf3439b88c90ba6))) (q (q (w 0x14fc5938af50be6 0x28543fe85770686 0x1b943f8844b0ee6 0xd4c3f687f70ffe) (w 0x20042d684230fde 0xb6e24c879508ee 0x17da50acaad08dd 0x922556c6c30e62)) (q (w 0x4045808b3d8576 0x4dc0b287eb0212 0x1fc455684730262 0x13441a18a1507a2) (w 0x15942b187fb0ffa 0x11dc24c879505b6 0xb6e40085ad0fde 0x4c40b2811f02b9)))) (q (q (q (w 0x1ff41a188cb08ea 0x121c3fd87950ad6 0x26e41e886e5164a 0xe5421188010fe2) (w 0x132c1da87ff06d6 0x1b962d68702823f 0x194c2eb828b0ca1 0x2b6c39b85131192)) (q (w 0xd0c29f8af50be6 0x15ac59387fd079a 0x1fdc24386e50ff6 0xe542d683530fda) (w 0x76a328c3b50ffe 0xb2c15f873515e6 0xda42b584d50a76 0xf8439a8b0e8dcb))) (q (q (w 0x30c09e8141027e 0x19443ca86e50aee 0xed408f844b0ee6 0xb6c265840706d6) (w 0x108c3f987ef0ff2 0xbc42f585c31002 0x297208fcb3b0152 0x200c24b84cb06d2)) (q (w 0x2a417887f9023e 0xb6e323866c823f 0x2cba203c2f90841 0x16b458b45c38532) (w 0x17d2336c4770ca3 0x264c56387fd0a7e 0x132c1da87ff156a 0x2a433685ad0846))))) (q (q (q (q (w 0xd0c4db466d9002 0x171e2e385fe8dcb 0x2a424b83690995 0x125c17887f914ba) (w 0x47c33688030152 0xb3c3ca411f9676 0x12ec381c47f0cdb 0x1ffc1ce88ff1262)) (q (w 0x26de18186909197 0x14e429981e50aa1 0x2b1e3fc8b06955b 0x1fd2580c8cb0fdd) (w 0xdd425d4b078e06 0x271c498840908de 0x1d1455a88ff12ee 0x22ec00c830a961f))) (q (q (w 0x168a185c39d06fe 0x15943fd4b2588d2 0x14f429984d1164f 0xe7439f4b3f8686) (w 0x174c0de85188e7f 0x2324268859b11c2 0x1bb437e8aad0e8a 0x1b941e686530d16)) (q (w 0x146655a86f50686 0xe5c28c85630ff9 0x23fc49884bb0736 0x1ffc376c7ed0fee) (w 0x1fd458388010e7e 0x2c3a556c8030fde 0x2ab43f94b0f87a2 0x6430e869e955b)))) (q (q (q (w 0xc2c1eb80490d3f 0x14dc23988bb06fe 0x1bd44e383430dca 0xe7447f86ad156a) (w 0xf5c022869e9683 0x11cc45d837f0616 0x106a022c39d08de 0x1a7e1e3830b81f2)) (q (w 0x1a4c36e81930b46 0x14245a08045067a 0x1fb43fb85870b9e 0x10d421684390f66) (w 0x1d1438b843b0ee6 0x23fc3568ab5138e 0x2d061ce88dd0e0a 0x127624e849f05ed))) (q (q (w 0x4c424fc06d02c5 0xbe423883811687 0x3e4185841f078e 0x271c21d8773073a) (w 0x2d1647f86ad156a 0x1b9234fc69f0dc9 0x158c56787fd078e 0x1fbc5a287ff0aca)) (q (w 0x20044f887f30e06 0x2ab640187f5155a 0x2c02380c61f0e01 0x2c0640187f50846) (w 0x1ff455a86f5167d 0x15e437645538aa6 0x19c61fb86708ddb 0x108c40086ed0fe9))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc5568b010fde 0x19c633885c68ddb 0x2c0437684770aa6 0x200c3f987ef155a) (w 0x1bb651f84748aa7 0x146251fcb3508e9 0xe5e25d839b072e 0x194228cc53f0be5)) (q (w 0xdcc2a94aad88fa 0x154e4008aad096a 0x105a580c4231681 0xc3c2d18b35878e) (w 0x14242e787fb0326 0x1b742a781e70b1a 0x1fdc34586930dfa 0x153e21183190fda))) (q (q (w 0x11bc2e7c2f91669 0x153c19e8b3f9176 0x27c421a8423073a 0x1b2c356869f1002) (w 0x154c55687450e2e 0x10ec3b9842311fe 0x1c2c39f89f11602 0x200c38188010c0e)) (q (w 0xf8221ac801155a 0x107c20b854f819a 0x2ab62b187fe8aa7 0x10ec3b9869f0ffa) (w 0x200421a842313e2 0x1ff450283968d3f 0x24c44c9869f0ac6 0x1fb43fb88ff156a)))) (q (q (q (w 0xe5e21a87ff1002 0x200a21ac16f0cd9 0xe5e1cb847d0e06 0xdf2336c0f9083d) (w 0x18721acc35906aa 0xe041be8047002a 0xb341648ac6802b 0x168c06083d88d3f)) (q (w 0xb1c00640c18b4a 0x2d0611582de9603 0xe041be80470699 0xe5e1cb87f2869b) (w 0x107a085c10b1621 0xd542994b1185f2 0x1a2437e435586ba 0x17dc48b84bc8d13))) (q (q (w 0x14662d68518968b 0x9225a3c313083d 0x2cf415c4b4984ae 0x2d2e067827a967b) (w 0xe5c3fa8373023d 0x2d3e11c84ca969b 0xe5c3fa862b1699 0x2d3423b8b16969b)) (q (w 0x2d3640088030b5a 0x10325a8c3010811 0x5640974b538602 0x15242c34159825a) (w 0x110426443998732 0xc942a94b55969e 0xc3c2a94b5785da 0x2d5c266430f85da))))) (q (q (q (q (w 0x47a5adc44716b3 0xc0c4fb411f8c56 0x102c207842716bb 0x4c4099816501c6) (w 0x25dc4e3847108de 0x1fdc1e88745156a 0x4ce18c88010f66 0x1fcc0998b5b0fe1)) (q (w 0x11dc4ad849b0f2a 0x2d341b987f9023e 0x2d1a08fc3970fea 0x238c25f4133820e) (w 0x1ec0b98752872f 0x247c0b387b50ee6 0x17e2213c7f102ca 0x123425f88e3922e))) (q (q (w 0x2d360368380922f 0x92a5adc06d02cd 0x95613f827d04aa 0x2d325afc1050356) (w 0x2d3621381670602 0x2d862f382a30ee5 0x1cfc25f842302de 0xe7408f88ff1262)) (q (w 0xa0421185e496c7 0x113422182f696cb 0x113615182de8887 0x22f61fb83671179) (w 0x148e176852304bd 0x2b1a5b3c5c90bc9 0x8d42d24b698b7e 0x197430f81d10b6a)))) (q (q (q (w 0x17ca32ec7b30fee 0x197434d84890b66 0x161c2c581e30a1a 0xd1c19f88f10a6a) (w 0x1ffc4ff839d0a7e 0x1c1426887ed0fee 0x1d1438b88dd0e62 0x78e3fe8ab50dea)) (q (w 0x141401782730359 0xa5c2f141ad883e 0x186c32c465d8b7e 0xcbc12f41a5834a) (w 0x196c0e8465985da 0x1c5c2d141d18c5a 0x2cc4207465b8e8a 0x4c42b587fb0602))) (q (q (w 0x23fc35e86cb08e2 0x200c3f9847d07a2 0x2acc3b948f18fea 0x11c41e3830b0e4a) (w 0xe7425f8b4d0262 0x15ac3fd85630ffe 0x23fc36786ad0d96 0x1fd43f9847d11ba)) (q (w 0x1c9647887f11006 0x13da13fc24704fd 0x98c2e448f18a0e 0x1fcc58387249663) (w 0x2d361ce8aac960f 0x2e419e869b002a 0x11bc207842b084a 0xf441808b0f08e2)))))) (q (q (q (q (q (w 0x1ab43d987ed0fee 0x1fcc47f86cb0d7a 0x2da65b4811e961f 0x2dae57d83290aa5) (w 0x2dac5b182d10f29 0x158c3ff85bd16d2 0x1fec5838b0f0fe2 0x47c3fa87250ad6)) (q (w 0x2a3c1768b6a8e4b 0x1fc42b187250bc2 0x15ac3fd8b07161e 0x1c9608f87f90fea) (w 0x2c1e17682f10151 0xbec20780bb0029 0x2c3e36e86df0d26 0x6c13483450349))) (q (q (w 0x13dc1be80bb0366 0x2c3c0c98301081e 0x161c2f885a30b4e 0x11dc2408a190b1a) (w 0xf443d987ed0fee 0x127c1c0401b8732 0x103c071813115ba 0x11c42b587fb0602)) (q (w 0x1b2c53987170036 0x1d1438286ad0d7a 0x1ffc28388dd11fe 0x14ac3fc856304be) (w 0x200c3928b07023e 0x2cea00dc7f307a2 0x154c3fc825f0652 0x47c00d87f1160e)))) (q (q (q (w 0x3a43f4401b8e4a 0x179415082970ee6 0xcec23a41a58b7e 0x1e543f5853b026e) (w 0x155c16882c303da 0x103c1e881a5158e 0xc0447f86bd0d96 0xf442b587fb09aa)) (q (w 0x6e00d811f0fe6 0x6c3f88b591675 0x166c56d401b8e4a 0x1ffc4ff839d0a7e) (w 0x1fcc23e86e50686 0x151434841a58ffa 0x14cc18282fd0092 0x1fec26884f30a72))) (q (q (w 0x1bd455381a50a3e 0xf341eb86cb14e6 0x1b9447f8745156a 0x47c3d987ed0fee) (w 0x1fcc23e87fd0686 0x159456741a58a0e 0x16ac2f9853f0ffe 0x1fc412f85e105da)) (q (w 0x23741e383d10e62 0x47c1b987f90dca 0x6943f9847d0ffa 0x6ce00d87f51006) (w 0x1cfc1e8831d0089 0x1ffc45d87030dca 0x1ecc3f684eb0a3e 0x6cc3fa8343023e))))) (q (q (q (q (w 0x1ff447f86cb0d5a 0x1872022c7f30036 0x1fac37681cf07ae 0x11ec23c8ab90d36) (w 0x14e43d987ed0fee 0xb0c59a86e48587 0xc0418282fd0fe2 0x1fec26884f305f2)) (q (w 0x29cc38b86f5008a 0x23fc3a28ab50d96 0x1fcc00d87fd0686 0x1fca022c5070fea) (w 0x6ce0d987f50e06 0x2cfc168c5650ffd 0x1ab436583d10fe2 0x1ff41a188ff0dca))) (q (q (w 0x6cc3fa87f30036 0xaac15c87ea863b 0x17842d585a5045e 0x11cc29c81310382) (w 0x2ad436587170dea 0x1fec26888ff0e8a 0x47c02281b3063a 0x1fcc00d87fd0686)) (q (w 0x6ce23b8a18808b 0x6cc372859b0be5 0x27fc38287310b0e 0x1143f9834311ba) (w 0x6c3fe87ff0a7e 0x1fe412f85070a3e 0x200c0228b07023e 0xc042a987f08367)))) (q (q (q (w 0x141c322431d85f2 0x1d14539831d09e6 0x1ff40d987fb09a2 0x114583811f0036) (w 0xe664ad84c88367 0x148402287f90366 0x11dc264449f823e 0x1141e886e50aaf)) (q (w 0x17ce00d87fd0fe6 0x256c17c88df15a5 0x17cc3f8830f035a 0x134c3fc88ff0d5a) (w 0x1fcc00d87fd0686 0x11424f85e70366 0x1a242a841ad823e 0xd6c2bd81e5036e))) (q (q (w 0x13cc29985390642 0x1ab453986f506fa 0xc7447f8745156a 0x17ac0d687fb09a2) (w 0xd0c0228b070366 0x172c3fb801b0ffa 0x2a8200dc7f3023e 0x1cfc1684045879a)) (q (w 0x1fcc23e801b0846 0x6ce0988164835b 0x108c3f985651195 0x6b60d688030036) (w 0x6de17d80eb13ed 0x2ab20d6c1ad0fe9 0x6c211847d0e7e 0x12f2168c7f30fea))))))) (q (q (q (q (q (q (w 0x1dcc560830f886a 0x1fe422184510aaa 0x237436787f50846 0xb4440185db0fe6) (w 0x2d4218ec11f0036 0xb0c187432187a2 0x200c279830505fa 0x1ff40d2834309a2)) (q (w 0x1b3c3fa8507063a 0x1c5c53986cb11ba 0x1dcc55a86f50e8a 0x1af419087f108a2) (w 0x108c0d687fb11fe 0x69600d811f0fe6 0x200c5a684350981 0x237436787f505a2))) (q (q (w 0xc843f884510ee6 0x6b43fd88ff0d7a 0x6c08f87f30846 0x1d4c115859885a3) (w 0x1bbc25d8173072a 0x1b3c3fa847d03c6 0x1fc4228877311ba 0x108c47f86bd0642)) (q (w 0x14f40d2801b023e 0x2ad437a84d10a66 0x1ff41a181ad0ff6 0x1fd20d2c7f305a2) (w 0x1dcc46e86cf061e 0x1af419087f108a2 0x108c0d687fb11fe 0x694401801b0fe6)))) (q (q (q (w 0xbf416141a5823e 0x78e2688343060a 0x13e41cd80170585 0x6940f1837d0706) (w 0xb443fe834309a2 0x1b2c53987170dea 0x23fc3a28ab50d5a 0x1fcc3fa81ad0ff6)) (q (w 0x6b63a48320834b 0x1fc40d6856b0ff5 0x6c21181a50892 0x28fa0f1c11f0fe6) (w 0xd0c47f86bd0d96 0x1fc41e881e30ffa 0x6c21181a50892 0x59a00dc11f0fe6))) (q (q (w 0x2ccc238411f810a 0x1af4365840b034b 0x2143da816883c7 0x5cc21387531566) (w 0xb464b582c38806 0x1dca17ec01b0fde 0x6c3f7845105a2 0x23fa168c4230fea)) (q (w 0x1fc40f1c3d103c6 0xb463f9842305a2 0x1cca182c10112bd 0x6c3f7856d0ace) (w 0xc762e085e4861f 0x2a3a187c30f1005 0x2d821adc2ed0b7a 0x68c3f442fd85fa))))) (q (q (q (q (w 0x14cc1a4829b0c3a 0x10fc16184bf0af6 0x1a6c32986c105fa 0x179c2d183cd07ae) (w 0x141c28583530b56 0x13cc27c82f7151e 0xd6c2a982f9061a 0x1ff43fd87ff09a2)) (q (w 0x1bd42b685710ace 0x2ad43678a730e2e 0x1fdc3fc88dd0e8a 0x6c3f787b30fda) (w 0xb4418784030b96 0x1a8c1a542c38fea 0xc1c27942fd934a 0x2f42f086150a0e))) (q (q (w 0x13442d185a90b56 0x16a412885ba861b 0xc344d2430f8b46 0x15c43fe87fb0682) (w 0x11bc238804b0ada 0x10943658a730e2e 0x78c47f87450856 0x1fbc3d987ed0fee)) (q (w 0xb0c3f883d10036 0x2c8a161c2d10fea 0x2c8417b42d1885e 0xe9c0b884be861b) (w 0xb0e16187f28697 0x1fba1ebc6d70b15 0x171a213c01b0ada 0x1fba21ac2f70aaa)))) (q (q (q (w 0x127e00d843f8ae2 0x27c43f881e30fe5 0x16ee46a84bc83c7 0x194c00f869d0611) (w 0xe941d185af09ea 0x1ffc3738ae30a12 0x1fec00d87ed0fee 0x12ec2b3874514e6)) (q (w 0x1b3c268801b0fde 0x100c40087fb11ba 0x1b9c17c866c8b83 0x1dcc21187fb09a2) (w 0x1fbc2e085670876 0x1ff40f188010036 0x1706329869c83c7 0x1fd4213849f03c5))) (q (q (w 0xbb425041e38586 0x109e1b18a748587 0x127e47f86cb08e5 0x117617582f108b9) (w 0x13022edc05b02cd 0x28c01e45f3885a 0x73e0e785388ca7 0x200c336c47d0fe5)) (q (w 0x2a920f1c7f503c6 0x1c62344c0d10192 0x156c2e3469d8d7a 0x1b5c2c6455b85e2) (w 0x1b9e1d384a50d83 0x58a376c3d10815 0xf442044703827a 0x78e34f81e28e33)))))) (q (q (q (q (q (w 0x1f42392c0ff02c9 0xac23dac5ad07a2 0x3a413747d1927a 0x16cc07286909197) (w 0x168c205801d05fe 0x1fc43b983d10e32 0x1fdc211844908b6 0x1cca17fc7b30fda)) (q (w 0xd0417f84c708ee 0x27fc35e87170692 0x259c26888ff0e8a 0x1fec3fc81e3160e) (w 0x159c2b687fd0ae2 0x1fcc401801b0fde 0x146459289fe85ff 0x159c3ff84d10b5a))) (q (q (w 0x264c3a287170fe6 0x1fec17f8801156a 0x1fbc2b687fd0ae2 0x132a17fc8030036) (w 0x1cce22b834192b6 0x6c3f78b0712ce 0x23560f182ff0ff2 0xbfa21ac95b0869)) (q (w 0x1fe458389670682 0xbfe0f1801b0fde 0x1fa41a0c22f04f1 0x1dcc1e8828b0b52) (w 0xbfc22384590fe2 0x13d42ec81950502 0x1c5c46484d10a12 0x1d143fe87fb14e6)))) (q (q (q (w 0x2354400856d0ae2 0x78c00d87ef0ffe 0x1fbc2b384230fe6 0x2c1c4b384cd0036) (w 0x78c3fc801b0fde 0x78e1fe82f68037 0xbfe2ff88bd0bc1 0x1fd4306869f1005)) (q (w 0x237e2298a9291ab 0x1fe4399c7330999 0x8e424984c893ff 0x1be635686f8947f) (w 0x13442f685ef1429 0x11243f883d10d76 0xd0c30488010846 0x158c3fd87fd099a))) (q (q (w 0x6c30587ff0aca 0x17bc4ff88028bdf 0x1ba42e68a148d77 0x1fc41a184d107a2) (w 0x132c23b895b088e 0x15942b187fb0ffa 0x1aec400860f0ffe 0x23542f788030ff2)) (q (w 0x13343f987ef0036 0x237a2e6c01b11aa 0x1ffc40082390b22 0x6c3fc860b0c12) (w 0x1aee31482b08bdf 0xc8429d86bf0382 0x1ba62b587fb09aa 0x1ba43fe83431611))))) (q (q (q (q (w 0xb3c3f58795026e 0xd843f883d10582 0x200453e844906d2 0x108c2c787ff0c1e) (w 0x200c1ca801b0ff2 0x1fbc264858f8bde 0x6c46a85cd0fe6 0xcbc2fd85e08dd3)) (q (w 0x200c3fc86e912b6 0x23542e6858f0bde 0x1ba63f987ef0036 0x20043078a3f0ffd) (w 0x17bc401858f0dd2 0x1fe43f788d50b9a 0x1b122c7c7f30036 0x159c3ff45cd81d2))) (q (q (w 0x163c00d86130bdf 0x6c30585ee8d8b 0x255a374c8030b1e 0x235622b8a7d12b6) (w 0x1b143fa858f0ff2 0x183c2f748df8dd2 0x163c00d88df1002 0x17be11d89ba8037)) (q (w 0x1ba43fc801b12a9 0x6e36287f50b1e 0x2cc22c7c3a914f9 0x1ba62f286c587fa) (w 0xb543f484ff04f1 0x2b1c15d82570fd6 0xccc16f81ef15f6 0x238c25e48df8bbe)))) (q (q (q (w 0x237c00d48e3891a 0x255e50386d091bf 0x237c294c3330a51 0x178c1fc85c891bf) (w 0xe9c1eb84a493ff 0x129613185e287af 0x9e413e80ff0495 0x28560f78ac6940f)) (q (w 0x2d1251fc4a505be 0x5c45a24a75891a 0x180c5824a93891a 0x237e46f8a3e9543) (w 0x28fe39682bd1631 0x2b1a46fc01b11be 0x5a2552c1ef058e 0x214553c7e901ee))) (q (q (w 0x1fac3f7877305aa 0x12f415d839d02de 0x1cec4988ac70976 0x123454985f70ea6) (w 0x180c2d68aa50f2a 0xb7c21181ef0036 0x1cee3ff88010fea 0x2ab612e82cb158d)) (q (w 0x234630185ad11a1 0x6c5568795091a 0x1b4a559c2810846 0x2acc39d49f993f2) (w 0x1fd440188df1002 0x16e42db8b2a8e77 0x264c3018a0491bf 0x2a9c3b94ab38da2)))))))) (q (q (q (q (q (q (q (w 0xa3c1448085154f 0xe9c59587ef0ea6 0x16242ec839d074a 0x1ecc3f687f70b1a) (w 0x14542ec81b90c06 0xa3c2ec41b98c06 0x27e255cc6030a2a 0x16324fcc01b0c06)) (q (w 0x2b0630183a50a26 0x16dc56081b911bd 0x16ac2f288010b72 0x264c46485f70bf2) (w 0x1b5436886d30e16 0x180c3d987ed0fee 0x6e600d82df0432 0xb54042816f154d))) (q (q (w 0xaec16387eb0f2a 0xe9c3f78753158e 0x6e425e84bb073a 0x6c16f81ef0c06) (w 0x17941318ac68373 0x2cba3fbc2df03de 0x3e409681690146 0x20044f8843b0ee6)) (q (w 0xb7c33681b90fee 0x4dc23841b98ffe 0x1fd439d81b88fef 0x7d405741b99006) (w 0x1d4c3f78085158e 0x12ec0b88395073a 0x28fc40089f9097a 0xb7412e8aad0f2a)))) (q (q (q (w 0x19b4140801b0c06 0xfd4070466d8ffe 0xb401184190252 0x5a40a0814513ce) (w 0x1fac07c891f135a 0xa7414c87e905aa 0x27c421d842d0ee6 0x6c3368a3f1002)) (q (w 0x1cec3fa88030372 0x106609e89808373 0x112c20f466d80aa 0x247e1e88aa88e77) (w 0x1dd24e2c9c50975 0x206c4c8843b01f2 0x14545954991896a 0x4fc20c49f18a26))) (q (q (w 0x7660ec82b88833 0xbda4fcc5ad1035 0x260251fc499092a 0x2a9e409800f001a) (w 0x2a9a556c47f1551 0x4c41584ac18012 0x1c641e889ca95a7 0x2b6e0a081669397)) (q (w 0x2b761938031062d 0x284a571c3ef15fd 0x1f5c1904aff8d6a 0x1f6c19047d78602) (w 0x50c4c047db87a2 0xbb42314b05828a 0x204c560445f88be 0x2b061d984ca88c7))))) (q (q (q (q (w 0x2a9e16582c7154d 0x2c2616582c708c5 0x2c3e05983371545 0x107a590c8c911b5) (w 0xaec2314b23805a 0x2144044b25857a 0x2cd61d3839d0eaa 0x2cee0ae81f500d1)) (q (w 0x1d5259fc1370db1 0x118a5a2c8190742 0x8ec2d24b4d853a 0x97e57d825e96a3) (w 0x8125acc9890405 0x72c47d46698cd2 0x41c4a448fb94e2 0x28940a2890716c3))) (q (q (w 0x2896413816902ce 0x17d25b1c0cb0301 0x15d450b4b698a8e 0x41c080894096d7) (w 0x2dbe2b88a1696db 0x2a6a5b8c23b04d5 0x5a40b2892f011a 0x241c50b8b6b0212)) (q (w 0xe442104a9b96de 0x2db40b2839181a2 0x241c50b8089125e 0x26cc2f7882496e7) (w 0x59c07181070262 0x20340cf8b7302d2 0x1fcc5b78a631536 0x28925b9c90716d6)))) (q (q (q (w 0x4c45b984a90bde 0x41c080896302ce 0x67c50b8373120e 0x2dac5b984a90fea) (w 0x28960e5888892c7 0x5a40b28391125d 0x241c50b89630723 0x24bc0718390925f)) (q (w 0x2a6c4078907142e 0x2dcc2548b6f14c6 0x241e51288268723 0x1582497ca51055d) (w 0x28e4156456186da 0x1dc250bc20312c7 0x1a5a512c77d0202 0x27b412a4a39833e))) (q (q (w 0x6840cc8a2294a3 0x29c436b84c294c7 0x1b5e10f87568987 0x2a2a54dc23b0b4d) (w 0x2a2e10082710382 0x16325b5c9ef113d 0x17041844b6f8c2e 0x2624100430985c2)) (q (w 0xb9c26d8a228b83 0x2dd603a820496e7 0x29b25bbc5fb1661 0x29b6210841b005a) (w 0x2946528802b04a9 0x2c424b1c963040d 0x16c42774b118846 0x181450b4b798b5e)))))) (q (q (q (q (q (w 0x41407f8924942f 0x14005810c96f7 0x9e40828b6296fb 0x286c2fa4b7f84fa) (w 0x2e0e0cf88869703 0x1324266849512cd 0x2e1e0368168970b 0x9ea213c4270995)) (q (w 0x5a2541c0ff1506 0x134429a4b89805e 0x23544aa4b8b8396 0x52e0a5839091ab) (w 0xc5a5c6c2570495 0x2242ed4b8f864e 0x2e4e09f81669723 0x17e02f80611445))) (q (q (w 0xe025cac4d10b49 0xe842c64b978602 0x2e0e5c1880e9733 0x12f25cdc14102c9) (w 0xe741bf4b9d891a 0x229c1808382973f 0x184c4694ba190b6 0x2986530865491a7)) (q (w 0x180c23f893b08e5 0x884004493b8c0a 0x2e9611087469747 0x20aa5d3c1ed03bd) (w 0x6ca5d4c00f135a 0x121c26484730246 0xbcc17a87a70a5a 0x11ca5d5c2bf0c0a)))) (q (q (q (w 0x5fc350848715ee 0x181400687470012 0xa744ce82bf1756 0x34004894a95ef) (w 0x14fc34c4bab9056 0x15bc2b485f90d9a 0x3400486a1090e 0x121c5024bad8c06)) (q (w 0x1cc45d6889f0f4e 0xa8c3018af70d86 0xafc4ce82d9158e 0x118c16a8ba91756) (w 0x25024cec29d0532 0x21dc57bc00d0012 0x118c16a8ba9133a 0x252a4cec29d0532))) (q (q (w 0x21c4958bad85aa 0x7e40b2816701ea 0x3d40458168975f 0x2eb65d689809763) (w 0x2ece41282d51019 0x1fa2572c2d915c9 0xa64572891105ae 0x85c2b981b0976b)) (q (w 0x2ede38e837e8363 0x2c325dcc60508e6 0x15a440b88190686 0x1e5c40e89270ade) (w 0xb2c30286031222 0x2ec40d881f9059a 0xaf45da829903da 0xd0c1d08bb89223))))) (q (q (q (q (w 0x15bc2b4882f1062 0x1d5c0b284870262 0x3c43de87991042 0x20c4888bad05aa) (w 0x6c4036808f010e 0x7b45da8bb31762 0x2c3614c82bd0596 0x225c5d8800d0d99)) (q (w 0x75c04381b09777 0xae41a189b2977b 0x2ef40bf81810f86 0x15d45dd8bb1177f) (w 0x2b1c5d48bab0ade 0x118c4ce82d905aa 0x267614e8299161a 0x26cc5df81711275))) (q (q (w 0x1a64350839d0262 0x1f0c00882b90d9a 0x20c2b78569057e 0x6044a481b1011e) (w 0x26b45d88bbd02fe 0x2ea62168aa8961b 0x2c325ddc47f1019 0x2b1a586c99d0532)) (q (w 0x2ef659282bd05b2 0x2c3614e8299161a 0x26ac5d74bb5976a 0x2d344888bb2975f) (w 0x12fa488c299161a 0x1d5c1cf817112ae 0x6c404780831042 0x12343028603000e)))) (q (q (q (w 0x2eb402a81b092af 0x1e645d789571762 0x2eaa4abc2cb03da 0x20cc4ab8baf801e) (w 0xb5441588270f7a 0x26745868bb51222 0xb74151829d0532 0x29c4352837e8f7b)) (q (w 0x29aa352c3a10686 0x1814301834315d6 0x180c5c085d49223 0x181430186a492af) (w 0x14fc28489568d4b 0x2676015816892af 0x2bae078814302d5 0x24ee1a1839f1275))) (q (q (w 0x2c36043808b0315 0x5925c0c08b02fd 0x16ec2eb4bb581ee 0x2efe1e882668b77) (w 0x2ea630183d11751 0x2f06282856b09a5 0xbb41f04bc38a0e 0x1fca5e2c41f062a)) (q (w 0xe9c42d4bc788fe 0x11fc3d84bc9873e 0x50c4a44bcb88fa 0x29b25e6c827028a) (w 0x20ac007410b8216 0x4240b44bcf8286 0x180c10f83d697a3 0x5bc3b94bd38c0a))))))) (q (q (q (q (q (w 0x5bc3cc4bd58f2a 0x180c5564bd78eee 0x2f163438bc497b3 0x2f6e3d7843b0ed9) (w 0x2b825eec03900bd 0x2b863028603073e 0x235a5efc0d30495 0x4242814be1874e)) (q (w 0x2f860b98be08a07 0x424281800704a9 0x140e2818109133a 0x267604580871759) (w 0x118a5f1c50302d2 0x2f8a5d5cbab05aa 0x85c0e98bad020e 0xa7c4ce8bab0442))) (q (q (w 0x15d45374be38a06 0x1c0b580d10ae6 0x11fc3cc4be58202 0xb544154be7904e) (w 0x29b25f4c00f08c6 0x2f9404785730dee 0x2b8237bcbe30202 0x106c210842305f2)) (q (w 0x5b4224880f15c3 0x19b406887970836 0x20c493875502ca 0x1c08081b100da) (w 0x6c2336c2d503f2 0x19b44ce8b899712 0x8843de87750dee 0x140c14f82d508c6)))) (q (q (q (w 0xa7c16a846303da 0x11245e6466d8a06 0x3440b6841b15c2 0x2fa416581650f32) (w 0x267441087570202 0x1b4045808f0106 0x8840e981b095c3 0x4040178bab175a)) (q (w 0x19b43bb8ae102d2 0x140c14f87bd0dee 0x1cb416b88048cdb 0x19b6281866d15ca) (w 0x16437bc2dd0361 0x59c0808107175a 0x140c16b87e902d2 0x15cc5374ae185aa))) (q (q (w 0x23c080816501a2 0x1fa4570808b1256 0x24ae16a850305ae 0x1892570c34306f9) (w 0xc9448784170202 0x13244d784cd0782 0x15d42b48093175b 0x140c495880515ca)) (q (w 0x20d44ad85c697c7 0x1c2c2c3853d0a7e 0x111c22085d90e4e 0xa043018be30846) (w 0x14242b7882f1056 0x19b44198573105a 0x20c42ba88210742 0x140c4028ae50ad2))))) (q (q (q (q (w 0x2f8441345c79256 0x15a441688310b8e 0x1ddc14086050ae6 0x2b9433688330f7a) (w 0x171e281892b100a 0x41c4a580590361 0x20c0b481670202 0x2b942e387570446)) (q (w 0x171e281892b100a 0x44111817f0361 0x59c0808107028a 0x2992336c5c702d2) (w 0x21c008492b8286 0x19b2532c08b0106 0x24ac53281690212 0x4244d8466d8b8e))) (q (q (w 0x1e9c49d888495cb 0x2f8614f80089277 0x2e060eb892b1701 0x2e040b4810702fd) (w 0x75e2e381d71256 0x5a408381090ded 0x121c4a346f783ae 0x1a641d082c11772)) (q (w 0x2e061a1806d0ad2 0x26cc350856f0d9a 0x1f0c33681310282 0x1bdc043808b011e) (w 0xae2336c5c71256 0x21c336816516c6 0x171c0eb86f70116 0x1ec04089b083af)))) (q (q (q (w 0x1f4c085466d8212 0x5144d8808d005a 0x118c16c8b188def 0x25c23e9c29f0536) (w 0xaf43e949719256 0x26023e9c5c703ae 0x220258cc9e705b2 0x2ee65e587a1091a)) (q (w 0x16ea5f1c5ad0ed5 0x2c625f2c6050c06 0x25c42e34ae595ca 0x200424388d092e3) (w 0xae258cc7951006 0x26bc2534beb8492 0x9745f54bed8992 0x594084816700ae))) (q (q (w 0x75c4b88ae5028a 0x1ed24b8c5c71256 0x1ed621986050c06 0xf44572c6051629) (w 0x1ae43764b15890e 0x2fae26888148d73 0x2ac058836b00d5 0x2fc623b88d097df)) (q (w 0x2ef25f9c3d117b1 0xc7c2c64bbd8576 0x18dc4e0870f0702 0x180c01d809d0c66) (w 0x31bc3a10c0a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(10,67963555842068352477073370509482319890),(13,95663820357678),(16,130868802688602808906743815),(34,247615513981987629636415406086),(41,792727552393306248),(47,16616688715103144019930474951534026758),(84,8301953677456122576942),(96,111838108835818465202454612),(97,8117522241875204046988),(111,123708816728209),(133,64987511364639414771900551),(138,673463561990712115465021431822),(143,13892796561),(153,127008090284167),(165,95),(170,121508115734677),(172,995414277253963912),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(195,14905419600110310195234),(196,95117554827398),(197,99515601338502),(201,194620672491619),(210,12765570287955625000983),(214,316943783365310188883261644862),(215,8486326532155951661190),(216,6715407572583371096198),(217,1228827),(219,136128068501605072126751663333406916403206),(220,9298240000217162956846),(230,2170465435547780508135207559380998),(231,13355924648406880313355),(232,2028384577127457100133599765872650),(235,118209916559423),(236,1058448728715903115),(237,837765199746654346),(238,1053937981860438154),(239,1053944578930204810),(241,1103507267864068296),(280,16616688732438838669006218255830958086),(284,1085492869623087313),(288,11289668611578937106450),(292,100067639189650),(293,102266662445202),(298,837770147146154130),(303,623997044287575777868986876104),(307,316950433268988321034756644893),(319,842273746773524627),(340,118761685704775),(353,1008927826257715356),(360,103366736668787293322403865),(365,4828247463051697865716831886419456869456289802),(372,14794739153262386675778),(382,2150183031385254387290908018622474),(383,76473745668182069678473425),(386,14429692051),(388,247614002861602096447494873094),(389,118761685926041),(390,626472924366164552817562976456),(391,112443752373287389384835154),(398,1121515068766748853),(400,103366958029718377263194191),(401,129661131472797063147208712),(405,13355909257),(412,7969930299079226622057),(416,101167352037427),(421,871548477452536443168008413201),(422,6775141880085588885621298107613254),(426,1630361895557636173),(428,12322848430735546228806),(429,76473745650164372365574357),(456,1835103),(459,38689205319407381120532512),(460,1139536065151566024),(489,2028466291749516060052333485178886),(491,2596428236360868531539409442701329),(492,12470404365078758055954),(493,972895731307430035),(515,118211594076231),(524,819741454247182390),(531,8412728726838685819080),(538,76473708734157127096631496),(543,127005270589486),(545,1121521666105204940),(546,118211795427475),(550,16711549081),(558,1117015867454570701),(559,1117015867454570648),(561,100067639132214),(590,1139536064882999453),(591,38689094629935189450014746),(593,138553499295900),(594,136904768422069),(609,21270183513565901648517269677773553696),(617,1917155),(618,1884387),(619,1067481768574460076),(631,2028448957264014187371642338213922),(638,466993),(641,14429929655),(648,20106703344301110340738612848971055138),(652,114852675792889122701271132),(653,13282196222757367775272),(654,13282196226605859799080),(657,9298280541963283005641),(659,136355080093896),(660,136355549880537),(662,121510263619771),(678,2271899778577775247328590166507564),(679,14228807831),(680,13429788193594314162220),(681,118761685942470),(683,15101263965),(685,1139547061341618381),(686,1080994218401956012),(687,9298226494919463903404),(688,1135039063399309484),(711,9187505493132019638479),(714,125356607938735),(733,2596448045819348736855267885908000),(736,15975159617400802197542),(737,1080964527561056400),(738,138555110105268),(739,118209983750207),(740,138554908508340),(742,227808473500905415388657041433),(743,118761684885575),(749,13624262795),(759,265742617134972950),(761,871548477747684348347026112544),(768,10403078286),(771,233105055793214),(778,14351864145614343323654),(779,3121521),(780,127242025229758921382625287),(781,14942159955973048975366),(782,15089733908562725388294),(783,15089887040847405711394),(784,1204366),(785,1507501),(786,14832787602),(787,1013428677844312214),(788,3547451),(789,15101296841),(790,14315123789751604543522),(791,14499591230488700059682),(794,3481873),(795,2292107901804066561900119276527630),(796,3547409),(802,1135044010866049236),(803,3547417),(804,3416349),(805,3514653),(806,3547421),(807,14794739135668052885538),(808,4722929499349828993086),(809,900817241850847366),(810,237503102304318),(811,229255959691314),(812,9298280534815652061385),(813,4722888954308798857278),(814,1139547610493149365),(815,136351657099416),(818,166584602312766),(820,2596428235151315378489095767769102),(821,11326598117525976858630),(822,968374534997680271),(824,1139547061006074073),(827,3547447),(830,10335953035),(831,32341053336695239856046094),(835,14564352146),(836,1040449725315375251),(837,14647165200672710262850),(838,80273610948675),(839,3318099),(840,2028448957264014187361744988487686),(841,14942313105852063088706),(842,80273610948709),(843,1035908187906162790),(844,1080944184179867760),(845,15052993570294320398402),(846,3039575),(847,16979968046),(848,702641815480746012),(849,3187019),(850,2535581007247460636867287574519822),(853,3481935),(854,3514703),(856,3187027),(857,1116972981198831736),(858,3383639),(860,2596388618048186549767877198872598),(861,1950092727471652890),(862,3514711),(864,13023977838920633810992),(865,3383643),(866,16913440989),(869,3514715),(870,1053922586415644778),(875,6862837375892594237487),(876,1414189110826229786),(880,119311374639250),(881,3121511),(882,316944992291134308760995618878),(883,2596428235151942711924780267995153),(884,1135044010127851704),(886,12617996334815991488534),(887,4612122917624927993888),(889,3383659),(890,3416427),(891,64986662710813839540240527),(892,2974031),(895,10067517575),(896,13466573562360965169186),(897,86321730314382),(901,3481969),(902,826976288808761382545797021775),(905,3121523),(906,1135020363916157006),(907,3449203),(908,12617996334815991488582),(910,2842959),(913,963856087936098331),(914,12282183827),(918,9187316319954550644782),(919,11584965139944509423645),(921,1139547610225058000),(922,7932937716893443678254),(925,1013428126947156118),(927,316946805790553202896428195902),(928,3383667),(929,209465555796030),(930,230906032537662),(931,1026919683100868754),(932,188574834868286),(933,7896026202252887867535),(936,1711489363026616436),(952,684627416971264024),(969,8633918497494601515146),(986,37783396384898398495891481),(988,6899902018972895789110),(990,12416393279),(991,316950433158366405036788400176),(993,927821796849270862),(995,136128068501605072126751663321861440331782),(997,4722789855323438333978),(999,123157382922336),(1000,1562783159517790234),(1001,136903627579455),(1003,255044061207253066431230197774),(1005,255044061207253066431230197786),(1007,1163291),(1009,221199),(1011,138550546104444),(1019,104575551798932480008347677),(1116,8264925050529462878257),(1117,12322934001327489499206),(1118,125359158403281),(1119,3383655),(1120,968356393055805575),(1121,2941231),(1122,9150621011627119288416),(1123,9150666047626010296409),(1124,3449209),(1125,93694961032856553415557145),(1126,13909421554458692288560),(1127,62871522002217068389302406),(1128,4612231004565740707896),(1129,13577312604388730871887),(1130,1139547610225057999),(1131,2454451367624149564049094705676313),(1132,2596448045819348736853068325781536),(1133,13872496542763753201752),(1134,227057741840446),(1135,20771641895413477735266988153133924386),(1136,38690090862203211029659704),(1137,316950432973853928303955804189),(1138,38689205319405182097276960),(1139,3383611),(1140,8855473062466563088465),(1141,3481959),(1142,1914086473058533414),(1143,207266532540478),(1144,1612416766616059942),(1145,118211594494102),(1146,38689795678274732618809406),(1147,1026937277300465809),(1148,91277699689437103546294314),(1149,21270183513565901021192847237761589262),(1150,1080949679992873053),(1151,235304079048766),(1152,16617195862012337906097615151594356742),(1153,10268819591),(1154,106389641527148872540037137),(1155,8634085135073625366571),(1156,91277847263391892245962766),(1157,118209782169742),(1158,1711436585998581813),(1159,118211527385238),(1160,309519165923766794971609817114),(1161,123709018415257),(1162,16174743727),(1163,316950432973853928303418933277),(1164,132506252411087),(1165,14429667481),(1166,14429659278),(1167,316941969902793790644660994074),(1168,84672663699510),(1169,13892968602),(1170,963850593868234838),(1171,819733752497750062),(1172,62871522002217068255076486),(1173,14429937811),(1174,9297816617319285096494),(1175,18740527172059268993302554),(1176,3514721),(1177,125909182128248),(1178,132506252411081),(1179,2744623),(1180,3449143),(1181,38053695025364069216423018806227714065),(1182,2842939),(1183,3416379),(1184,80273610948698),(1185,3121499),(1186,828762948898046099),(1187,1134987379708313724),(1188,1008886590141939808),(1189,837749804301860922),(1190,837755852756664378),(1191,1135009372759793820),(1192,1135009373028253852),(1193,123709823754385),(1194,1139536065151566031),(1195,309521584107542001946609573944),(1196,1139536065151492249),(1197,1139536065151606984),(1198,14362984543),(1199,10537320595),(1200,3481903),(1201,18740527145033272645697550),(1202,11437814525719537303574),(1203,1026944424327389391),(1204,38690238458673798842925112),(1205,38689205319407381657403424),(1206,125903880405126),(1207,7822338331537795268742),(1208,14429921343),(1209,2810167),(1210,16980418780),(1211,3449175),(1212,16617195862012337906097615151594414103),(1213,1139544860908986573),(1214,1761415),(1215,38689094629935189986885658),(1216,819735405792378934),(1217,55919313100224310939861132),(1218,38689094494803559316766734),(1219,100615582810248),(1220,3547439),(1221,118761685434515),(1222,12654745684133082873870),(1223,2810191),(1224,9150404798711757217846),(1225,3416445),(1226,117659623145530),(1227,13892796555),(1228,13893066891),(1229,8301854572422441320502),(1230,6863008546769201127487),(1231,1040456870530523311),(1232,1135006074023149614),(1233,117659825176662),(1234,14315123807345938333762),(1235,136904298651801),(1236,11745312907),(1237,10336018579),(1238,12550611091),(1239,15101264077),(1240,824241204979908742),(1241,102814740168794),(1242,102816082477195),(1243,136127403826747570550662301185919206703114),(1244,1117016417008984216),(1245,2176963526167573512214),(1246,1414164371814670362),(1247,63145348290971402350453408706802966557),(1248,3383631),(1249,2892111),(1250,2596388618048186536252679733690382),(1251,3416411),(1252,2842967),(1253,28413151371729298604474394),(1254,12765570287955625041946),(1255,9298172437973059895374),(1256,9335137992517120303182),(1257,1135004421198839854),(1258,136354475286653),(1259,136355549806721),(1260,1117015865105063990),(1261,693282995252667918627511648273),(1262,1135039057694302232),(1263,123707340300424),(1264,126450683011155),(1265,2028466291749552967052931537059858),(1266,13208413754460270542886),(1267,783706608773414958),(1268,1053965465020031072),(1269,1117019166458519654),(1270,126455515504774),(1271,16711983288),(1272,20771641885508748347590385332159676450),(1273,1135030261869445213),(1274,138554573168849),(1275,2028466290842674116885172300431366),(1276,1116992771535577142),(1277,316949224232533276310196650032),(1278,5132043911673302753455253155807404),(1279,9298280537014742220980),(1280,1116994424628682904),(1281,3039547),(1282,1711438235534565468),(1283,837770698043064486),(1284,837755303000883335),(1285,1035927975893524519),(1286,1026944424528707788),(1287,35062464758534897664311318),(1288,1135009373095297180),(1289,15200693644016407478328),(1290,98967926194222),(1291,28714165156854513428414478),(1292,123709823844433),(1293,3121529),(1294,11474154062865580212238),(1295,1482928),(1296,1121520016703504534),(1297,2028404384168011861222355525255174),(1298,5608490317826732245016),(1299,3416435),(1300,35062464758535447755767830),(1301,91277847263391892178780174),(1302,55617118538808251510825103),(1303,119306676412550),(1304,1666400589724663858),(1305,13651153631024446398519),(1306,1414164371814670378),(1307,3039535),(1308,69518621698681120282239015),(1309,11437260581316170539030),(1310,9150422825756194070571),(1311,1026944424931295389),(1312,14429569159),(1313,13208332681418425950255),(1314,3121467),(1315,13892763783),(1316,114852675792886373586575389),(1317,13245041498890371907606),(1318,1711498159119638644),(1319,13356005721448725102666),(1320,69520097640890996886749327),(1321,7895891077217273716791),(1322,1666385743700254775),(1323,11476877451),(1324,1400971),(1325,3481963),(1326,9335169523762295701716),(1327,2974007),(1328,4722789855323438333994),(1329,17115838850114959986196219847254360074),(1330,96217066496016),(1331,113809252540462),(1332,8006823787225169404044),(1333,14020102025498623565916),(1334,8486470663288824971407),(1335,8486470663288824971398),(1336,111225898334040836727767088),(1337,3449191),(1338,316950433269001833483308630045),(1339,123709555384531),(1340,128656552321179),(1341,1026944424662982860),(1342,1121521666642092236),(1343,129758144315562),(1344,1026942225236984008),(1345,12349530259),(1346,100616455241875),(1347,113643749955257344492765209),(1348,792729753295831182),(1349,51513710587401913503921931202173648918),(1350,136903694680169),(1351,75264635363109006095352008),(1352,1026944424662892697),(1353,316950433269001833483308605457),(1354,1914089222441615402),(1355,1013423729169449105),(1356,8486326530506415587462),(1357,1666395639304904759),(1358,1035928531287302278),(1359,1507377),(1360,37783212016548399215534128),(1361,7674746351355872551052),(1362,97318457286702),(1363,100066095317046),(1364,316941969902793790644325449754),(1365,131953543463056),(1366,316941969865886788396133883930),(1367,13892763793),(1368,12654745688531666354198),(1369,1589839396059447359),(1370,228707009282110),(1371,316950432568012044583183843357),(1372,113643491664796120766554137),(1373,9335151511563212128460),(1374,38690238436163497690366014),(1375,1855553423610380396),(1376,123709823770769),(1377,38689094494809606832078874),(1378,38689094494807957900247062),(1379,98967724851246),(1380,1441849),(1381,15101296721),(1382,15975159621249294188566),(1383,8486475169637500305608),(1384,616567892894588977933727752392),(1385,1414215499306721322),(1386,316949224343254281396377288766),(1387,1035929081647349934),(1388,13208413754460270772294),(1389,12550643854),(1390,1035947225669755031),(1391,75264118786712700272099528),(1392,100949253964441708053258310),(1393,119311374639255),(1394,227808473537925018619830550550),(1395,14056842373115293614106),(1396,15101239504),(1397,102814606057614),(1398,100949475365906288218857546),(1399,1040450275608510671),(1400,1612380482799722594),(1401,1228939),(1402,316950432973840415854866948125),(1403,1026919682630893658),(1404,136905573990583),(1405,131957033582792),(1406,190773858123838),(1407,12655042961844489355320),(1408,125355869577355),(1409,1661898639633449068),(1410,842273196279382070),(1411,1013427025824710702),(1412,12215099446),(1413,203426093613138),(1414,99517547561103),(1415,8597119583838369095820),(1416,118207567044679),(1417,132506252443855),(1418,309512516130760106315530584086),(1419,4722929496601049923646),(1420,5111781290973735442714372600168494),(1421,14020102025497214083123),(1422,824254399454986286),(1423,932345738515636270),(1424,15532703509397612847192),(1425,972895727079514247),(1426,12550848566),(1427,132502828924974),(1428,13318999627365622546498),(1429,20771479616325677961960456857401491490),(1430,124524082331787358938792016),(1431,131953744789648),(1432,16913440980),(1433,221207),(1434,6715258919705907961910),(1435,118761685434451),(1436,136903694680181),(1437,66498447057536491931697290),(1438,842273197286178962),(1439,11585037213481465929757),(1440,16174743697),(1441,10066550799),(1442,8855256889683039871030),(1443,1040450275608019079),(1444,12215279762),(1445,828762947153215635),(1446,833265998165647414),(1447,1085492869623152852),(1448,1666395640378646583),(1449,103366958029716727928578070),(1450,1085492869623152855),(1451,118761685917897),(1452,15975159617400802197518),(1453,1261583),(1454,16617195862012337906097615703833329682),(1455,1040433780786086023),(1456,8265109701964690702432),(1457,98416425255046),(1458,136905572950073),(1459,9298280528218313654452),(1460,14020102025498824892461),(1461,15369437304),(1462,118207634554970),(1463,14056995507048368701488),(1464,11437260581316170539046),(1465,245127845437653925773738852358),(1466,91276814245717717129936913),(1467,16443482324),(1468,2454461270236994620042337027686434),(1469,963870935705796694),(1470,963870386017198219),(1471,101167352037514),(1472,17083251900258464317587494468141679165361960992785),(1473,8486511180284925698087),(1474,1026944424595808413),(1475,1228815),(1476,6715407572583371301006),(1477,13355929156956256165935),(1478,12483715218),(1479,1035947225669755014),(1480,13893197963),(1481,10537255051),(1482,1666395640982986802),(1483,100949106390486919353589774),(1484,111225898279992691517685777),(1485,12550643862),(1486,871548477895258300936769241117),(1487,100949475338883040650280974),(1488,6774919088359350094984720541106190),(1489,1026919682966675591),(1490,8412526043962652614802),(1491,128655344099466),(1492,299610809352798466244706828314),(1493,6863008549519725051967),(1494,8855450584058429030544),(1495,1026922981702860858),(1496,11745304711),(1497,102266795933759),(1498,12282183833),(1499,12802463769505168965646),(1500,138548934877277),(1501,819708464736944157),(1502,102816552435775),(1503,316950433268988321035092189213),(1504,127558852591782),(1505,127006881923177),(1506,69521167678165653793161350),(1507,783679667717914653),(1508,1080977166776803345),(1509,1134992874514653275),(1510,1008891537675518010),(1511,810742501329756218),(1512,14429905038),(1513,279807093454690238819551412241),(1514,6420169582762187407393),(1515,6862891440531216744481),(1516,240187873930756292923244126234),(1517,9150287705671201398812),(1518,136123913954110099019494177768791812939782),(1519,116010960453811),(1520,1121521663957368967),(1521,1134986279055695888),(1522,299616551934913580619765579808),(1523,8264979100320718872634),(1524,6863008549519725060159),(1525,1035927977034801206),(1526,1135030815652741276),(1527,53199082445646305766228104),(1528,8154023897059402702904),(1529,240187873930778810921380978714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521361,get4 s2521361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d525fac16d0ea9 0xadc10b4bf780ea 0xd1419e83d297f3 0x2fee15d8ba287a7) (w 0x1e145fec02f17f2 0x22c0b38bb102d2 0x5140b34bff977a 0x1b3448887c29803)) (q (w 0x2684243856f0aea 0x1a640fc82c10576 0x59c4d98131044a 0x24465de8c0105be) (w 0x1ef45758c010d42 0x8240c082b895d7 0x24b20c0c2df010e 0x15bc36686a50582))) (q (q (w 0xb7c10c82250d32 0x29943e181811366 0x21c03687bd03f2 0x2bac4d68bbd011e) (w 0x50c10982b8925b 0x84c5b181648427 0x2ef404387710286 0x59a575cbff125a)) (q (w 0x30043b84c038286 0x300c5758bff125a 0x602496c2bf15d6 0x22c0b2810d03ae) (w 0x59c496810f177a 0x22c5fd82168303 0x82e1058bf883af 0x225c0458bfd02d1)))) (q (q (q (w 0x5145de856f0d9a 0x14b42654aeb8302 0x21541e0816d1276 0xbd43d3876110ee) (w 0x88c0eb82ef05e6 0x5a40178bf90416 0x2ef404585690aea 0x60409882bf125a)) (q (w 0x25c408641d795d6 0x2ef410881691222 0x75c350892d021e 0x82e0c08145057e) (w 0x23c5328b810f85 0x14b60a289410262 0x82c29682b70361 0x51457581d70d42))) (q (q (w 0x6065de82bf0302 0x84c0c041d79806 0x129a0ebcbbd03ae 0x592105c2eb05da) (w 0x6040a181d70196 0x75e5dc89f28303 0x1b02109c20b0c55 0xf5c48285b713e2)) (q (w 0xade0b683a71526 0x14b623b84230991 0x1b061db83bb05ed 0x178c2f283330a49) (w 0xbb429285e69223 0xfe648885c907f2 0xf0e1e182eb0789 0x16221e2c39d097d))))) (q (q (q (q (w 0x1ab41bf45258a12 0x1726258834311fe 0x24b62cc85650a4d 0x11ca49dc7170b51) (w 0x1c18a49f38686 0x23d2575c3e10aa6 0x14d247ac60b0a7e 0x24dc1024b818396)) (q (w 0xec01c84ee977b 0x223c30888b697f3 0xa6c13c49d593aa 0x1344476860697f7) (w 0xb5c09b849e91db 0x2ff63de812a893f 0x2ffe41984330eed 0x300e40d84330ee9))) (q (q (w 0x25c0b3813102a1 0x29c4180838100da 0x27043858817102a 0x1ce42b785730c9a) (w 0x20742fb873d0e62 0x1f4c2d5880b0bf6 0x20642f385e102da 0xee419787551012)) (q (w 0x181430183bb075a 0x2c243cb8477072a 0x2a3a04bc4cd0992 0x16462f085910ae6) (w 0x17ee04780830781 0x25c17b83fd0b21 0x204c4d784cd0992 0x98c0f78462812f)))) (q (q (q (w 0x202c2e385e505be 0x108c04b880f085e 0xb5415382d70fd2 0x82c2ba83c08b23) (w 0x88c58484630592 0x132416f822503de 0x203c2e389af099a 0x206c601843b1016)) (q (w 0x108c3f487750b22 0x164616a82d7054e 0x23c04185690781 0xb7c13982168b8f) (w 0x89411183c08fa7 0x51a602c0590fa6 0x3fc2ba8c0502ae 0x26bc266816902ce))) (q (q (w 0x1aca0abc4230992 0x55a602c7710866 0x108c4d784cd0b8e 0x1f4a0abc591054e) (w 0xb2410541d383a6 0xa6c2f345c7858e 0x268c0078c048fa7 0x7bc2e38ba3001a)) (q (w 0xd2603c2ef05be 0xd60458105034e 0x3c09e82cd0425 0x74a604c2ef0e4a) (w 0x21c00681690442 0x74c602892483a7 0x301c14a80351812 0xc9419885030fa6)))))) (q (q (q (q (q (w 0x13240ab82ef065e 0x16441538423099a 0x55e0be8b7e806b 0x7bc5d1800d001e) (w 0x27bc2f282df04c6 0x10b45b54c078536 0x10cc3c04c09910a 0x10bc4464c0b885a)) (q (w 0x21ba605cc0b0f1a 0x10ec3be4c0d8a06 0x30342818c0f90c6 0x108c01a8c071816) (w 0x2a1201ac591054e 0xcbc0f14a8581fe 0x78e26689af0992 0xf025efc25b17bd))) (q (q (w 0x21ba606c2ed05e2 0x22c2605cc0b181e 0x10bc4264c0f8686 0x96c13c4c118ef6) (w 0x106c5ef827a9827 0x1c4e38985f497bf 0xca620b8329159d 0x1e22371c6e309e9)) (q (w 0x5f260ac889085e 0xfcc1f04c17801a 0x1fc4084890e9833 0xcbc3e988010866) (w 0x2c1c4d784cd05ee 0x2f7a60dc7f90846 0x1fc43968af90212 0x1fd421d842f1002)))) (q (q (q (w 0x164401a87731836 0xb5c30182a70846 0x7bc1308ac6806b 0x1fa407b8bfd05be) (w 0x2e922c8c7bd0846 0x96406389a31812 0x3dc2818bfd04f6 0x1ef416f82210846)) (q (w 0x2ff42f28990818f 0x203c231826104c6 0xb7c1108423018e 0xb5c15385910f7a) (w 0xf2063c03505aa 0x56411182598662 0x2ec426684c905be 0xcc426645918f7a))) (q (q (w 0x2c1c4d789df05ee 0x31c2c887f90fd2 0xb5416b86030846 0x2a4449a4035806a) (w 0x1a742d440c785d6 0x26c234ec3d10dda 0x42448581450286 0x3400786cc8e5b)) (q (w 0x242e14f889717c2 0x102c206830113c1 0x2e9611484629323 0x2f7e40c839d1011) (w 0x259a5fec22708c5 0x8b2604c4cb0882 0x135a60dc2390d82 0x104457141f383e6))))) (q (q (q (q (w 0x2b8e1fe8b7689af 0x157a5bbc0d10c49 0x4245bd455f89ce 0x2d3614c8b4c96f7) (w 0x1d1a538c60b14e1 0x18245024747801e 0x30763058a6a940b 0x1bfa60fc4af0dd9)) (q (w 0x2fa45d54c2181ea 0x1c36258870c9757 0xc825abc32d16ad 0xbbc29143218962) (w 0x6e61c881b88a47 0xf125b9c17b16e5 0xbd41ad43c58c26 0x2d7e0038b5e86b7))) (q (q (w 0x6b217ec2e305f9 0x13940f141ad8962 0x24464f7891083c7 0x2b52085c0290215) (w 0x144944ad58c1e 0x25a630489689253 0x2caa39fc6130e7d 0x12c43ed4b2b89be)) (q (w 0xf5e30983d68fb7 0x2a4a4f8c4dd13e1 0x137c46f4a938c1a 0x298e0ba8a6291bf) (w 0x130a288c4dd0a21 0x44408a44c38c16 0x2cb63078b2c822b 0x1c62168c4ab05a1)))) (q (q (q (w 0x12b45cf4719895e 0xf1625683c4973f 0x1cfa28cc60f0a31 0x12c437244ad895a) (w 0x1cfe30689168dcb 0x1f5a48bc4af1395 0x182c47d47d78966 0x20545a9880891f7)) (q (w 0xe024e5c5730aea 0x12ac180839f00ea 0x904025866a8957 0x11bc05c80e704a2) (w 0x307c2d485a308e2 0x90630284d107a2 0x2eca128c82b175d 0xe0435489770e32))) (q (q (w 0x123c595466b8c0a 0xb243cb881d140a 0xc042b9881496a7 0x1b401a866b8cd6) (w 0xb5416b87e9124e 0x25c3ba4baf854e 0x2ebc40584490b22 0x2ebe16a82d70fd2)) (q (w 0x20745f4c4871409 0x106400787970592 0xb7c40681650442 0x308e40989710202) (w 0x206c611866b1015 0x1b43988035175e 0xa9c045899d124e 0x19ae16a82d70fd2))))))) (q (q (q (q (q (q (w 0x13040b88aa70f2d 0x22c01a86050c06 0xb5c3f480830eaa 0x19ac4074aa785aa) (w 0x19ae36782d5154e 0x1edc40382c716a5 0xb542898515049a 0x15bc5d3821696a7)) (q (w 0x25c40868b7d005e 0x59c06482df0f7a 0x16fc40e4ba782d2 0x206c538829f0bc6) (w 0x1cc42b78b53102e 0x141c1108bab0b16 0x20645d382190b1a 0xb5c3f4866b0ad2))) (q (q (w 0x1c1430182d5054e 0xba428b864e8cd7 0x2dc1f480db0c76 0xd409b8bd9029e) (w 0x206440887b7100e 0x8845d5824d044a 0xa9c111875502e2 0x2ecc16a82d70fd2)) (q (w 0x1b54326870b0b1a 0x152c2a484c10db6 0x2a4c0b8873f091a 0x2c241648797103a) (w 0xd43028603021e 0x206411187550432 0x1fa41108bab044a 0x2de15382d505ae)))) (q (q (q (w 0x207415b85e31035 0x2c2413182c90f2e 0x1edc403860305ba 0x8845d5824d1022) (w 0x181401a82190eea 0x89440c82230eaa 0xb5415382d70fd2 0x1b54385858d0a0e)) (q (w 0x206405b8775120a 0x86411182250eaa 0x1fa401a86050c06 0x85a06dc2d505ae) (w 0x36c5d342b79712 0xb5415382d70fd2 0x203409b8bf281b7 0x202c0b98b090f2e))) (q (q (w 0xb7c3de89710eea 0x1fa40418755006a 0xb5440780db05ae 0x10c0f48a228a2f) (w 0x27404d8037037e 0x162c2c6824d02e6 0x2dc40c8bab0eea 0x145c10c82250442)) (q (w 0x1b6c36a86390e16 0x2a9c1bf80b50eaa 0x1b4493899d0106 0x1814301880f01b6) (w 0x201c16b87e9054e 0x270416a88110f6e 0x8443f440438cd6 0x26a05bc2d505ae))))) (q (q (q (q (w 0x188206dc09d17ba 0xd4c1e040b7816e 0x36431584cb134a 0x5440a6803b08ee) (w 0x5b431c864d013e 0x152c164881c837f 0x17c0df87110b16 0x1edc40386030c5a)) (q (w 0x88c3aa82191022 0x2eac12682251032 0x59c09883730442 0xb5c3f480b7133a) (w 0x6fe153804305aa 0x206c0f4c29f0949 0x1cac2c68ab90a0e 0x86401a86030e22))) (q (q (w 0x8845d582251032 0xa9c16a82d70fd2 0x202c22480968423 0x1c3c19182fb012f) (w 0x206c06c8b99134a 0x276c08c8063037a 0x18e4323809f023a 0x18540df80390422)) (q (w 0x1edc40380350c06 0x89440c82191022 0x2dc4ce816901c6 0x5b403780730086) (w 0x1fa415382230eaa 0x462037c2d505ae 0xd401c82110c8e 0xb5c3f482230eaa)))) (q (q (q (w 0x2540a6403985aa 0x5b4323864d0232 0x17dc46f829281b3 0x2cac317848f0cf2) (w 0x180c164881d0a96 0x206440887b7100e 0x8845d5824d044a 0xa9c16a82d70fd2)) (q (w 0x1904324814c837f 0xec04a81bf0236 0x1d5406c873d02da 0xb5416b87e90446) (w 0xc7c34d403b806a 0x29c4243848f069a 0x1a8c164814f103a 0x18c030862d0c3e))) (q (q (w 0x190431a8649013e 0x163401d81190c86 0xe406c87110b16 0x180c0b6806f01aa) (w 0x1edc40380350c0a 0x86433589c11022 0x89440c82230eaa 0x38c1108bab049a)) (q (w 0x26740b3813102d2 0xb5416b87e9016e 0x307c4054039854e 0xd420c880d020e) (w 0x5a4071816705aa 0x1865be81468077 0x2344550828f1655 0x1be201806080c7)))))) (q (q (q (q (q (w 0x1fdc2d683cd00c5 0xd440d880d090e 0x93436187b7100e 0x88c3aa816d0c6e) (w 0x207411288190432 0xec3cb80390592 0x1dd405b8605133a 0x8845d5866b0d6a)) (q (w 0xb5415382d70fd2 0xe403780968073 0x26740b481670076 0x1ad416b87e9016e) (w 0x1dd415380430cd6 0x15d4404403985aa 0xb5416b87e90072 0x49c07189ca8073))) (q (q (w 0x116401e82611016 0x1ef42c88bb10896 0x88c1108bab0072 0xb5c3f480350c0a) (w 0x10c33586b505aa 0xf244fb4039854e 0x38c2058bb30077 0x1ad440887b7006a)) (q (w 0x267405a830305f6 0x1814036838106fe 0x2e9c493866b1382 0xe416f89711016) (w 0xb5416b87e9054e 0xec24187f68087 0x4f43cb880d13ee 0xc0c05a804302ca)))) (q (q (q (w 0x202c1c0837f05f6 0x25c40368927133a 0x181401c82df174e 0x20443db82d70fd2) (w 0x1b0c4e082d5054e 0x4dc48f40398cd6 0x134427a403b88fe 0x18e0028a088087)) (q (w 0x2e9c11182251689 0xb5c3f485751012 0x1be01c82d5054e 0x1d541d085691031) (w 0xe403789270106 0xe616a82d70fd2 0x1d4c266839f0fe9 0x16644968b0f0666))) (q (q (w 0x2b1c3f781f503ee 0x1ef414d85690ace 0xe416b82df143e 0x180c471406f872a) (w 0xe7c3b540958c0a 0xe7c3ce409790be 0xd404a409f8e9e 0x2de53e8af8812b)) (q (w 0x13da06cca7d0999 0x3fc4a241198602 0x6fe1a187d6829b 0x3434f82cb1631) (w 0xb7c50f82810536 0x2c743fc80350fe6 0x15a40b082d70072 0xa6c2ec88008423))))) (q (q (q (q (w 0xa54563428f8502 0xd7c2888b268527 0x193446481510bb2 0x25424685b70b72) (w 0x200c46c86db0da6 0x1a7c40081e10982 0x1ef414d829317aa 0x181430182df0502)) (q (w 0x1ecc0378039006a 0x4c416b87950fda 0xa4a04ac2d70fea 0x2d3a16ac2df0596) (w 0x1a7c191c9b9094e 0xb7c07b87350536 0xb5404a8b0702d2 0x180c10885690ff2))) (q (q (w 0x25601c82d7054e 0x27b2108c5ad1525 0xb7a16ac24b000e 0xc04455434d8536) (w 0x95c13d435f90be 0x25dc19087f2879b 0x1fc418083810d52 0x1fec3f782df12e2)) (q (w 0x1b42b285690ace 0xd416b8605012a 0x2e3413b406f80de 0x29d204ac0070052) (w 0x1c9228bc6050c06 0x6a44884549827a 0x9e40658b8c8b23 0xa6c50345b784fa)))) (q (q (q (w 0x18d61a680388b73 0x3231bc21502d1 0x41434c80871512 0x226c50f8a8504aa) (w 0x18ee0378039054e 0x21c0b38059042d 0x142457f840c8c83 0x1a5c30286030602)) (q (w 0x4145bd87c30d66 0x95401c803501c6 0xb7c54282810c82 0x15cc31a8039054e) (w 0xa4231dc63b0aea 0x2b2a317c62f0cf2 0x534007464188ee 0x22ac28488b68c87))) (q (q (w 0x19260438b928c8f 0x5940b4805502f9 0xb7c13986368c9b 0x5a231bc0390c76) (w 0x11fc3ae463b8106 0xd430282108c9f 0xfc41e084c68423 0x3072335c2ed05e2)) (q (w 0x11dc5024679890e 0x17ac03781b88d47 0x18aa037c63705ae 0x25c44dc80a917e2) (w 0x180c03782df0f7a 0x18d431b8801006a 0xb34149406f85ae 0xe4037880305be)))))))) (q (q (q (q (q (q (q (w 0x10a037c2d70c6e 0x2b2403740a9832a 0x1ce039809c80df 0x15e404ec69f0371) (w 0x12d404e4635896a 0x18de2bc809d85ae 0x29c438389930a31 0x1c1e0f7806e8db7)) (q (w 0x2b2387c2d70d3d 0xcd403d867d00a2 0x3dc1d084610ea6 0x15c457987ef0e6a) (w 0x2d7c59889e70bc6 0x1c2c2c58395099a 0x1ff429f8c1d0e72 0x180c583806f0432))) (q (q (w 0x1c3c40182a71506 0x1c4616b80390526 0xf4413d87350fe1 0x1e5416987f704ae) (w 0xe414982a70c0a 0x15ac388472b85ae 0x11dc60d84ca8e23 0x1fd458387070e22)) (q (w 0x1fe403786030c6e 0xc8a31bc50705ae 0x178c13d873501ee 0x1a7c1318257058e) (w 0x1fe41538603160e 0x2b1c01c82930a0e 0x1bc31b87ff0452 0x844400432385ae)))) (q (q (q (w 0x98c16385e30f2a 0x1d4c283869f13a6 0x2b1c01c82930456 0x1bc31b87ff0452) (w 0xc8e16b83230fea 0x180c0b88bc70979 0x8ac3a980350c0a 0x2b9231bc2d700de)) (q (w 0x11dc3f983d1026e 0x38c39a87f1169e 0x1fd4583825704f6 0xa9c01a86030c6e) (w 0x18de01c82d70ff2 0x19f419980511251 0x11dc58e80f70e22 0x95c26684cb04f6))) (q (q (w 0x16341ca86350fea 0x63431b87ff045a 0xb5c03782190c06 0x1c1436783230072) (w 0x7bc38782d28c6b 0xa3a31bc2a700de 0xb5c01c80350c06 0xa3c31a8636851f)) (q (w 0xb5c3ca83230e3e 0x1c1e28f85e28c6b 0x2a4c2d582111002 0x8ac3a980350c0a) (w 0x1bc3ca87f5013a 0x1c3c4e9421185ae 0x1fd404e85790422 0x1fca04ec2d700de))))) (q (q (q (q (w 0x1a7c31a86c30e56 0x1bc60d84cb08ee 0x6343fc8603160e 0x27616b809d0c6e) (w 0x1ffc3858b99087d 0x89c11487270ea6 0x180c04e8293051e 0xc8c01c806f0432)) (q (w 0x2a94037409d85ae 0x2b5a04ec2d7013a 0x285414a821184ae 0xb5c01c806f013a) (w 0x2dfc0d3817c813b 0x88c2ba8758851f 0x27403783a7073a 0x1884082801085af))) (q (q (w 0x834542432382d2 0x1f0a191c32314ca 0x22c047820d150a 0x188408287c2887f) (w 0xa3a31ac57502d2 0x15d442846378c86 0xe8421f86348d3f 0x27403780390646)) (q (w 0xc8e04e806f0446 0x171c57d84a508c1 0x1d8221fc3f7052a 0x10fc0e988550742) (w 0x140c07b85750ae6 0xa9c0b484cd0996 0x21c1ca85790072 0x1bc04e83230446)))) (q (q (q (w 0x1d7c1d0869e83a7 0x274037822303a6 0xe8442841d385ae 0x3c34b42d78ebe) (w 0xc8e1108ba3001a 0x86401a860313f5 0xc8a0e9c1d300de 0x1aca21fc893052a)) (q (w 0x227c004800d001e 0x88414a829b0a07 0x171e04e806f0072 0xf5a31ac0ff1695) (w 0x227c31b43d78a7e 0x1a7c4f786368d3f 0x27411085c70072 0x267c57d463780de))) (q (q (w 0x8844f7800d094a 0x15e42e3806f0c6e 0x129234fc039013a 0x3434f8c070666) (w 0x8842e3803913de 0x1a7e31b806f013a 0xb2409b8b15116d 0x38c01a82c70f5e)) (q (w 0xe4084886f10fe 0x88434f889f001a 0xd6037809d0c6e 0x88444f82570019) (w 0x9ec04e863700de 0x1a7e2e38039006a 0x27bc2c8825b0019 0xd413e827b0d3e)))))) (q (q (q (q (q (w 0xe42e382210c6e 0xd62bc809d00de 0x171e04e808702d1 0x74c2848573087d) (w 0x27401a80390502 0x18d40b0443f80de 0x10fc13e828f041a 0x171c037809d0072)) (q (w 0x1bc107809c82c3 0x10fe2d68870841b 0x74c1408b8d04f1 0x58407f8035054e) (w 0x16520b0c20d0072 0x27401c85731126 0xd40b0850900de 0x5861a18538806b))) (q (q (w 0x16520e9c97104f5 0xd403780391136 0x2f9201ac09d0ad2 0x27fc3e940398876) (w 0x2761e885a280df 0x83621d848d17c9 0x17d22cac49914f5 0x180c29f84d10dc6)) (q (w 0x17dc320858c8b8f 0x1c8439389930e16 0x16b4451463791b6 0x16b44a34641913e) (w 0x24006800f0d66 0x90c3a3469f8c82 0x1c3e007817c8dc7 0x16b445a4711801a)))) (q (q (q (w 0x1ebc243887e8e43 0x1cae28385e88e4f 0x2b6239acc031015 0xff412f473989a2) (w 0x1cfe28485d484bf 0x53c06a80d700bd 0x16d430f40d582a2 0x180c1a5414f8d36)) (q (w 0x185c53841518c0a 0x10cc60f434b983a 0x10ec1d388d88c2f 0x9f23a9c6050c06) (w 0x179a3cac02b0052 0x28123d9c32f065a 0xf44302848715ce 0x1fce1d0834a8fa7))) (q (q (w 0x171e2d685090b8d 0x9ea3fac6b50c2d 0x10cc56a47fb8dc6 0x194630486508ffb) (w 0x1c4c2d24801891a 0x200e22484cc8e27 0x236620181071449 0x238e07f81050ee1)) (q (w 0x1e14006800f0ee1 0x1b32482c7850012 0x225c007800d0012 0x3c004817e923f) (w 0x3400487c2928b 0x20224cec855001e 0x1faa4cfc857033e 0x8024e5c01b006a))))) (q (q (q (q (w 0x14e24e9c5a5146e 0x296c10384f906f6 0xab4341896111d6 0x2674268819f0396) (w 0x159c5638697123e 0xd42b485650ac6 0x2416082510476 0x172c5b5800f001a)) (q (w 0x118a1bdc2c9059a 0x240be837b04f2 0x2dac0068747001e 0xdee16482cd0b96) (w 0x20b441281bf1045 0x134443c41bf905e 0x21441a1887293b7 0xd416c880493cf))) (q (q (w 0x2e0452f826a93f7 0x15a456349ff833e 0xb6426889fe9413 0xfa459449ff8476) (w 0xc7c0dd851d06ae 0x13e429c85a90b4a 0x72c4ff820109ea 0x296c475896109a2)) (q (w 0x9ac3378a270ce6 0x9ae16c819f0476 0x9ae13585631215 0x1a5c28ec2c104a2) (w 0x172c2bc86950d1a 0xa7c14d84630502 0x15e4135468d86f6 0xa6c23182810b96)))) (q (q (q (w 0x1a561bd829f04d7 0x1a544ffc2c11055 0x2426c88411126 0x1a361bd829f0d1a) (w 0x1364420851d1125 0x172c2bc868d001a 0xa7c14d84630502 0x1364135451d86f6)) (q (w 0xb0412888931082 0xdec14f851d001e 0xdec14f8a090aca 0x72c40b426b859a) (w 0x11fc4a0437b900a 0x252226cc6a11292 0x1476006800f0012 0x2435081710021))) (q (q (w 0x1d32346c00d001e 0x2dc234ac17102de 0x340084841806a 0x1476442851c9413) (w 0x3400780090d2d 0x24dc1bf4a159126 0x170432a49378406 0x206c0cf88a88b83)) (q (w 0x289605f85a89447 0x28de01a860b0c0d 0x61a3e5c0350f95 0x94e27081b504a6) (w 0x179a52fc3d11535 0x78e22d85e503c6 0x29619880a50079 0x13a627484e50bc1))))))) (q (q (q (q (q (q (w 0xdfc18083431149 0x67c4524a658702 0x814484881714eb 0x2a2629f8b80950b) (w 0x2a6e01a81811041 0x2a8630583a10f7d 0x17523e8c7d108e5 0x122434948ef91de)) (q (w 0x2a9e2d685f4954b 0x249255cc5ad15a9 0x1a6a572c167027e 0x2a9257fc48b0912) (w 0x14fc5534aa58916 0x2c1e289869a954f 0x187e14482850c3d 0x16262c485d10be9))) (q (q (w 0x2d422e8c13d1355 0x20c0b34b15887e 0x2c9e52d85349633 0x19f2594c47d097d) (w 0x116c2f24b2b827e 0x14fc5938a369663 0x1aee35d8654968b 0x13325a5c51109e9)) (q (w 0x12543604b518766 0x2dc62668b538992 0x1c0a02fc05f0135 0xe7c1cb409b81e2) (w 0x11ca381c79f091a 0x268a5c4c5f90a5e 0x25725c6c2c70596 0xe9c594495d8aea)))) (q (q (q (w 0x12341cb4b298c16 0x182c1c88863074e 0x2e9e0a587ca9747 0x8ec30587230f95) (w 0x8944368b8d12ba 0x2b124aec8231016 0x21b430587cb1666 0xb7c140814b0ad2)) (q (w 0x208c40580350476 0x1b04266495d92ba 0x2f1e1d48a90975f 0x4ac0938025145d) (w 0x2372012c25d04c2 0x11fc3fb4bd5806a 0x2d3c22984c897b3 0x26f601a89bc97bb))) (q (q (w 0x132426584550d81 0x2fc611d87ca97cb 0x25aa601c6291379 0xb244d14c079816) (w 0x308e4ae88710442 0x287c612c2cd1345 0x25764ae88711846 0x308e01a847f072d)) (q (w 0x21b2612c2c91849 0x72430e4c278aca 0xab40ce80b90dbe 0x210451d89bd0326) (w 0x1f1441c8b150476 0xd451a40b9806a 0x28d658785988dbf 0x7240ce81970461))))) (q (q (q (q (w 0x11f42fb4b0f8386 0x21a460e8c269853 0xd40e58a60984f 0x1f2c5c6872294c3) (w 0x8ec431860d0722 0xe46438880b1046 0x38c10284fd04dd 0x30ae0b3816500da)) (q (w 0x812616c28104d9 0xd44974c2f80da 0xb7c0718964925f 0x804036821902d2) (w 0x24fc5694c31840e 0x30c4036866f02ce 0x2b4e0e58035040e 0x125424c896701b1))) (q (q (w 0x1d6c10f8a7081b3 0xe541da83b710da 0x11dc26484cb14fa 0x239c3858731184e) (w 0x309e3f888670d06 0x132c266849914f9 0x19dc0988c2a9863 0x30ce01a86550f96)) (q (w 0x9c261ac14b033e 0x24fc49c89bd1666 0x30d461bc6610cc6 0x202c11d8035033e) (w 0x182411d8c32986b 0x1a3c1ec4c3390e2 0x1b7423680bf07ce 0x264c0c985a7140a)))) (q (q (q (w 0x38c3378a0f144e 0xf6609881651856 0xb7c0b48219185d 0x24bc4dd828101c6) (w 0x30cc56983d908db 0x10fc11d8871006a 0xa1405f8b7287b3 0x2c542d381c90386)) (q (w 0x289c33b82ad0172 0x2ad432a87cb127e 0x182411d803514c2 0x65c0ce843f10e2) (w 0x24e461682de8173 0xab450b86810432 0x4e4430468f806a 0xa140c98a28941f))) (q (q (w 0x185430d862d0dba 0x1a3c0e481c3141e 0x59c0b2806d01c6 0x1f1443288390262) (w 0x119c430468f8476 0x1c5c39885a7140a 0x1a3c4de868111ce 0x115452944678476)) (q (w 0x21b421182390bae 0x11dc29f84c90996 0x23243988a050bea 0x72c156868111ce) (w 0x182411d803510ce 0xd461b83d88d1f 0x119c05c43d98476 0x1a3c1ec819d032e)))))) (q (q (q (q (q (w 0x21c4304880b186a 0x30da05cc86f087e 0x208a1ecc23b006a 0xf642368b8d0e46) (w 0x202c11d8035033e 0xf664ae88230fe2 0x119e0b38621028d 0xf64434856b10d5)) (q (w 0x72c61382ac88db 0x8ec438803508da 0xe4405c83d91016 0x2e6411895d0fe2) (w 0x61c0c985b10b49 0x309405c43918dba 0xf6610c82048173 0x162a236c3bd0995))) (q (q (w 0x52c32a45b19596 0x1c8e1518b308d1f 0x2d123e2c1cb0559 0x13442d447f189a2) (w 0x2bec19985e49017 0x15422dfc65d0b7e 0x2e1c484465d8e02 0x9e2380c989006a)) (q (w 0x2b52473c25704ba 0x2d4a4aec6510a5a 0x283e06f8c3114fa 0x132c1db8a7d0991) (w 0x28a61dd895a942f 0x294e24a82391861 0x9da489c3bb1225 0x2b5a012c257004a)))) (q (q (q (w 0x2b2e14d851f044a 0x12fc216839f10b9 0xa044b44ad3897a 0xb84172840e962b) (w 0x2e1e1d388b4968b 0x1da2613c3011485 0x2b4e56984bd085a 0x30ae3d7809f0be5)) (q (w 0x123445b80970be5 0x1d9a2f9cad31856 0x1d665e48759073a 0x5462468ab302a1) (w 0x222a569cae30bc9 0x11f458b4bc98c16 0x18fe35a863e962f 0x307a4a2c00d1289))) (q (q (w 0x67c4c24c2b92ee 0x67c18088ec930b 0x30be1ce88e4985b 0x1d72619c18d0491) (w 0x2e5a61ac76b08fa 0x297a5dec19f177a 0x1e72501c9bd1406 0x1d7261bc84f026e)) (q (w 0x13742e94c39826e 0xd0c3b24c3b89c2 0x30fe28f85e6987b 0x2822371c6e315ad) (w 0x1792504c009001e 0x28f445745bd8b7a 0x19963328206947b 0x9c2620c9f10b19))))) (q (q (q (q (w 0x1142384a1d943a 0x67c08c404588e6 0xfdc1ff81288233 0x310e18084f887ff) (w 0x34004800f0d41 0x240078698988b 0xf442d44c47801a 0x11f443d4c498476)) (q (w 0x4ec30d4c4b9162 0xf2c3484c4d8272 0x7ae0f58944989f 0xb7a628c19f0085) (w 0x1c0c43843d987b2 0x9ac45747038eb6 0x2382629c8b1115a 0xb242814c55885a))) (q (q (w 0x2cfc43f4c57859a 0x316641988af0f5e 0x316e309860d1169 0x317641881cb1159) (w 0x8b2381c7031099 0xa6416f4c5f831a 0x258e0e5896298c3 0x272a36bc6d71061)) (q (w 0x1d6a4fdc18113f6 0x21b43cf88711746 0x318e1d388e49747 0x311a57bc00f15ed) (w 0x10ec42e4c479136 0x21dc57b4c658ef6 0x319e21d883295ef 0xe7c3b4843b0e99)))) (q (q (q (w 0x31a625e84bf18ca 0x31ae3be81730eb5 0x1d3a504c7611411 0x1a5634a876d02e6) (w 0x31b6482816f1889 0x31be3c7843b116d 0x1eba633cc670eed 0x12343d64c71891a)) (q (w 0x10bc4384c73916a 0x8ac6234c758f1e 0x31c445b4c77844e 0x31941ce88c698e3) (w 0x319625a84bd097e 0x22ba603c1d7180d 0x1d72261c8b30986 0x1e7263cc84f00ea))) (q (q (w 0x140a63dc77b02de 0x1e3a63ec7e712d2 0x30d40b9877f08fa 0x1e2c0b787ac98ff) (w 0x320e63d84ad1903 0x31b4482816f0f4d 0x213c63c837e98db 0x2fcc4274c8588e6)) (q (w 0x22025f9c84d0f3a 0x17da643c87f1566 0x10fe438886f087e 0x322611382290eb1) (w 0x174a3a3cb6b0e8d 0x1d144648abd0af6 0x21f410f83d69917 0x17ac23e8c351896))))))))) (q (q (q (q (q (q (q (q (w 0x130425e8c35170e 0xb2c1638c1687af 0xcac19a841e970f 0xb2c580432b807e) (w 0x305e4b488b49603 0x22c2646c96910bd 0x22ca647c8350396 0x22a44578a3d0fe2)) (q (w 0x26c23f8c833116e 0x1b8a12ac2550356 0x1b8e14d89ef057a 0x2672646cc8d10b9) (w 0x22ca648cc47185e 0xccc5b34c93982e 0x90c0378afb05da 0x236a121c29b15ae))) (q (q (w 0x1da4474876717c6 0x32341ce8c9291d3 0x3256188841e96cf 0x1c3e00680090e1d) (w 0x1192509c8dd1425 0x119620d8421064e 0x209264bc5091425 0x322c25d4c9997ce)) (q (w 0x311a645c8ff1262 0x247a64dc2c70596 0x1eba64ec2c70596 0x98c0374c9f8ca2) (w 0xe42383c51f0e0e 0x61448682350a7e 0x1454552867b0522 0x1cc451385d30a26)))) (q (q (q (w 0x237455a8c8b0e3e 0x1e2c3c685ad12d2 0x1dbc3bc87770f1e 0x31042c541858f06) (w 0xfe64f783f88523 0xb5656b82d5140d 0x19ee45687211729 0x229c4558aa71149)) (q (w 0x2a9e10f86e6921b 0x23ba620c53f1579 0x123428c4c8b8b5a 0x251c34c86a10d9a) (w 0x1b3c2f987029943 0x1e9c62245f391ba 0x23a41d38c728e07 0x237438f896b11ca))) (q (q (w 0x31cc2168ba298e7 0x31125d1c5cb096a 0x31163d382bb057a 0x2182603c4b5180d) (w 0x208c3cf8871137e 0x301e34a8c0698e7 0x239404b848d013d 0x95c16a409792d6)) (q (w 0x2f6a04fc1f915ae 0x25c6348c6f091a 0x25e46e86cf0d2a 0x21b204fc565013d) (w 0x1eb2634c78b085e 0x21f23a7c74f074e 0x30544354c6f983a 0x328e09f8996982b))))) (q (q (q (q (w 0x32963bb842f1045 0x318e3b58c631169 0x2cba0edca5903b5 0x27e04f8a5983f2) (w 0x1ba108c21107f1 0x2a9c45a44a5894a 0x12343a74aa78ed6 0x55a653c96b11ca)) (q (w 0x191c5534ca98f2a 0x329c6314aa7916a 0x55c0d58b7e98c7 0x176e03d85da9957) (w 0x55a656c1050dfd 0x27c2a48cad1656 0x2b5c27f85e282af 0xb4c12b88e704c6))) (q (q (w 0x2002657c2df044e 0x251c35086b3006a 0x327c3d848019296 0x302c0c2896b02de) (w 0x20920c2c4b503ae 0x20cc41187990fa6 0x4c40c28035106a 0x13ac400807b02ce)) (q (w 0x95c1e68ad70212 0xb7c113822b05a6 0x32bc5418cad04ca 0x27e0fc809f02ae) (w 0x25aa0abc66d17a1 0x15465441859906 0x152407b816502d2 0x1545418ca897a3)))) (q (q (q (w 0x253a641c16502d2 0x3dc5e882df004a 0x252c11787ca929f 0x1540988a8304f6) (w 0x253c610816502d2 0x26c204fc09f01ee 0x2f4602a80910d12 0x51a54ec0071539)) (q (w 0xcc401f4c9f80aa 0x284a01fc0ab015e 0x32a628480ab806a 0x252c4a3803512d1) (w 0x16b41064caf8d66 0x1ddc41a88330f32 0x301e603820d806a 0x4240b28bd102d1))) (q (q (w 0x94401a8c7c9963 0x8346314cb38596 0x302c2b28cb30d2a 0x12d40fc8b5f1962) (w 0xa6c14c82950502 0x10ec4704cb5813e 0x944281869f006a 0xa5414082cb120a)) (q (w 0x32de04f829b0532 0xa6c65b8695180d 0x301e04f82810532 0x42454e8a5102d1) (w 0x7e465a8c0714a3 0xd45eb820c980f 0x15245958cae841b 0x2a746574bd7995a)))))) (q (q (q (q (q (w 0x28440fa803f00f6 0x15945288c0b17ae 0xa0425a81f90456 0x32b404f829b0532) (w 0x55c6054bd7980e 0x61265ac5491966 0x3fc0b481d7010a 0x301c5eb8cb5041a)) (q (w 0x12d46058281052a 0x61604f829b0532 0x14401f822718f9 0x614400807b02ce) (w 0x32d41068cad1816 0xa6c25a8295180e 0x61604f82810532 0x108c6468b671389))) (q (q (w 0x1a24210841b05f2 0x1b40eb8a5101a2 0x4240ab816502d2 0x2f5c65a820d030a) (w 0xa5414c829b180e 0x12d40fc809f0502 0x2dec35c8940813f 0x21720c2c0ff01c6)) (q (w 0xe2344c76900ea 0xe648285030d3e 0x292400c36314f1 0x4240e940a58046) (w 0x236607c88d883a7 0x94a471c0f711c5 0xd4157425382ea 0xac601a82b0855f)))) (q (q (q (w 0xab2159c0350565 0xd439742ad806a 0x242601a89088e5f 0x2e5a191c8930645) (w 0x12c457049c58966 0x2b862548bd894f3 0x292204ac02b0129 0x183c2924a498c1a)) (q (w 0x2ca62548b288a4b 0x196233fc0350cfd 0x9741e6465985de 0x19ae1f7866a879b) (w 0x23ea0e8c17703a1 0x137c2a648fb806a 0x1f4601a87d08a9b 0x923a9c1730ea5))) (q (q (w 0x5e4587402584ba 0x261616c8984961f 0x2b0a32ec4df0cb9 0xd45424ac3806a) (w 0x1b9e30986e6950b 0x8c2532c4af14c9 0x183458b423182f2 0x1aee01a86ba962f)) (q (w 0x30b235cc4a90d71 0xb6450e44b38966 0x1be14d806e943b 0xa424dfc035137d) (w 0x5b406a42918c12 0x90601a824081ab 0x31a302c60513f5 0xd451d40c785de))))) (q (q (q (q (w 0x28ee3068c2893f7 0x1f124f9c4b113e5 0xcb432c47c5806a 0x12be257869c865b) (w 0x2c5a32cc60b0f7d 0xb6425944a98952 0x1a7616c8bbc8967 0x1b8a022c4b10089)) (q (w 0xdfa258c29b0e0e 0xd9c2cc46e3873e 0x1a3428b436d86da 0x1cc454988dd0ec2) (w 0x268c2468a05085a 0x1f9c281869f0e06 0xb7c15f82bb0456 0x31b45ce4517857a))) (q (q (w 0x1ca449882bf0e06 0x140c34f8c0b0bae 0xa0414a8b4d0fce 0x12d425882650a2e) (w 0x12c604f82bd03f2 0x24ac0b286f702d1 0x27c25881090a2f 0x1c0c29f8a488963)) (q (w 0x247c62387e70d3e 0x215c38a88da8def 0x19ec453470790b6 0xe9c261467b9166) (w 0xe9c47444c38ed2 0x163428488a48e2b 0x130e261871514e2 0x21b445382411159)))) (q (q (q (w 0x2acc3b442418fba 0x1b5438584c3043e 0x130e55386d31192 0x318c26182410f15) (w 0x1b0c35a84b51816 0x22c2120c6cf0e82 0x22b445787ab02a2 0x15c45f989f30eca)) (q (w 0x1b0c55482e50482 0x75c1eb86cf190e 0x302c63182650262 0x1c6441c4241896a) (w 0x1c8454344c385c2 0x1c563c588b310da 0x1ad44c986ed087d 0xf5c36786d1190e))) (q (q (w 0x38c07b8c0b18c6 0xf5e25a81d702ca 0x612376c4b114b1 0x59403d80f71816) (w 0x1ca665684b502ce 0x14fc2d68ba91579 0x1b3434c8925128e 0x5140a189b30d66)) (q (w 0x1d0665687290262 0x1ec471816f0d41 0x32b40b381650e4a 0x32841e88ae68f7f) (w 0x50c4d986b3124a 0x1d043df8131028a 0x32b425a82bf03ae 0x23a60068caa9073))))))) (q (q (q (q (q (q (w 0x27bc54182bb0486 0x7e437682bd1072 0x321a41cc4b1013e 0x264c2f9843f0d72) (w 0x12f40c286d10112 0xa407180f71816 0x12d40eb816702ca 0x251c5d48ca6830b)) (q (w 0x4c44d986b3124a 0x24942168143028a 0x17ce0a181450d66 0x24942168ba912d5) (w 0x5140a189b30d66 0x1b4665687290262 0x25b40b788e30ff5 0x1efc0a281430d42))) (q (q (w 0x32b425a81d70da2 0x1ca42b582428e53 0x20e415f86ed057a 0x90e258809f03f2) (w 0xafc34a824107ad 0x90c14c829b0962 0x5bc3b84241813e 0x1efc0a281430d42)) (q (w 0x32b425a81d70e82 0x12c404f8241057e 0x90612182990536 0x15642c3833905ed) (w 0x63c0ea8a7f0a7a 0xb464280390676 0xf0c04b87150046 0x232420081690eb2)))) (q (q (q (w 0x291c4e086c30e16 0x1b4c1f180dd020a 0x50c2f986cf0daa 0x128c0c284bd0262) (w 0x12c415f869503ae 0xa64605845f0502 0xa6c14a85c5096a 0xe604f82410486)) (q (w 0x31b40a281430311 0x12d40eb86d10f7e 0x90c14c829b052a 0xafc01c8cad013e) (w 0x145c04f4039813e 0x193a01cc0390212 0x239447e874f074e 0xb0401c409f92d6))) (q (q (w 0x61609b8aac81bb 0x268c381803b04a1 0xd4128403b95ee 0x2de2120cc9103ab) (w 0x7842a085130a2a 0x87c5e986e70ea6 0x20cc3ab877704a2 0x20c440f87bb1052)) (q (w 0xea121c035105e 0xb3416482cf01ba 0x3140a3403b8072 0x5940b4812b00aa) (w 0xec2118c0b01ee 0xe416780dd096a 0xd438086548077 0x31b4128891f01ee))))) (q (q (q (q (w 0xb2416682190076 0x37401c82cf05be 0x90c167809e818b 0x4c42ce82b2813f) (w 0x59c31486f51702 0x195455a88e50af6 0x315450981cb010a 0x140c48f8241006a)) (q (w 0x30941668c4704a2 0x27e25a8c0b013e 0x90e3ab81730eed 0xb3419cc2cf18d9) (w 0xa0414a8299013e 0x27e06e8039018a 0x8bc102819504ed 0x5a43e5898900da))) (q (q (w 0xd407b81310caa 0x2cbc1288c6d0f7e 0xb7c16482190076 0xb3406e81f9059e) (w 0x15b4120403b8072 0xa5414c8c0b0672 0x12d404f82cd0076 0x242201dc0dd0072)) (q (w 0x1aec4c4813116b6 0x247c01a81cb0caa 0xb7c164821904a2 0x2e2c34b409f859a) (w 0x3c00680090a7a 0x11dc2b289750bfe 0x2ad44b585ab0dea 0x268c48f803518aa)))) (q (q (q (w 0xa5414082510a06 0x158c04f82991816 0x12d401c80dd0076 0xa5414c82cd0672) (w 0xe401d8563013e 0x190c474403b81ba 0x27bc16482cd05aa 0x7e406e803b0536)) (q (w 0xbd4007403b8072 0x344166829908ca 0xb0452882551506 0x5940b480550592) (w 0x424641409f8212 0x31414d809e818b 0x7e425a80390076 0xee29f88888073))) (q (q (w 0x123c2e989f10be9 0x194414688c91326 0xd44b48745156a 0x13b42d1409f8b5a) (w 0x1b1c46487170ba6 0x3761e88471122e 0x13d2120cbbf0efd 0x7f6268853503fa)) (q (w 0x72c62e821f0ec9 0x1bcc0fe88dc84ab 0x14fc2928705117e 0x9de14c894e83fb) (w 0x252219cca831955 0x32b40b3872500f6 0xf0e59589488677 0xf4413387a30a92)))))) (q (q (q (q (q (w 0x32b419d8bcd10e6 0xcee15d851c84cf 0x2efc3d143d7857a 0x7bc28e82c710e6) (w 0x209c44785ad05be 0x21ca200c03907ae 0x2c54200445f937e 0x209c01a82771816)) (q (w 0x223c2d6826707ae 0x99e01c888d10c6 0x25a20fec50903f9 0x2bdc219848711a2) (w 0xaf448287030a06 0xafc14a828104ef 0xe5446643d794b2 0x87c2198ae90bb2))) (q (q (w 0x1e3c45a864705ee 0xf5c45188b70ed6 0x296414082bf0426 0x2dba1ebc2671372) (w 0x121c574843f072a 0xafc109879f05ee 0x2184436886710e2 0x21a4436821f0a12)) (q (w 0x26e41eb886f0eb6 0x2ba423043d784ce 0x15c41e04401899a 0xf5c15f82130802) (w 0x99c0fc85c31372 0x1a5c0fe86cc87af 0x26e41e0840088cb 0x1ddc3fa88248963)))) (q (q (q (w 0x194450280350e62 0x185c01a87488a2f 0x15663c788351102 0x7f4435459d8a2e) (w 0x7f6438886910da 0x1e2443d843301b9 0x3762d686db114a 0xd43848a71105d)) (q (w 0x108c4b485d71192 0x16b406e84770992 0x20c462e86ba81bb 0xe2c0b3813101ba) (w 0x26e41e081f90fe2 0x17161098401072a 0xd4328852d12d1 0x6fc41045f38dae))) (q (q (w 0x1b42118969006a 0xe540b48a47099a 0x37623280dd020a 0x20c438a8bd50e3d) (w 0x4c409f80dc837f 0x2242bb40dd8a92 0x59c0b2802908ca 0x7f42e2854901ba)) (q (w 0x296414081bf0be6 0x7e43f882670b86 0x10cc05540dd87ae 0x21c43c788350c8e) (w 0xa040df87f101ba 0x7e42e183d714b2 0x10042b683c08157 0x3762e189b90426))))) (q (q (q (q (w 0x6fe53f856d069d 0xd421989690fcd 0x2e3412889050a06 0x170c05580dd0596) (w 0xa040fc83d704ce 0x208a055ca59052a 0xd446880dd97fe 0x301465741fd8ca2)) (q (w 0x1414139864c88cb 0x108c2668325065e 0x12c410985491966 0x2d7c2e184d30ae2) (w 0x7e459782950502 0x2ffc120876c84e7 0xd44bf42418866 0x21fc393883307a2))) (q (q (w 0x1b0c24389cc8b87 0xd438f8799104a 0x17162d689690bae 0x21f2120c5ad0481) (w 0x9042e245f3937e 0x190e24386508b8b 0x170a326c03515f9 0xd432145c38b8a)) (q (w 0x21845c685c58f3e 0x190e438886f1046 0xf5c055856b04e5 0x4c43e940ab84ce) (w 0x121c053865102ce 0x140c57b89a30802 0xaec1098c450fce 0x9ce15e82df057e)))) (q (q (q (w 0xafc3f382771345 0x9cc1408295057a 0xb7a139c2670156 0xa644ef81690146) (w 0x95c0d7427781ee 0xf5e09b87b0835f 0x32b40fc81af05a9 0x99c055827704e6)) (q (w 0xb4c5958338835f 0x209424387988c9f 0x1c2c42282908cab 0x317401a8a370cb2) (w 0x167432a86bb02ee 0x1c9c1a588ae8523 0x1aea148c2911166 0xa461488835191e))) (q (q (w 0x20cc1e8864d0fed 0xa421a5c87f0e4e 0xbdc1f286430ad6 0xe5405381670262) (w 0x84c13d840101c6 0x64412682c704ae 0x9cc4dc81af0c9e 0x7bc10c80ab04ee)) (q (w 0x23820d7c26705be 0x140c4d180350866 0xa4612889050d3e 0x144c1c08b5d06fd) (w 0xd43038a130d56 0x22d4440885f0866 0x228445b878f106a 0x4c41f285c30fca)))))))) (q (q (q (q (q (q (w 0x119405a872505ee 0x1b403d8085072a 0x7d4109803f1546 0x32b4148818f0596) (w 0xa5432182dd1372 0x9dc13981af0502 0x185a055c2670156 0x1cc435a86c3034a)) (q (w 0x268c24383d1140a 0x1f9c482850315ee 0x69615f82bb0e06 0x5a401182770079) (w 0x6be07b80c713be 0x6960d782bd0349 0x254139c0550121 0x38c1d8816902ca))) (q (q (w 0x1af423b86170996 0x94401a88ff0ca2 0x24142818af71346 0x7bc0d781f90fce) (w 0xf544db427785be 0xc7c1ae87c9109e 0x2d14205840d0082 0x174c61d85f5183e)) (q (w 0x1c7c39889770316 0x118446e874507ca 0x11dc32a84c9006a 0x16b407180ff0a2e) (w 0x38c10985590482 0x1ebc1a588b688c3 0xd2c23083cc8697 0x41404a8168879b)))) (q (q (q (w 0x208c2e28860812b 0xec41e6887110de 0x9dc16382130802 0x2ac0d28095035e) (w 0xd432a409584ce 0x16b412081fd11c2 0x6b42b288aa8483 0x22044e78433006a)) (q (w 0x1004120878f106a 0xa4416582130696 0x121c0fe42778af2 0x21bc4308b8d0f3e) (w 0xa0414a827710e2 0x99c05581a5035e 0xb7c1158094834b 0x191a04ac0ab034a))) (q (q (w 0x1942055ca1312d2 0x696446888f03ae 0x140a0fec2810521 0x1332133c2bd0576) (w 0x11545a742779522 0xcea1e6c4c90523 0x117c3d1433b83de 0x147222fc827111e)) (q (w 0x271c22f8461858e 0x237455a8731127e 0xe419d8827006a 0x25414d82df03de) (w 0x3c0be8bfa8677 0xaec3a38009001a 0x7bc14d89ef0b96 0x240078b8688bf))))) (q (q (q (q (w 0x24a2232c2d3140e 0x19e05b86c100ce 0x114c4d389ef1296 0x21f228bc29b0bca) (w 0x103460f83790b1a 0x271c4b08c73040a 0x1c143988977127e 0x23743a28ab50c0e)) (q (w 0x27bc0338b7a8ab3 0xa6c2f28453134e 0x18c42ac807880cf 0x8141ea80190006) (w 0x7245a2840b081a 0x17044bb896102ee 0xd403387450c0e 0xcec10c8a830a2e))) (q (q (w 0x6ac0ca82c70126 0x1484283827b01c6 0x178c47385e50846 0x119412b8ad704c6) (w 0x27bc0f7845f165e 0x2540fc829b05be 0x98c56585e28007 0xb52033c29b04ae)) (q (w 0xc033806f0a3e 0x25414d82df08be 0xe428e400383f2 0x5a4139816480df) (w 0x14f42fe85b080f3 0x11dc33884c88127 0x24c57b83d10fee 0x237455a8705138e)))) (q (q (q (w 0x9446238703006a 0xb3c10c806f184a 0xb2416f82c1059a 0x5dc348406f8006) (w 0x39c35d8485009a 0x130c3fb847501ca 0x10cc1e88617026e 0x2ad44e3874512ee)) (q (w 0x144c2d78af7006a 0xd450988e109ba 0x241412887030866 0xb3c62b8c25188e) (w 0xa0414c82c1059a 0x1be00182c900de 0x72c35d813715ed 0x158c1288703123e))) (q (q (w 0x1bc16682c1059e 0x281a037c0030592 0xb0416680938e1e 0xb24037829b13de) (w 0xe844e240038006 0x2561d088fa80df 0x9ce2668a691545 0xb563d4813710f1)) (q (w 0x13440ca83410e25 0xcee2e385ad0a7e 0x221a1a0c0ab182d 0x1196447888b1572) (w 0x130e411842d104d 0x145e43484330f0d 0x10fa28fca050f1d 0x11dc28fc51f0866)))))) (q (q (q (q (q (w 0x1cc42c68395098e 0xd428488dd0e0a 0x5443cc45598846 0x20d441888270eae) (w 0xd2c4374151806a 0x232446d8a148697 0x14fc21985f50e6e 0x1a7c3f38c47120a)) (q (w 0xaec15e891f1346 0xaec15e8ac68b3b 0x83441345b19396 0x1674133420d806a) (w 0x10b459045c38ade 0x140c34f83230e6e 0x2654623851d0dee 0xb7c15e82bb0ade))) (q (q (w 0xa9c0dc85c30532 0xc0dc8573057e 0x119434a8ba28b87 0x302c111834b02a2) (w 0x9607b802482a3 0x15cc0a880f785a6 0x29aa0a8c2230442 0x223445b88af18e2)) (q (w 0x237464987310156 0x15cc605820d0ade 0x54416f82810532 0xd42168ad48157) (w 0x1474281869f0646 0x2e341638c9b04a2 0x54605582210ae6 0xb2c0fec29903f9)))) (q (q (q (w 0x2ac0a88a1f05be 0x2ae00181b90b86 0x14920a8c0030b61 0x15bc48f853f1606) (w 0xaec62382190646 0x99c34f857303de 0x7bc15d89a102a2 0x15bc2ce41518006)) (q (w 0xa6414985030ae6 0x54450f82df057a 0x15d438341518006 0x1c7c38285091732) (w 0x132435188b4841b 0x18da149c4230ab2 0x20b45ff85ad0a12 0xd441188351062))) (q (q (w 0x2b541068be288cb 0x17cc418420d91ba 0x271c10688b50f5a 0x237455a8731127e) (w 0x15cc10c84650446 0x54405580031396 0x1ea404f882c841b 0x210c45588a70f0e)) (q (w 0x272c2b9820d0faa 0x10fa04fc1510006 0x132423b829317fe 0x27c28b87430846) (w 0x15cc10c80ab08ca 0xd2c00181511396 0xd43fe409f82a2 0x241462385030d3e))))) (q (q (q (q (w 0xb1c5c682510646 0x272c2b98221013e 0x4ba04fc00302a2 0x3da097c4cd04b2) (w 0x257207bc2210446 0x944191869f006a 0x3dc1638c9b1342 0x272c2b982210156)) (q (w 0x3de04f800302a2 0x27c07b80250a05 0x5444e582230442 0x90441a40258006) (w 0x147a04fc0351046 0x108c26484770e86 0xb2c1a5809f0682 0x287c0a880ab03fa))) (q (q (w 0x9416f82990502 0xc0a889cb0ae6 0x27e2b485b0804b 0x9e2012c003004a) (w 0x31401240ab95e2 0x225a0a8c2dd01ef 0x1904451889b1882 0x11dc24a8b5705ee)) (q (w 0x7f64d784cd0992 0xc22106c8b91115 0x2b64120c4f5003e 0x1cc44b888dc84b3) (w 0x247c34f853f0bea 0xb7c15e8c470fce 0x5460a88025143e 0x23ba149c66b07c1)))) (q (q (q (w 0x223444785ad118a 0xa4c536434b9116 0xd2c0b4892b0cda 0xa04012810912e2) (w 0x15b401c80f70697 0xd2c062443f82a2 0x15b421f81b9096a 0x1d8a21fc02502a2)) (q (w 0x1cb2232c8a7043e 0x9f414781a7010e 0x4240e98971048e 0x50404b834a83a7) (w 0x5a40b28157011e 0x4240e980c51256 0x285204bc43f004a 0x311c34f85d50a12))) (q (q (w 0x27b4015891c83a7 0x15bc14c80fd04fa 0x25e012809702a2 0x21720a8c10904f5) (w 0xcec416428f8aea 0xcee01a8831105e 0x9d4069840709ed 0x95c503824b032a)) (w 0x29cc284815101a7 0xa8c33b0e8a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,963870934161932335),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(10,67963555842068352477073370509482319890),(13,95663820357678),(16,130868802688602808906743815),(18,9298276023517228040286),(26,516155),(28,824229107063308335),(29,8634085101539662078048),(31,6493938540813246103686),(33,1612347497450889254),(34,7017961338679986557122570189225990),(41,792727552393306248),(47,203543699298603833271004418297796624095009789440016390),(48,529894558580072327507948527762),(49,102265051635847),(51,1121528810648805553),(55,100949475365900790123339790),(57,673463562802440916150167601159),(60,927837190817448070),(73,8412553068309598601388),(74,2535581007247017824929279593553934),(75,623996742056120851669489549406),(77,86321931640974),(78,1666395640378908759),(79,16174006318),(82,14026924169),(84,1612380483001057383),(85,108205650081585031575036002),(91,9187577552375861838007),(92,117660227911766),(96,111838108835818465202454612),(97,8117522241875204046988),(98,14429913271),(99,132506252288153),(105,886430054754154121514630053991),(106,386577386038278509654456906192164514570246),(108,9187505493132288057501),(109,203543699298603833271004403441911579062160335296380934),(110,9150548933144977547322),(111,123708816728209),(123,9298276007024553623646),(133,7933045820878834753671),(138,82209907469565501607387150),(140,108202698242195238399959087),(143,13892796561),(151,68010047175509187612508294),(153,127008090284167),(165,95),(166,101167352160403),(167,20771560723676335863078944001633878050),(168,21925134060247276198596741696917969469094440525918),(170,121508115734677),(171,118209782104209),(172,995414277253963912),(176,13355924648408021327914),(190,91819019944070),(191,94018043199622),(192,12550848575),(193,124804368777350),(194,316941969865886788397945847837),(195,14905419600110310195234),(196,95117554827398),(197,99515601338502),(201,194620672491619),(210,76171477229674282825269310),(214,38689426666823268199686206),(215,132506252140697),(216,6715407572583371096198),(217,1228827),(219,136128068501605072126751663333406916403206),(220,1135039062526509102),(223,1062978718367301770),(230,2170465435547780508135207559380998),(231,13355924648406880313355),(232,247605539200129040543652315146),(233,62478827583201969768464277046859604024),(234,102266662387775),(235,138553498763357),(236,1058448728715903115),(237,102266259734699),(238,1053937981860438154),(239,1053944578930204810),(241,136904298659993),(244,16712007861),(245,125356406612139),(249,130307833077937),(254,343045836792533032387975397149057888272446),(261,138553297805468),(262,8855446057364291846193),(264,76171514195260712118837422),(265,138553566240924),(280,2028404386284037923462673126735878),(284,1085492869623087313),(288,487301631484064890391735115939970007236679),(289,6862873421734660751393),(292,100067639189650),(296,102266662387770),(297,1819518574713471015),(298,594281947880267333963476230187),(300,3991998105980026342657801176832315484315156552),(303,5111783788315346990716298077077704),(307,16644530296),(309,16980582641),(313,8301971678659016269964),(315,1026944424058912921),(319,842273746773524627),(327,136351186878542),(328,8892357587952868204697),(329,8855450581309045489808),(340,118761685704775),(342,172627285393450),(343,172627285393434),(344,172627285327898),(345,1414162721943142426),(347,819751900950118542),(353,1008927826257715356),(360,12618009843415447429145),(362,1035913683047768091),(363,8265069165717538734161),(365,4828247463051697865716831886419456869456289802),(372,14794739153262386675778),(382,262473514573395310948597170186),(383,76473745668182069678473425),(386,14429692051),(388,247614002861602096447494873094),(389,118761685926041),(390,626472924366164552817562976456),(391,112443752373287389384835154),(398,1121515068766748853),(400,12618036867212637823055),(401,1035926882221416550),(404,8597218685024632193230),(405,968357492835819654),(406,138555176919241),(412,127005942538378),(413,39881586526903370589106470409489817663),(416,41875712499087292425256904553784655928),(422,16711606448),(426,1630361895557636173),(428,12322848430735546228806),(429,9335174029561080512725),(431,9298194954321929101383),(438,1085495068377850032),(445,8633913996085943459883),(456,67133518578305132504567109716080394274),(459,38689205319407381120532512),(460,1139536065151566024),(481,8264848490437457002592),(482,12987016787981905813536),(486,1085492869623152793),(489,2028466291749516073564784185065478),(491,9297861642867312123931),(492,11142662116940020236302),(493,972895731307430035),(508,9298280541413661147316),(511,995412625906122888),(512,9150598488137800417432),(524,819741454247182390),(531,8412728726838685819080),(538,76473708734157127096631496),(545,1121521666105204940),(546,118211795427475),(550,16711549081),(558,1117015867454570701),(559,136901748514993),(560,123156846321760),(561,100067639132214),(562,8855473062466562695215),(563,102265051529354),(566,132506252443793),(590,1139536064882999453),(591,316941063208429071974319644701),(593,138553499295900),(594,1135044010865787063),(596,563013731606028350),(597,100949106403997718168330257),(598,4169401060405654708286),(599,3615971714397513334806),(600,614090803336724210853124178064),(601,38689574294818503111663663),(609,8265105217604838694970),(617,1917155),(618,1884387),(619,14564352151),(620,8264843986837359870045),(628,16711983320),(631,2028448957264014187371642338213922),(638,466993),(641,136351522848888),(648,2454431560583041301546289728946210),(652,14020088512500718198876),(653,13282196222757367775272),(654,123157383315552),(657,1135044011470029001),(659,136355080093896),(660,136355549880537),(662,15100256345),(676,12282208403),(678,277331515939597768003812868140),(679,14228807831),(680,13429788193594314162220),(681,118761685942470),(683,15101263965),(685,1139547061341618381),(686,1080994218401956012),(687,1135037413930541228),(688,1135039063399309484),(708,7708226811946787259666526789640240),(711,9187505493132019638479),(712,75264635363083714307678375),(714,8412728729038313152669),(731,102266930913446),(732,1121498574079033510),(733,2596448045819348736855267885908000),(734,1139547609419653304),(735,76473745650164369412513973),(736,38689094494803559316799526),(740,38689574240771459292577806),(742,227808473500905415388657041433),(743,118761684885575),(744,10537345171),(749,13624287371),(759,265742617134972950),(765,8855378519866314449039),(768,10403078286),(770,12215238719),(771,233105055793214),(778,14351864145614343323654),(779,12618117932005862875158),(780,127242025229758921382625287),(781,14942159955973048975366),(782,15089733908562725388294),(783,123617129618052973334986786),(784,1204366),(785,1507501),(786,14832787602),(787,1013428677844312214),(788,3547451),(789,15101296841),(790,14315123789751604543522),(791,247605237042488134778759692312),(794,101167351947411),(796,3547409),(797,11745280145),(799,2810137),(800,138555109974133),(802,1135044010866049236),(803,9298276032309361516649),(804,11745337483),(805,3514653),(808,563016480183779390),(809,900817241850847366),(810,837755300987248698),(811,229255959691314),(812,37783101309054662612598832),(813,4722888954308798857278),(814,307042983687456028022492430370),(815,136351657099416),(818,38689094494803009225408526),(820,2596428235151315378489095767769102),(822,968374534997680271),(824,1139547061006074073),(827,3547447),(828,14020088508102268903453),(829,916151800548483178192161341490),(830,10335953035),(831,3947868970543292301326),(835,14564352146),(836,9150512881256066572303),(837,14647165200672710262850),(838,68915413320605305875996705),(839,28992077886),(840,2028448957264014187361744988487686),(841,14942313105852063088706),(842,702645114417979425),(843,1035908187906162790),(844,1080944184179867760),(845,15052993570294320398402),(846,2089320948200596116642836349575182),(847,1135043457620213877),(848,702641815480746012),(850,2535581007247460636867287574519822),(853,3481935),(854,3514703),(856,3187027),(857,1116972981198831736),(860,316941969902793790644660994070),(861,576512433309696026),(862,3514711),(864,1026944424327389329),(865,3383643),(866,16913440989),(869,3514715),(870,1053922586415644778),(875,8855274904080005603375),(876,1414189110826229786),(879,172627285434410),(880,119311374639250),(881,100948885029553636389298190),(882,38689574245281106435366974),(884,1135044010127851704),(887,4612122917624927993888),(890,3416427),(892,2974031),(895,10067517575),(897,98967590502428),(902,100949254004974105169363023),(903,125356406571175),(904,1026919682631065734),(907,3449203),(908,1540281106246066246),(910,2842959),(912,1135039055613829232),(913,136905574064281),(914,12282183827),(915,1116978477884440669),(917,1121530462130864233),(919,1414180314733232157),(921,1139547610225058000),(922,9150548930945954291766),(924,13208413754460539248710),(925,1013428126947156118),(927,113643749955257346237980728),(930,230906032537662),(931,828761299496566904),(933,7896026202252887867535),(936,1711489363026616436),(940,1080977169931051089),(952,684627416971264024),(969,8633918497494601515146),(970,101167351849095),(985,136903225057464),(986,37783396384898398495891481),(988,6899902018972895789110),(990,12416393279),(993,927821796849270862),(994,1414189110826254383),(995,136128068501605072126751663321861440331782),(999,123157382922336),(1000,28413151371721600143802394),(1003,31133197558862717653696526),(1005,31133197558862717653696538),(1007,1163291),(1009,221199),(1011,138550546104444),(1016,5111781310923889784485484396740702),(1017,37783101309053563033747473),(1019,104575551798932480008347677),(1024,128657693171867),(1025,136904298914000),(1029,1666390692912054322),(1056,1396148323836420134),(1116,8264925050529462878257),(1117,12322934001327489499206),(1118,125359158403281),(1120,968356393055805575),(1121,2941231),(1123,9150666047626010296409),(1124,3449209),(1125,93694961032856553415557145),(1127,62871522002217068389302406),(1129,13577312604388730871887),(1130,1139547610225057999),(1131,2454451367624149564049094705676313),(1132,118207634554904),(1133,13872496542763753201752),(1134,227057741840446),(1135,2535600817311215543840439949131810),(1136,38690090862203211029659704),(1138,38689205319405182097276960),(1139,12282405030),(1141,3481959),(1142,38689574294822350798438438),(1144,1612416766616059942),(1145,118211594494102),(1146,37783101309060161110409278),(1147,1026937277300465809),(1148,91277699689437103546294314),(1149,309519165923712734181814820878),(1150,1080949679992873053),(1151,235304079048766),(1152,16617195862012337906097615151594356742),(1153,10268819591),(1154,98967590469656),(1155,8634085135073625366571),(1157,1121524962492252266),(1158,940910601039015854707158491238),(1159,118211527385238),(1160,1121530463741853880),(1161,123708548259985),(1162,16174743727),(1163,3394610785512998879258),(1164,132506252411087),(1165,14429667481),(1166,14429659278),(1167,128654941454442),(1168,84672663699510),(1169,13892968602),(1170,963850593868234838),(1171,819733752497750062),(1172,7674746338161263214731),(1173,14429937811),(1174,9150670557826466250928),(1175,2176968032516785356826),(1176,3514721),(1177,125909182128248),(1178,132506252411081),(1179,1906744597028558015456429025345550),(1180,3449143),(1181,231453774987314),(1182,2842939),(1183,3416379),(1184,80273610948698),(1185,3121499),(1186,125356406571179),(1187,1134987379708313724),(1188,1008886590141939808),(1189,837749804301860922),(1190,837755852756664378),(1192,1135009373028253852),(1193,123709823754385),(1194,1139536065151566031),(1195,309521584107542001946609573944),(1196,1139536065151492249),(1197,1139536065151606984),(1199,10537320595),(1200,3481903),(1201,32341053336696339367772174),(1202,11437814525719537303574),(1203,1026944424327389391),(1204,4612231005665252327480),(1205,38689205319407381657403424),(1207,7822338331537795268742),(1208,14429921343),(1209,2810167),(1210,16980418780),(1211,3449175),(1212,16617195862012337906097615151594414103),(1213,1139544860908986573),(1214,1761415),(1215,38689094629935189986885658),(1216,819735405792378934),(1217,55919313100224310939861132),(1218,38689426680315922522431502),(1219,100615582810248),(1220,3547439),(1221,118761685434515),(1222,12654745684133082873870),(1223,2810191),(1224,103371643502711450154688534),(1225,3416445),(1227,13892796555),(1228,13893066891),(1229,8301854572422441320502),(1230,113261778665550),(1231,8486430115490425069607),(1233,117659825176662),(1234,14315123807345938333762),(1235,136904298651801),(1236,11745312907),(1237,10336018579),(1238,12550611091),(1239,15101264077),(1240,824241204979908742),(1241,102814740168794),(1242,102816082477195),(1244,1117016417008984216),(1245,2176963526167573512214),(1246,172627285434394),(1247,7708172398800220013483082117505053),(1248,3383631),(1249,2892111),(1250,12322888959833724805134),(1251,3416411),(1252,2842967),(1253,102266259095598),(1255,9298172437973059895374),(1256,9335137992517120303182),(1257,287231710084410253704163573798),(1258,138555109933185),(1259,136355549806721),(1260,1117015865105063990),(1261,126451018653786),(1262,1135039057694302232),(1264,126450683011155),(1265,2028466291749552967052931537059858),(1266,13208413754460270542886),(1267,1008919573410086987),(1268,1053965465020031072),(1269,1117019166458519654),(1270,126455515504774),(1271,16711983288),(1272,2535600816102142132265419658395682),(1273,12765628834750780792858),(1274,138554573168849),(1275,2028466290842674116885172300431366),(1276,1116992771535577142),(1277,1396148323836420118),(1278,5132043911673302753455253155807404),(1279,16980418618),(1280,1116994424628682904),(1281,4280054500499422371866),(1282,208915598876764),(1283,837770698043064486),(1284,98967590404112),(1285,1035927975893524519),(1286,1026944424528707788),(1287,1121521666641600657),(1288,1135009373095297180),(1289,38690090808160015501213752),(1290,126455918198886),(1291,1121521666642116753),(1292,123709823844433),(1293,3121529),(1294,16624574905800796888285198),(1295,1482928),(1296,1121520016703504534),(1297,9150620988537844391975),(1298,1666385741552508947),(1299,3416435),(1300,9335079445721964486801),(1301,91277847263391892178780174),(1302,55617118538808251510825103),(1303,119306676412550),(1304,1666400589724663858),(1305,13651153631024446398519),(1306,72846488431829688402452620),(1307,1909594969065898043),(1308,69518621698681120282239015),(1309,1711436585662947419),(1310,9150639005139001606187),(1311,1026944424931295389),(1312,14429569159),(1313,13208332681418425950255),(1314,3121467),(1315,13892763783),(1317,13245041498890371907606),(1318,1711498159119638644),(1319,13356005721448725102666),(1320,1035946124278948014),(1321,9187564041576979865757),(1322,1666385743700254775),(1323,11476877451),(1324,131953744543791),(1325,3481963),(1326,9335169523762295701716),(1327,13651113082135461191735),(1328,4722848419710780194863),(1329,2089335797133173826439968242941962),(1330,827014676888993628745944915982),(1331,113809252540462),(1334,8486470663288824971407),(1335,8486470663288824971398),(1336,13577366650333239574576),(1337,3449191),(1338,8634112112688173015079),(1339,123709555384531),(1340,12322906976431257542726),(1341,1026944424662982860),(1342,1121521666642092236),(1343,129758144315562),(1344,1026942225236984008),(1345,12349530259),(1346,747786514375139103323181146126),(1348,109412398870107956040917039),(1349,51513710587401913503921931202173648918),(1350,136903694680169),(1351,75264635363109006095352008),(1352,1026944424662892697),(1354,1914089222441615402),(1355,1013423729169449105),(1356,8486326530506415587462),(1357,113261912113215),(1358,126456119541907),(1359,1507377),(1360,309519165923775795572653817873),(1361,7674746351355872551052),(1362,122408351372412926619615298),(1365,131953543463056),(1367,13892763793),(1368,12654745688531666354198),(1370,228707009282110),(1371,316950432568012044583183843357),(1373,9335151511563212128460),(1374,38690238436163497690366014),(1375,1855553423610380396),(1376,123709823770769),(1377,4722789853673566847002),(1378,38689094494807957900247062),(1380,1441849),(1382,15975159621249294188566),(1383,8486475169637500305608),(1384,616567892894588977933727752392),(1385,136904030486712),(1386,36574286196931022201487422),(1387,1035929081647349934),(1388,13208413754460270772294),(1389,12550643854),(1390,1035947225669755031),(1391,75264118786712700272099528),(1392,12765583798204147130397),(1393,2007261),(1394,7895913608963064643670),(1396,15101239504),(1397,69521204589671502350762184),(1398,100949475365906288218857546),(1399,1040450275608510671),(1401,1228939),(1402,316950432973840415854866948125),(1403,12081004634),(1404,136905573990583),(1405,131957033582792),(1407,123315045737123898500644930),(1408,15302107275),(1410,842273196279382070),(1411,1010195646232350740450671951938),(1412,12215099446),(1413,203426093613138),(1414,99517547561103),(1415,247607957310063223079140941863),(1416,118207567044679),(1417,132506252443855),(1420,11745312913),(1421,14020102025497214083123),(1422,824254399454986286),(1423,932345738515636270),(1425,972895727079514247),(1426,12550848566),(1427,1914089222441812010),(1428,106390084321065885076029457),(1429,10537279627),(1430,15200662114420969373776),(1431,131953744789648),(1432,1121530462734844057),(1433,221207),(1434,6715258919705907961910),(1435,118761685434451),(1436,136903694680181),(1437,66498447057536491931697290),(1438,842273197286178962),(1439,11585037213481465929757),(1440,16174743697),(1441,10066550799),(1443,1040450275608019079),(1444,12215279762),(1445,487304456093550977346198510397108112375842),(1446,101716369547318),(1447,1085492869623152852),(1448,123709555335313),(1449,8412728726288996737169),(1450,1085492869623152855),(1451,14430118089),(1452,15975159617400802197518),(1453,1261583),(1455,127006076756103),(1456,8265109701964690702432),(1457,98416425255046),(1458,136905572950073),(1460,14020102025498824892461),(1461,15369437304),(1462,118207634554970),(1464,1026944424595398801),(1465,29922832695026112912244742),(1466,91276814245717717129936913),(1467,14832787611),(1470,963870386017198219),(1471,101167352037514),(1472,13355929156955920621615),(1473,8486511180284925698087),(1474,1026944424595808413),(1475,1026912534798680198),(1476,63145347830456800377844449370605707290),(1478,14362583126),(1479,1035947225669755014),(1480,13893197963),(1481,10537255051),(1482,1666395640982986802),(1484,111225898279992691517685777),(1485,12550643862),(1486,871548477895258300936769241117),(1487,12322934001327489499150),(1488,6774919088359350094984720541106190),(1490,1085467577835462710),(1491,70372704010266),(1493,837769598330044479),(1494,8855450584058429030544),(1495,1026944424595849361),(1496,11745304711),(1497,102266795933759),(1498,12282183833),(1499,12802463769505168965646),(1500,138548934877277),(1501,819708464736944157),(1504,127558852591782),(1505,127006881923177),(1506,69521167678165653793161350),(1507,8412728726838752960665),(1508,1080987064529297504),(1509,1134992874514653275),(1510,1008891537675518010),(1511,810742501329756218),(1512,4685768987975204993897372616614022),(1514,227057741840443),(1517,9150287705671201398812),(1518,1121528813669064924),(1519,8855364996965891448886),(1520,1121521663957368967),(1521,1134986279055695888),(1522,1026944424863801489),(1523,8264979100320718872634),(1524,1711436585998442525),(1525,1035927977034801206),(1526,1135030815652741276),(1527,53199082445646305766228104),(1528,576512433309802522),(1530,6715263390865646919705),(1531,6715263404610951700495),(1532,16617053857904990317674203731435069449),(1533,136901480038566),(1534,819754100107386934),(1535,9150422813659485626426),(1536,12550520971),(1537,238048227287066),(1540,8412728728488557338831),(1542,1080981022584717456),(1543,9298212923638247186507),(1544,7896134288640320413774),(1545,1103483076057931942),(1546,8634085150470546735193),(1548,16443400338),(1549,68917073707745064103821484),(1550,1711436585461702748),(1551,1540281106246066198),(1552,10268844167),(1553,316941969976580762539573641245),(1554,16980295766),(1555,108202661326189092844003375),(1557,1896065476808335382),(1559,316946805790553200696800821280),(1560,1121521666642018461),(1561,100067572031634),(1562,1134986277444886544),(1563,927827290380263451),(1564,648550783880749072),(1566,8633724794875492786192),(1567,1121528813870317752),(1568,316950433269073898224575283262),(1569,13208332681419566997542),(1571,131953476337776),(1572,13651032017342168522807),(1573,1135035756072149085),(1574,122407096840672632358789126),(1575,16617114722467984875198678134427828230),(1576,13208350699117684908079),(1577,1053910490579599466),(1580,94909827478753528008081455),(1581,138554572284001),(1582,8855491099955487432747),(1583,1080963428250927248),(1584,12282364057),(1586,58491062446391488167112047417361137696),(1587,9150422813660022513722),(1588,8855401009271242760281),(1589,7895891089862395871265),(1590,6641602571443454615585),(1591,14020606428656486285402),(1594,9298122867041077305433),(1595,98967925956720),(1596,927820694115704847),(1597,7600761203479598972961),(1598,623996739842250302912289292344),(1599,9297843639464321851425),(1600,8855139800492855271457),(1604,927838841628008529),(1605,38690238458679296803717176),(1607,9298212957725321977899),(1609,623996742055589375779793256504),(1610,1040450275608486038),(1611,316949224232528776009641082936),(1612,1008908581582118970),(1613,16107413616),(1614,15704760426),(1615,837755303000948879),(1617,13892821131),(1618,7896044216647773003834),(1620,316949224232528776009641058360),(1622,12282110087),(1624,8523364136590689566854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e41f381951695 0x134411782350cb6 0x19442fa85450a8e 0x1c84456867b1062) (w 0x24340a887dd108e 0x1d143988a2714e6 0x54619d88dd156a 0x1d1453980d30155)) (q (w 0x191c41a84d1006a 0x2ae45a88b11156 0x13d4286850b09dd 0xd540e385b7032a) (w 0x17e429a85b50b66 0x1cc44758a5b0bea 0x2f5451b853f09a2 0x22cc4548833115e))) (q (q (w 0x5443f08849113a 0x2ae01280970156 0x20bc41685ad12ad 0x34e01a88351062) (w 0x22c426882a915b1 0x29cc01285091916 0x34c1a084230e8a 0x5460558281012e)) (q (w 0x8be46e87311219 0x1eb42a284911579 0x10dc11a81fd0a22 0x19ec41888c70baa) (w 0x22d439088ad0f16 0x8bc0a887dd108e 0x289c21181d303c2 0x237455a83410e3e)))) (q (q (q (w 0xa0404b802501a6 0x34e0558299052a 0x17d41aa83ed029d 0x1434285814f8bf2) (w 0x14fc44e88490fc2 0x2f5439881e109a2 0xa3a0a8ca3714b6 0x54447a84f306ea)) (q (w 0x13444758a5b0a66 0x140c01a8a370a7e 0x22a441988af0fe2 0xa5406988b71166) (w 0x30d2055c0970156 0x15bc52840d3874e 0x25e0558097004a 0x2d1a04ac21f0129))) (q (q (w 0x55c5e8810b0d0e 0x424495816502d2 0x2ae01280970ae2 0xedc3608a7b0c4d) (w 0x42c0fa8aa28217 0x108c63e818f044e 0x3440d2841b0426 0x5940b48cb10cda)) (q (w 0xa541408b5f0212 0xe407b89710532 0x9404b80ab1396 0x26c207bc0970ae6) (w 0x4242a48165027e 0x3dc04b802516be 0x15cc04b40ab8156 0x2d7c65840978156))))) (q (q (q (q (w 0x3de2118b368157 0x31f44d884231645 0xa0414a8971028a 0x314495816502d2) (w 0x294401282bd0212 0x9604b8565004a 0x4240b281310d75 0x15a4012410b8396)) (q (w 0x25e1608025812e 0x25c4e58a510005 0xc042ba899c82a3 0xd43a28a7315b2) (w 0x944623850309a2 0xb7c19189a3123e 0x9416680970592 0x6960a8856f02a2))) (q (q (w 0x140c50a84331951 0x24144d18251188e 0xa0414a8299059a 0x69604b8025034a) (w 0x268c281842d0a39 0x7f6261883283a7 0x962117c39d1659 0x142446d84d10b5e)) (q (w 0x21fa125ca15123e 0xe8c125425988fe 0x29cc596839d074a 0x1d1446e84e11192) (w 0x311c01a850915aa 0x9443e78a150a06 0x25c2f582c9059a 0x5440d2856f0806)))) (q (q (q (w 0x6544f2424b804a 0xa6420f827d05f2 0x654476427581fa 0xa6420f827d05f2) (w 0x20c4463803501fa 0x3f621188a7115a 0x24143a28a7304e9 0x2854281843b006a)) (q (w 0xb2416687cf04a2 0x17ac125842301fa 0x5440d2856f012e 0x2a448f40fd804a) (w 0x124c1f040a9940e 0x107c20b84c90206 0x2b6450982f90846 0x247c05484d10502))) (q (q (w 0xd43a28a730a12 0x4dc4f940a984a2 0x285405485028207 0x15bc04b82c9059a) (w 0x3f40128151034a 0xb241668c46812f 0x25e01280970153 0x25e04b856902a1)) (q (w 0xb345e7810b123d 0x424055816502ae 0x15ac4e580030592 0x941608097004a) (w 0x2712001c0970ae6 0x50c3924097873a 0x3f60438c008157 0x5140a181410d41)))))) (q (q (q (q (q (w 0x5140a186988217 0x4ac517812682a3 0x50c0a286b2834b 0x9d659586b28497) (w 0x5e60bc817b0b51 0x29ba13ec3d11015 0x13440b0428f978a 0xc8e1ea8c4e8553)) (q (w 0x13a219dc0071181 0xda4338434b8892 0xbda1f6c44914f6 0x101e2248447113e) (w 0x25212fc25f151d 0x41c37f409580ea 0x10fe07c863a886f 0x291a248c4330ef5))) (q (q (w 0x7c403544c381ea 0x2fe2056c0ad0162 0x2c608d811d01ae 0x255206bca3f0991) (w 0x2bbc568411b94f6 0x112427483f107fa 0x18840868168823b 0xb7c5008a1083e3)) (q (w 0x14460a2867c89df 0x145e083808d02d5 0x227a28fc107148d 0x52c46e452589d2) (w 0x183c30488b48a8b 0xf5e1eb88808ab3 0x107a2cecc6f10f5 0x22ca20fc02d0052)))) (q (q (q (w 0x1f422d8c6090c16 0xd0c2dac14b026e 0x17160838b628b87 0x171e0a5819f0cc9) (w 0x170a230c2cb08c1 0xa9c45687ad18ba 0x17ce0f681da8bab 0x27ca313c4e9151d)) (q (w 0x22da318cc1d1286 0xec44546378ab2 0x190e2a481568077 0x21f2323c0750021) (w 0x2852326c84f073a 0x1996163864f8596 0x1332335c343149d 0xbac16143bb8776))) (q (q (w 0x2174307885a8587 0x22bc30788ac8cdb 0x21fc307887c8cf7 0x2144308885c8d47) (w 0x147430885028d6b 0x28f430888888da3 0x52c15389cb0396 0x22a430788a68da7)) (q (w 0x1b6e223895a8dab 0x1d522d8c5b10c6d 0x217a31bc763033e 0x223a373c8510c1a) (w 0xfdc567403b8076 0x67c40c46ed87e2 0x2f2444746f3914e 0xff431346f798b6))))) (q (q (q (q (w 0x1c060a5897e8dff 0x52c1a18bb708dd 0x2b3c3768aea8e0f 0x2fa4522872e8e13) (w 0x16ee0a585ba8e17 0x1302204c14b0811 0x52c25e44c18296 0x11ce0a58472897b)) (q (w 0x11ba238c14b08e1 0x52c25f446f8296 0x12ee0a584ba897f 0x103a206c14b0819) (w 0x52c205440f8296 0x11d60a584748817 0xe021bfc14b06fd 0x52c1be43818296))) (q (q (w 0xe0e0a5838286fb 0x25a2389c14b12d5 0x52c46b47158296 0x1c960a58ac48e43) (w 0x1d12394c14b11c1 0x52c55a472d8296 0x1d060a588fe8e6f 0x52303c14b0c0d)) (q (w 0x52c56140158296 0x1d160a589be8e87 0xd623a4c14b15e9 0x52c5ea43598296) (w 0x6e0a5801a8e9f 0x23923a9c14b1741 0x52c24f47bf8296 0x1f2e0a587f6893f)))) (q (q (q (w 0x23b23e7c14b11e9 0x52c32d47d38296 0xe5e0a583968cb7 0x24da3f8c14b15a9) (w 0x52c55e47f58296 0x1fee0a589ca8fef 0x1f42328c14b0ca1 0x52c55047d18296)) (q (w 0x202e0a58a368ffb 0x298241cc14b1711 0x52c32c48498296 0x21a60a58c228cb3) (w 0x26122e0c14b0b81 0x52c34e48bf8296 0x1aee0a586ba8d3b 0x2fc2460c14b18c9))) (q (q (w 0x52c01c48c58296 0xd060a583408073 0x324a463c14b192d 0x52c62048c98296) (w 0x23460a58990919b 0x2e72371c14b0dc5 0x52c04f48d78296 0x236e0a58a12813f)) (q (w 0xa46ec14b156d 0x52c01240038296 0x52e0a58c2e804b 0x11ca470c6cb0e81) (w 0xa7c18e48e3938e 0x239637484c8863b 0x102a474c6bd0819 0x1032476c6031562))))))) (q (q (q (q (q (q (w 0x180c074819f131a 0x87432580d491df 0x35636c867f0d0a 0x133457185970bd1) (w 0xc0403a88ee843b 0xd0c532886a8b2f 0x21e44e288608c97 0x23d656984c68cff)) (q (w 0x1f9a2f7c19f0bdd 0xa7c47fcc470c16 0xcee014833a9213 0x4b459780a30899) (w 0xa8c22880f9123a 0x4b62b9801a8147 0x24361a181cb0fe9 0x24de1d6811d12cd))) (q (q (w 0x250e14b8c130bc9 0x5940b480550671 0xedc494494f8536 0x162a4abc213016e) (w 0x1b3c38284bf06ba 0x2fc348435d8746 0x24c425d40bf87ce 0xf9e308842d0e82)) (q (w 0x1a4611589831681 0x4a24aec5fd0b31 0x762094c4c902aa 0xda453f4155828a) (w 0x25a64c9873683b3 0x924b5c1cb0e85 0x1c741bf496d934e 0xc824bfc4750e3b)))) (q (q (q (w 0x2002190c9c5131e 0x1c02400c3930ada 0x30ac363498387a2 0x26361e88474930b) (w 0x26460f781f50165 0x11c21a7c363069d 0x20c21b1c9c70262 0xa842f449958476)) (q (w 0x268636589f28543 0x180c0cf823b13a5 0x26de2b4801a9363 0xac24dfc98f0c2d) (w 0x125c26541e583ca 0x273623b846e9397 0x1c1a476c23b11d9 0x2d0c3ed470787a2))) (q (q (w 0x1b0426547d78fae 0x274e2b7801a8fb7 0x103a4efc49b0991 0x4dc5014a0187a2) (w 0x28be1dd83989427 0xe62194c3290bc1 0xe541bf4399926a 0x20b445f8804946f)) (q (w 0xf442384a45950a 0x294609b88c49493 0x29862c685450e09 0x103a532c60b10bd) (w 0x192c1bf440f8d7a 0x195e32b87368c97 0x29a630482cd10e1 0x181a022c43d0089))))) (q (q (q (q (w 0x2d240aa443d8d56 0x182c4b48c1c82ab 0x29ae63080b892d3 0xa6c43786090049) (w 0x3094115887105be 0x287c4d140258172 0x96012822b057a 0x6c3be822314d5)) (q (w 0xd405c803902de 0x182c5c6879f1046 0x944368c2510e2 0x19f402889569047) (w 0x2a0c4a8892504c6 0xc4b68cad0536 0x21c4305882310c6 0x219c05c8b8d184a))) (q (q (w 0xaec012c02510da 0x9601282bd1346 0x2b92411ca950c0d 0x1d6c0b8879f0136) (w 0x255e012886318d6 0x1545da82bf0171 0x1e7c2e88957124a 0x218c635875b02e2)) (q (w 0x54c4c34925804a 0x5a40a080230172 0x1e7c49280f502ca 0x1d6c431817118d6) (w 0xaf44d14925804a 0x25b205cc0b90576 0x1df40d789a70b62 0x2e34612879f02da)))) (q (q (q (w 0x2e449280250eb6 0x31c51f83cc804b 0x1df623e84bc8eb7 0x1412371c3430dc5) (w 0x296c303479f85f2 0x182c2a28abe924b 0x19dc54549578a7e 0x1514367496d9312)) (q (w 0x29ae1d384be930f 0x244e5f2891312b5 0x11ca53fc39d0981 0x38c31d4a8388fe) (w 0x2a1e1458728950b 0x11d2411c3431045 0x202440b83d10686 0x6044024475901a))) (q (q (w 0x95436b4a8b806a 0x1a6a12ac205040e 0x1c32547c4250856 0x307c4064a93887a) (w 0x18342468396952b 0x2a0e09b8a829543 0x23a618088e90e81 0x12ea520c08b1481)) (q (w 0x1fda386c70d1386 0x20040b347f78b5a 0x133456e89c38996 0x270a551c57102d2) (w 0x13340b48aa30826 0x1b1c4bb840c9387 0x21f4224847310da 0x11dc44d895b0b62)))))) (q (q (q (q (q (w 0x238c35146c78846 0x115c436840d0d6e 0xde41bb86c7088e 0x59c42d80e30262) (w 0x11dc21189c302d2 0xe5403684cb099a 0xdd44c2847286ef 0x1a8c471c9170d8f)) (q (w 0x11dc223845710da 0x238c43644578846 0x256c2d8887d0892 0x216c071813108ae) (w 0x226c4e1816902ce 0x115e2118477072a 0x226c24d8c310b61 0x1b6c2d849858996))) (q (q (w 0x245a551c89b0892 0xaf46234aa78602 0xdc30c4aa98576 0x35434083070342) (w 0x1ffc45388ad0db2 0x15d42b8856d0ece 0x22643ee8847010a 0x1864471885a8c33)) (q (w 0x38c5548831026e 0x108c23b837702ca 0x2a8c436887d0f5a 0x1e2c265898508ae) (w 0x133405485b108b6 0x86413946d9872a 0x1e4180881911de 0x15bc4538a990ffe)))) (q (q (q (w 0x2a8c43684230ad6 0x133422d878b0996 0x1aac3a948e390b6 0x27cc3ff86c90ae6) (w 0x238c45685d50686 0x21f44c2847710b6 0x132c2668aa310da 0x22b407380d48bab)) (q (w 0x15b430c87670ffe 0x33c2ea80850aea 0x211c418814700c6 0x1eb423b88990fba) (w 0x132c551886d130a 0x4c4266845b0f16 0x1b1c1c140cf80aa 0x1b2440c86ab01d2))) (q (q (w 0x15dc1a189f3129e 0x35642d8377115a 0x3542b58aa7114d 0x544045808d10b6) (w 0x1b64098815f019e 0x21f4211847706ee 0xdbc22b8aa310da 0x132c4c28ae9094e)) (q (w 0x2a42d8845b0f16 0x2364458395099a 0x1eaa054c3430fad 0x14e2067c8b1090e) (w 0x17f42af40d5924a 0x2b3434740e783ee 0x115e11d874286ef 0x157e3a6828b0ed1))))) (q (q (q (q (w 0x15de14d845f05bd 0x1756206897313f5 0xb8c17385331089 0x1b1e1998afa8c33) (w 0x10d2364ca370995 0x1c8236cc45508b2 0x9f44264721873a 0x1d0e427885910ae)) (q (w 0x1d323a9c9e9110d 0xc0450047d7885e 0x7661b081d88fff 0x222a471cb9510f5) (w 0x150c0e848ef98d2 0x169c1e888e283a3 0x307c468884e8b4f 0x24964778c1e91c7))) (q (q (w 0x222a2dec4530b79 0xfa3acc75905ae 0x218a032c00500ca 0x21f2431c8731306) (w 0x88c16f46b98d72 0x23bc1ce8c10929f 0x261611382de92e7 0x209a431c13710c5)) (q (w 0x1b4e51e86d30c22 0x1ad635a826b0dcd 0xe02373c4e9175d 0xc7c2c349e98742) (w 0x3a4206431b8636 0x28de13281809403 0x180604786011245 0x2a6613285751535)))) (q (q (q (w 0xb6454c81810fd5 0x5a254cc03504ca 0x5140a18b1d14ce 0x1fae01a87eb0fd2) (w 0x1fac0b28b1f0fd1 0x252a3f5ca990fde 0xd43ca8055056a 0x9ec0b4829b0c6a)) (q (w 0xad630180030536 0x27b462f8501152d 0x2544473806703d2 0x252c46a813f00b6) (w 0x2f3416f845f1042 0xd431a82b5020a 0xc14d85cb16d6 0x265c4a542b58c06))) (q (q (w 0x41407f85771042 0xad43018003006a 0x180c01c82b502ca 0xad654c87eb1516) (w 0xad222fca991515 0x9fc3e145018aea 0x20840b4808b042a 0x140422f82b5006a)) (q (w 0x140441082b5136a 0x3f44104215806a 0x41407f87c3006a 0x140415a845f042a) (w 0x4162098b8e81fb 0x634166857307f1 0x267210ac0030536 0xc14d859104c6)))))))) (q (q (q (q (q (q (q (w 0xc14d85b7042a 0x9fe14d85b6842b 0x15d410a42b58006 0x104e0e585c0842b) (w 0x117e017857113d9 0x140616f81ef0e21 0x1d1a15ac45f0569 0x654209445f83de)) (q (w 0x16de14d8b2e8827 0xad615a8aaf0006 0x172c16f825708bd 0x8542db42578536) (w 0x30dc4c1445f8006 0x254c4268477109e 0x98c57c80b70892 0xb7c0f7899d058e))) (q (q (w 0xad4410885108be 0x27bc10a801b0072 0x2de07e80030536 0x182c42f82c90a01) (w 0x85614d89ef10b6 0xa6c4a7857115ad 0x2fec13d802f042a 0x140a017c0b70536)) (q (w 0xb241668c470c1e 0xba15ac5b1042b 0xbe05b82b504ae 0x2da12bca6510b5) (w 0xbc597445f856a 0x281a280c45f0536 0x16de14d81a90592 0xb342db85bf0125)))) (q (q (q (w 0x117c14d89ef0a02 0x95c2ba8b2e8127 0xbc22f829b0126 0x18243f3402f816e) (w 0xba05bc5030127 0x2754001445f8ace 0xb3416486d08a03 0x4dc43f45b784d6)) (q (w 0x16de2db80028c6b 0xb34368c2c91339 0x182442e471188be 0x26723f5c0030f2b) (w 0xa6c16f80670452 0xbc388885f0fd6 0xb042d8402f88be 0xbc2bb802f0006))) (q (q (w 0x1c462bb802e88bf 0x24e15d809304cd 0xb24133c5671339 0xbc00182bd0126) (w 0x21f2017c71108be 0x9f645688a704fa 0x101a22fcc3303b9 0x183446b44078882)) (q (w 0x1fae16c88f88e23 0x1df23f7c61314d5 0x184c53f477d8c1a 0x235e01a8962909b) (w 0x4722e1c4870b85 0x184c1ae411d85da 0x9fe2bb827e86bb 0x3f247cc2c10125))))) (q (q (q (q (w 0x18442dd46a58d4a 0x1bb617686ec8b77 0x1b62486c0351219 0x182c46646d988b6) (w 0x237630688dc919b 0xc8a05fc2e5017d 0x2c0aa432385ca 0x97e274825e82ab)) (q (w 0x2c21a0c5590681 0x4145a840b182da 0xe4c0b485710062 0x4122acc3b3010a) (w 0x24242d841058062 0x231e30788c69213 0x1fda2e3c2d90b8d 0xa5c2df47f78c12))) (q (q (w 0x52e309814a852f 0xd021f6c4c507d9 0xa7400443418b96 0x258e2ba801a8b7f) (w 0x14024cbc1370f45 0x140600189d70b6e 0x16de3b4860f0ecd 0x26d643f86091101)) (q (w 0x281e3b586090ed1 0x51a33fc64b0cfd 0xb3c0b3862100a2 0x287c0fa80b711f2) (w 0xad41de822b015e 0xb2450440af8a02 0xbc04f8075140e 0x26da532c06d015e)))) (q (q (q (w 0x29941668a0700ea 0x1b40578603005e 0x1aa532c003056a 0x2bc0ad836f00f6) (w 0xef4236800304e6 0x8ac16f82990a02 0x7d40fb8a3480d7 0xb7c14c806b015f)) (q (w 0x1ae28083bd0456 0xb3416582131259 0x1f2a0adc22903ee 0x29a43d8883507a2) (w 0x271c4c98c59140a 0x6c35786a70c52 0x15a42b287090c96 0x26d430183730ac6))) (q (q (w 0x182441a464b88ee 0x1c74239492d9066 0xbc262864a8e3b 0xee41ca82cb14ca) (w 0xaf4001850102b6 0x18fc30b43b9859a 0x1e3c3d888710162 0x192e3f288a1116e)) (q (w 0x21bc058863f183d 0x1f8444e878d0f5e 0xb8c19e864b0c12 0xf5c30487ae8163) (w 0x33a31fc9b5026e 0x18a415881cb0ac6 0xbc1bf871d0d5e 0x26d40ad839514ca)))))) (q (q (q (q (q (w 0x180c2b4801b0a02 0xc15e892d0c7e 0x2c2067c2cb059a 0x21bc1f2891712f2) (w 0x1e3439384070472 0x63c30487e1113a 0x254414c828103c2 0x281c0ad83b5031a)) (q (w 0xee4264842300d6 0xaf4496863f0a02 0xc4da80cf0596 0x22c2035c02f059a) (w 0x33c1a1806b0ac6 0xb340178003136a 0x2c60d7850080d7 0xa5406285930801))) (q (q (w 0x287c28082130162 0x2c60358003016e 0x1a0c23b86ab0d91 0x72c09b82b10b6a) (w 0x9442b1891f0686 0xb2457b87030582 0x27c53285010162 0x2da058c02f00d6)) (q (w 0x2c41638003059e 0x183c3d6406b80d6 0x183c41940b18f5e 0xad400140c59062) (w 0x1c3c13c400380d6 0xa6c2e58b6b0e8e 0x33e164806b8006 0x98c0f484ff1221)))) (q (q (q (w 0x188c067895111ce 0xc14d81490aee 0x1ec430587ac82b7 0x33c03582c7035f) (w 0x56c001829b0c46 0xc2bb85b8819f 0xc2b9829682b7 0x29f41b7892883c3)) (q (w 0x2dac3ed83391836 0x7a419989a70b96 0x1ac1318af908a6 0xc14d82df03de) (w 0x98c4888591165e 0xb7c0f7806b11ce 0x129213cc0030536 0xd3400142958a0e))) (q (q (w 0xa5c166806a8533 0x15dc00142978006 0x1d7c45c8b748673 0xb340f0806a869b) (w 0x56c209888883c3 0x209c01a82c90ad6 0xa5c0f087fb0072 0xa6410c8279019e)) (q (w 0x8420adc0030aee 0x7860ad80030536 0x846001829b16fd 0x202c4b089850699) (w 0x914413800f006a 0xbc2e58b6b048e 0x6e401c888f1116 0x6540ad8279019e))))) (q (q (q (q (w 0x9ea122c0030536 0x6ac4a4824501fe 0x6e401c81e10422 0x9e406780030536) (w 0x1b1c2f141ab82b6 0xa6c1fc825b1286 0x2fec0d5857302b6 0x5340be41e18006)) (q (w 0x15cc14d815b07f2 0x6ac0f081a70006 0x5f621e806e829b 0x9fc002820f13d9) (w 0x534001829b05be 0x6ae13f8002834f 0xb5c03a82950cd1 0xa6c1b988b90ebe))) (q (q (w 0x222c01781950006 0x6e401c8827006a 0x56c0d381ab0352 0x21ca017c279019e) (w 0xd40ab81d710c6 0x2c0028b870f46 0xa6c2e58b6b029a 0x33c01c8827005e)) (q (w 0x56c0d381a90372 0xce400182790356 0x8a4033806a805f 0xe01780030532) (w 0x195c51385a713c1 0x31d423e877e805f 0x100c26084bf085e 0x19e60788808073)))) (q (q (q (w 0xb5a035c9871181 0xdfa067c37f173e 0x11f442f414d8df2 0x56e145872082af) (w 0x10220abc157109d 0x109c5a841a78602 0x6a610983b30ab2 0x160c1c982f909ed)) (q (w 0x171c3f5819f00da 0xc05c41ab872a 0x205407487868373 0x1bfa0f0c1a70816) (w 0xe74418420f87ee 0x3d401181688423 0x283453d8b52848b 0x24f44de40df81be))) (q (q (w 0x96e11d870a848f 0x9e622489190e11 0x9ee03a821f0d39 0xdfa13fc8e113e5) (w 0xc0439c42958686 0x126c3d3895a852f 0x21fc1808ad88533 0x72c35d429b90f2)) (q (w 0xce649f89bc85af 0xf8a1a6c1930cb5 0x276c43d436f819a 0x21b214dc8610536) (w 0xc0c0427d84fa 0x90612084f28767 0xee614580030f2d 0xfe618381a309f1))))))) (q (q (q (q (q (q (w 0xf4460f89c90f95 0xaf415d8a088827 0x6c2b48766884f 0x170c09b81cb0c62) (w 0x121c2138757006a 0x6f40da84f4884f 0x20bc268882c836b 0x12fe5f58816894b)) (q (w 0x1faa27ac42d0f7d 0x28fc26544f78396 0x14c45398c2689f3 0x10f41c185c70e5a) (w 0x1b448e44ff8602 0x2e9c58786ba8a03 0x15de2d68a5e8a63 0x1efa2c8c47d07cd))) (q (q (w 0x21922c9c39f02e6 0x138426d8875013a 0xbe0178736813b 0x314a26dc6bd0815) (w 0xe422d3c6110c1a 0x14fc2a589f1049e 0x6f42898aa50bea 0x1e443d287f10ba6)) (q (w 0x1c7c24485ad0f36 0x1cb438b85450e62 0x187c3cb424f8c1e 0x2bfc2fa854b0006) (w 0x1514398824f0872 0x183c3cd87910f4a 0x1c543d7424f8b5a 0x3044ab81928723)))) (q (q (q (w 0x1c7c39f872d0e2e 0x269436e86b10a8a 0xe442168439154a 0x2f2c244848b049e) (w 0x17ac307879b0f4a 0x93e3d187af0b5a 0x93c1c8c6510f5d 0x1e8424089f0849f)) (q (w 0xa142fa879b0f22 0x132421187150ba6 0x1514398871f08ee 0xc3cb85ad0c1e) (w 0x93e3d78391049e 0xa162658bc70991 0x13da1c8c3d111d9 0x1d414a44898432))) (q (q (w 0x23640b980108917 0x30722a5c101020e 0x1ec03245b988fa 0x1b742d9834c80cb) (w 0xd141a1861b13ee 0xd360018604868b 0xd322d9c7b50eed 0xff42f045e38ade)) (q (w 0x1cf231fc4c917da 0x18c460e813505b6 0x9cc16dc831084e 0x1eec07e88bd06da) (w 0x178c417881f1052 0x25c405c80e90502 0x1e6440287bd0eee 0xd4c21181f50caa))))) (q (q (q (q (w 0xb2c110863f14fa 0xd34001829f1756 0xdb601a882b0bd6 0xdb43ed8b4f05b5) (w 0x108c2298a7d06a6 0x20a43dd80fd0c7e 0x178c417882b103e 0x25c405c80e90502)) (q (w 0x1e6440287bd0eee 0x17ac01a82cb0caa 0xb6e001829f1756 0x2fb42b48573041d) (w 0x84c16d85df0992 0xa7c5d585eb0596 0x20b216dc34d0006 0x20c41ce870d0ae6))) (q (q (w 0x209c23e8ca50ad2 0x25c43de80b905b6 0x20bc001834d0c06 0xb6e07e80350bc6) (w 0x17ac0c682cb12a1 0x1fcc3ab436d85b6 0x195416f82190446 0x20c41b681d5058e)) (q (w 0xd3407e82db122a 0x75601a85e3105e 0xb1c32a87df08e5 0x29c403687050d86) (w 0x9443ab83a10d4a 0xb7c10c82210446 0x178c4178343069a 0x20c216dc0fd006a)))) (q (q (q (w 0xd41a682db122a 0x2e42d9880485b7 0x1ef401a883312e2 0x75616d81d50006) (w 0x752039c03700e5 0x214216dc0030302 0x1eba13fc88904fe 0x14c4102434d8c6a)) (q (w 0x9ba1b6c68f1312 0x109e16f82810a62 0x1a3c33b836d0432 0x1a3c33b842686db) (w 0xc04216840c884f 0x14c6145826e88a7 0x28022d9c39d1541 0x112429445e38866))) (q (q (w 0x8dc1e785a88a53 0x1bec37e86150d16 0x6ec2be85510cba 0xc7c023801903ce) (w 0x262402182070b82 0x289c30388eb0d1e 0x134406a83570e6e 0xc6c29e8a5c808f)) (q (w 0x1e3c1208ad912b6 0x16b42d7870511d6 0x14243f885450c0e 0x108c20187830c1e) (w 0x3f453d8353088e 0x11243c684410f0a 0x1e1c26885670f16 0x1dec2b887890ef6)))))) (q (q (q (q (q (w 0x1dfa0ddc77b0ada 0x1e3c2d687f105b6 0x108c3c68785086a 0x11243c38441088e) (w 0x8dc2b1878a846f 0xc3ba42378ad6 0xc6e2b9877305b2 0x174c240861f160d)) (q (w 0x7142d688cd0e52 0x151429f871f1046 0x87c3fe41c58c1e 0x1dbc0e2877e879f) (w 0x1dd41a987830ef2 0xb043c741c58006 0x1e2c3b98789038a 0x108c2b985650f1a))) (q (q (w 0x6ec3c28a7b0892 0x24320e2c31b046e 0x15943c583a1043e 0x6ec2b9877300ea) (w 0x7143bb82370f12 0x29ec4a9874d0efe 0x1546223878512b6 0x19422bec78516a9)) (q (w 0x11243c6857d08ee 0x15f62a8878f0636 0x37c3a680950259 0x1e2c29f87490eda) (w 0x15443c786090afa 0x7143bb877f0686 0x1e24224878d0f0a 0x25618d81bb046e)))) (q (q (q (w 0x4b601a83b30eed 0x1e3c4ad83ed0995 0x108c09687f10b5a 0x1e343c58785088e) (w 0x71604a87870892 0x18ba18dc95b0ab5 0x6d42d2823b046a 0x1cc4539871716d2)) (q (w 0x1c542d685450e5a 0x134418d878f0c12 0x1e1c3c287830ede 0x108c3bb80350f1a) (w 0x8dc3c48a7b088e 0x1e140e28449012a 0x29ec223831a836b 0x1e140e282378892))) (q (q (w 0x1dcc03a88be8637 0xc3ba8219044a 0x154452685988aa3 0x174c5a085070e9a) (w 0x1ca438f87310502 0x6ec21183b30a8a 0x71411c80950f0e 0x18240da87850882)) (q (w 0x11243c6831b0f1e 0x1e3418d878f0b5a 0x16b43c640958892 0x1db4243877e836b) (w 0x151439882bf0bee 0x6d43c68609025a 0x1d4426441b58f1e 0x182404a85450e62))))) (q (q (q (q (w 0x1ddc01a878d0f1e 0x1e343c785ad036a 0x6ee04a84c8836b 0x2540dd85230e11) (w 0x71604a8919036a 0x29e218dc0950999 0x15940e2443d887a 0x71604a87850732)) (q (w 0x6d2291c4d10cd5 0xaf448241b58582 0x6d404a86e9053e 0x6d604a84c90582) (w 0x15461b38b570781 0x1dfc3c7860b14a1 0xeec06f895b0eda 0x2543c281bb0aa2))) (q (q (w 0x6d43bb80030eea 0x13340ddc1c50f16 0x24dc264455b812a 0x2543c2855b0636) (w 0x96c3b641c5838a 0x255451f878f0efe 0xc3ba8785075a 0x7143c681b50eee)) (q (w 0x1c220dac0950992 0x6d40dd41c596ae 0x195a04ac095099a 0x8ec32888c508d6) (w 0xd0c3e841b58b5a 0xc143b841bb8396 0xab212dc4371656 0x7ee11d884103f6)))) (q (q (q (w 0x184c3c6826b0f15 0xc6e306878f0c22 0x11ae00188c50ee9 0x59c09881450eee) (w 0x1e0418d877100f6 0x4dc235455b886e 0x1db42ad892b0eee 0xc6e3bf87810636)) (q (w 0x11ae3c580e91031 0x222c23588fd0d71 0x317430989068ab7 0x15f63fd86d304d6) (w 0xb7a2d3c6130b4d 0x222422d82a3043a 0x222422d84c90b4e 0x3a405c421d8b4e))) (q (q (w 0x84c09b82791376 0x67c5ee8a530f56 0x21ec2b28789114a 0x205c135823b043a) (w 0x169c44488970006 0x8dc1cc421d915a 0x2e40748390846f 0x225c1cc8423046e)) (q (w 0x205c14585a71112 0xa422d7c87b0006 0x1e24063839912b6 0x28f43048c8f0b5e) (w 0x225c0fc882f043a 0x31e45685a71112 0x31c15e82bb123d 0x188c164891e818f))))))))) (q (q (q (q (q (q (q (q (w 0x242a148c60b1162 0x15e433d8291059a 0x31e063860b1162 0x15f4413860d191d) (w 0xa4606381cb03f2 0x1d407489bf0529 0xef422a87570eee 0xe642658b4f072a)) (q (w 0x8dc05c85671042 0x15f641588250006 0x59c5be80290121 0x4322d3c00302ca) (w 0x169c03180790192 0x8ac4ae40798006 0x1314548833300f2 0x15f424b849b12b6))) (q (q (w 0x3142b382370732 0xc1bd81f9147a 0xcce06381cb1056 0x154c03a87070171) (w 0x209436083250eae 0x11dc249895b098a 0x307a2bec3951056 0x3a44128295131e)) (q (w 0x116c03a80b90eee 0x13243ab84230892 0x20841ca857d142e 0x20ac19988d50e66) (w 0x31c0e5800306f6 0xaf447c43338582 0x24a2d7c4490afb 0xd8c4b64093857a)))) (q (q (q (w 0xf4460f86bf0d6e 0x2854074819f15ee 0x180c5d28565120a 0x23fc10c84770006) (w 0x2e421182df0c46 0x16bc049845b0006 0x187e16e83638666 0xaf407385991211)) (q (w 0x13141b185df0c3e 0x24e15d83330126 0x273c45580750641 0xc8445440e7872a) (w 0x39c304885d0d12 0xe541de8a07136a 0x15e42b285670996 0xc05c84230b62))) (q (q (w 0x1af460f8af681cf 0x28540cf826f0cea 0x2414231856501d2 0x108c0018603057a) (w 0xaf447f432188b6 0xaec14080e70642 0xc2d780b90126 0x2c4c4ce40e78666)) (q (w 0x28242b28a150b2e 0x23fc5a08ba5120a 0x24c15d842308b6 0xccc00185af0172) (w 0x39c16f82190c46 0xaec0738623016e 0x1e5442f40938666 0x3a45258c2681cf))))) (q (q (q (q (w 0x285448284d1033e 0xa0414f82a308c6 0x1a72190c0030c06 0x285403a86e91432) (w 0x86415d8b251412 0xc19082df1682 0xaec4ce4363857a 0x31c2be856506c6)) (q (w 0x24c48c82bd0666 0x13162b2870886c7 0xd8c05c84c9126a 0xd8e04980031232) (w 0x132437482bd1211 0x182c3b3457d8b62 0x182c40c45978ed6 0x15f22d7c003103a))) (q (q (w 0x24e199809306c6 0x307c41084231231 0x19d447586bd184e 0x8437543638ce6) (w 0x1c401b83f9060e 0x8f45a081cd0eae 0x9c41408283050e 0x180c074836304de)) (q (w 0x67c0e5881f1052 0x1d41ca869c8043 0x1ba43ab8821099e 0x116c5a082191232) (w 0x843bb844d0546 0x72c416892d104a 0x24d42b384c48043 0x8405c844916aa)))) (q (q (q (w 0x182c4188565094a 0xdec4158c8f125a 0x72c00183330126 0x18343f34021818e) (w 0x9ac01bc2bb0a3a 0xb044ea4071857a 0xb0437b407180e2 0x86010829100e2)) (q (w 0x1c644c860b1141 0xc40c860f1035 0x221c30688aa8127 0xde15e8036818f) (w 0xa0e3f588c318a1 0xc407860d1039 0x2074304881a850f 0xcce305878e8523))) (q (q (w 0xd8e455860b114d 0x20ca148c0030521 0x20d21fcc8270c22 0x2102267c8270c1a) (w 0x258449c87eb09fa 0x8ec15686830d02 0xa1c01084fd833e 0x31a01bc037099e)) (q (w 0x24b201bc0370aca 0x84226829109fa 0x8427e8290818f 0x133e2b38808850f) (w 0x1e5c406857d8b86 0x87427e881d1612 0x15e40108003050e 0x84c13c8078850f)))))) (q (q (q (q (q (w 0x944165856717ba 0x974143892d1056 0x31c275803703f2 0xf1c51040c785be) (w 0x38c07485a30172 0x24e429a826f0bda 0x198433186f5144e 0x99a12ec0030c06)) (q (w 0x67c12e820700ea 0x1f9c504890509a2 0x180c151890b164a 0xa0415d82bd0006) (w 0x8401b80c705be 0x31e06382bd11f2 0x97645586091151 0xaf415d85651429))) (q (q (w 0x170c32787a884cf 0x21e450f856710ae 0x1594455882d114a 0x31e06382670042) (w 0x267419088030171 0x247c2b3856505be 0xdc1de8003016e 0x15942268526816f)) (q (w 0x2bc4c88599066e 0x287c1de80b703ee 0x215a01bc037018e 0xb1c3d485c30ace) (w 0x285445588a5105a 0x159401080370452 0x285450582bb016f 0xdc00185650452)))) (q (q (q (w 0x20142be8796818f 0x207450582bb058e 0x31c0cf8817174a 0xc2b28021006e) (w 0x20341a184ce818f 0xc40b84bf0a72 0x87415d882e850f 0x58457b421d923e)) (q (w 0xc8615d8161933a 0x1f9c12885ed1361 0x141c2b3832103d2 0x1bd426882830a6a) (w 0xa0e30182010cc2 0xa0c43c8267016d 0x198437a8287043a 0x180c2b280c70402))) (q (q (w 0xdc10c82290af2 0x182445740b78042 0xaa44da40c79162 0x198437a856701ce) (w 0x8410c825d0fd6 0x2dc06380370522 0x104c41040378aca 0x1b6c05c82c101d2)) (q (w 0x1e743bd83990846 0x9dc2b38809109e 0x126c24b84770006 0x215205bc03713a2) (w 0x1e205bc0b70ace 0x8dc1cc82c11522 0x132c1da83bd059e 0x2dc4ba81f90ace))))) (q (q (q (q (w 0x159c35a40b7806e 0x13f44ec40b7816e 0xfe42b289eb0006 0xdc13580210582) (w 0x39e0a68536818f 0x1e20a6c1370375 0x13245a78b5508aa 0xdcc0fc897508da)) (q (w 0x11dc0a68af680f3 0x247c128870300f2 0xb0416782cd0592 0xde06380b7006e) (w 0x1e6458860b1159 0x9bc13681970461 0x180c23580b78606 0x154426440c78006))) (q (q (w 0x6ee2248bac829b 0x2341c080c70172 0x31e1b980031062 0x80637b81bb0b61) (w 0x80405c80e9016d 0x182c4f4878f106a 0xc30182e3018e 0x1bdc03885af0b62)) (q (w 0xdcc01b859718b6 0x14dc2bf808c816f 0xdc55440c786fe 0x80436f88308403) (w 0x24fc01b85af0042 0xe8403387f48403 0x180c100860b043e 0xd8c2b882570042)))) (q (q (q (w 0xdc2cb85af033e 0xd1c56480b68403 0xb7a05bc03700f2 0xdfc05b82bd1212) (w 0x86410f821b011a 0x198433786a70406 0x8430185970402 0xd8c2b8825718b6)) (q (w 0x2de01b85af033e 0x80615e82bb11fd 0x31c1a1859d00cd 0x1bd44c986ad08ee) (w 0x27bc3308667142e 0x180c10c82dd0406 0x1e462d85b10042 0xdc37b857104ae))) (q (q (w 0x876305887c8437 0x19e03c834300ce 0x19dc31481fb1061 0x1fd407386af0b02) (w 0x9cc1ca806706fe 0xb7c140890903ea 0x95c05b82010436 0x180c0cf83630ae2)) (q (w 0x1e437b85af0042 0x6a459740b7806e 0x168429c806704ae 0x16bc0fc8a1d0816) (w 0x25dc33086f500f2 0xc22480b90846 0x8430182070cc6 0x2dc26689ef1862))))))) (q (q (q (q (q (q (w 0x39e01b85b10dee 0xc23580e90665 0xa0407341fb8b5e 0x112405c81fb04de) (w 0x16bc2d88003099a 0x198c49c80370dee 0x2dc0108603040e 0x95c033837e81cf)) (q (w 0xe5437b85b10b1e 0x9bc14089ef11ca 0x1bdc2d785b10c06 0x26bc2748a8080cf) (w 0x1124510890f0992 0x19c07181fb0172 0x199c49c86ad01ce 0x180c05b82070cc6))) (q (q (w 0x1bdc2d880210006 0x116c4724067806e 0x16c437b80670546 0x4dc3514067806e) (w 0x311c309851c816f 0xb24166803701cf 0x16141c0421b80ce 0x1aac5e0820305f2)) (q (w 0x235c341819512c2 0x247c4ce823b055a 0x15c41288c4708c6 0xdc01080030c06) (w 0x19c16482cd0582 0x8ec0cf88d684bb 0x944231891f142a 0xb04001825d04cf)))) (q (q (q (w 0x97603382c9059a 0xb34160800304cd 0x2cba133c0670592 0xc344d789530bbe) (w 0x1394133852112b6 0xdc0fc821b04ba 0xd0c351421b80ce 0x1b542b8866d018e)) (q (w 0x1aac52d8207033e 0x2dc158868312c2 0x19ec06280b1096a 0xb3c10d89d70126) (w 0x8430180670582 0x1d43364067806e 0x275c4a983a90b6e 0xb3426484cb13fa))) (q (q (w 0x16c403389750c56 0x1b52063c03713ae 0xd0c336857109fa 0x31c23b86a30b6a) (w 0x19ec0498021018a 0xdc2d882cf0162 0x31e01b85b10582 0x112410dc06303e1)) (q (w 0x98c15d8b310bca 0xc48488ff058e 0x1b04399425d82ce 0xa044f785bd165e) (w 0xacc340893913f6 0xb0412884630476 0x4c4071825d0592 0x7e4001816702d2))))) (q (q (q (q (w 0x19c03680370042 0x83c2644021818e 0x270c1d689670b1e 0x1940a3420f8ae2) (w 0x165c50782bd044e 0xb34107825700ea 0x18840b386230546 0x31c033806d006e)) (q (w 0x39a010c021031e 0xb2437b8067859a 0x8601b80210dee 0xde3998a29142d) (w 0x31e11382c711fd 0x83e0c8818f11fd 0x976418860b1069 0xabc1eb81370439))) (q (q (w 0x9b40d7866f127e 0x1ba41968281147e 0x83c30184c9099a 0x2202133c5af0476) (w 0x186c129421d843a 0x67409d81390386 0x9c415782ad14be 0xb9c33b8629144e)) (q (w 0x12bc35f86b702f6 0x8ec3018391183e 0x6bc063822c8273 0x31e16f8623026e) (w 0x7e40638b391405 0x31e2d781390846 0x26f409b82cb035d 0x2424136866f127e)))) (q (q (q (w 0x180c11d80c70502 0x232063c1fb0b5e 0x31c10e408d8742 0x1c241978644818f) (w 0x1324266856d0dda 0x97209cc4490ad6 0x4e405c80c70402 0x762063c0210006)) (q (w 0x7e453e82c103b6 0x4e606387330042 0x26bc0068945037d 0xdc55580210272) (w 0x132209cc1f9018e 0x4e42aa8a7d0bfa 0x31c16680c70042 0x24bc14089ee8273))) (q (q (w 0x9440cf823b026e 0x21dc44982990582 0xbbc0c7881312ea 0x31c2b581390322) (w 0x842b180210006 0x4e62b18020818f 0x16c20dfc235055d 0x76e01080c70ac6)) (q (w 0x1b520fdc56b0041 0x2dc04981fb0bde 0xb3c05882c1018a 0xf62100c1db018e) (w 0x24bc341828112c2 0x5a4036823b137a 0x31405b820101c6 0x1b540cf86030582)))))) (q (q (q (q (q (w 0xb3c058809303f6 0x842b180c703b6 0x842b182b48127 0x8415181e28043) (w 0xb2407340218126 0xb3401081390dee 0x8609c80210dee 0x108c2248c1f0171)) (q (w 0x180c01089d28127 0x2bdc50980b88163 0x17fc4d785ab0892 0x1ecc0f983c112b6) (w 0x39c2ba89ef0e66 0x88c16e82150e06 0x8400d8003044a 0xb2416782cd0c06))) (q (q (w 0x25ec53e40b78162 0x25d426484cb0bba 0x4dc12389f2818b 0xb3c381847715ee) (w 0x15d44ce80b1123e 0xb2430180210036 0x31416f40b1859a 0x852058c0b70162)) (q (w 0x180c010801b0ad2 0x15a44eb40b18162 0x2c430180210036 0x2c41358066816f) (w 0x26da033c2c9016e 0x118a058c6030042 0xb24166800300ce 0xb24166825080cf)))) (q (q (q (w 0x16c2033c2c100ce 0x180c010801b0ad2 0x31622680b780ce 0x116c1308bb1025d) (w 0x88411186f711fe 0x6c15180c5044a 0x2dc03386030042 0x98c2f280b6818b)) (q (w 0x165c62d808c818f 0x8400d82250446 0x36a046c0670c06 0xb943f2863900e6) (w 0xdfc4bf84870d5e 0x1ce0b680670e3a 0x11a42058c030d7d 0x112405c84230b5e))) (q (q (w 0xc05b80670dee 0x1c409b80730826 0x112405c80e90846 0x16bc00180b70dee) (w 0x2d4046821d00ce 0x1b40478b0d04ae 0x93411185970432 0xaec12e82c7035e)) (q (w 0x88447f8909018e 0x180c010801b044a 0x86c0b3407180ce 0x31c224807100e7) (w 0x23fc48482c70576 0x89411086f713ba 0x180c010801b0006 0x1c606280b700ce))))) (q (q (q (q (w 0x8400d8003056d 0x108c2ea408d8c06 0x15cc1b1830104ce 0x16bc07181010172) (w 0xc140857504ae 0x62415e825d016e 0x2424046808b010e 0x8400d86f705be)) (q (w 0x2a206dc0670c06 0xd8c03c82670846 0x2e407485730ade 0x594068821d1442) (w 0x22c043818901b6 0x242415e825d011a 0x16bc2ba82df04ae 0x6c00186f713ba))) (q (q (w 0x2dc03386030042 0x6c2b48071018a 0x7aa038c6030042 0x7b448482df018e) (w 0x2c4033820f00e2 0xb1c15d807280f3 0x1e437b845b0006 0x2422039c067016e)) (q (w 0x19c05882df03da 0x824039408d80e2 0x83c1108071128a 0x2dc03c86f70892) (w 0x8400d808d044a 0x2fda010c0670c06 0x19e001880917fa 0x129a038c3a104f5)))) (q (q (q (w 0x6a456082f305ea 0x1c043988b1a80e7 0x1e60108545174e 0x20d2046c1730ee1) (w 0x2a601a8bb303aa 0x102a058c2230899 0x843a040b78846 0x31e0108a60818b)) (q (w 0x31e206dc9e306fd 0x1d5a073caf7044e 0x191c3e1412f80ea 0x121c3ef86308273) (w 0x31dc03682bf0e06 0x89c3f3891f133a 0x72c41141a981ce 0xb6407381a904a2))) (q (q (w 0x247c29f899d00ce 0x8411387e718ee 0x8ec0ff837680cf 0x39e01082d908ae) (w 0x6a631b8075133d 0x5a409880e301cd 0x12b20d7c06d02ce 0x1e5c40e880f091a)) (q (w 0x52a0eac8091032 0x1ddc3cc883102de 0x7544628821104e 0x7a42f284230a52) (w 0xb1c14f8003123a 0x8413182bb0592 0x2984211872a83ab 0x84246839d095a)))))))) (q (q (q (q (q (q (w 0x11dc4c1882483b7 0x20c40ed8827142e 0x181441088350f32 0x8409881f90006) (w 0x20743a2880c83b7 0x2e40ed80e70f2e 0x5a409880e303aa 0x644036821902ce)) (q (w 0x15143988263058e 0x1a3c31487410d96 0x8ac14f82bb0592 0x840fc80030c0a) (w 0x75647885e681cf 0xc3aa81af0ead 0x20240d7882083b7 0xaec00181db00ea))) (q (q (w 0x8426040e781ce 0x78e01084bc83b7 0x17620f5c0210bad 0x842e941f38042) (w 0x7fe010858a83f7 0x17e2100c0210b0d 0x842fa42098042 0x85601084ba841f)) (q (w 0x163210dc0210bed 0x84389421d8042 0x8b601087248443 0x1a3a123c0210a89) (w 0x8439642538042 0x976010873684af 0x1b92133c0210c0d 0x843a2426d8042)))) (q (q (q (w 0x6b601081ac84e7 0x1efa13bc0210e9d 0x8424f427b8042 0xa1e01085c88507) (w 0x196a148c0210fa5 0x845cc42a98042 0xabe0108396855b 0x20e2159c021174d)) (q (w 0x8442442b58042 0xc360108868856f 0x22fa190c0210b81 0x8425943338042) (w 0xd8e01088c4866f 0x6120a7c021029d 0x8446d41858042 0xe4601085c686ef))) (q (q (w 0x260a1cbc0210e01 0x8452243b58042 0xf6601088e887af 0x2a4a06ac02101a9) (w 0x8401c43f98042 0x115e01086568073 0x1aa0bec02102f9 0x840d5406b8042)) (q (w 0x11a6010896a8357 0x109a236c021150d 0x8416b44278042 0x9fe010827e85af) (w 0xba24fc02109fd 0x841a2402f8042 0xdb6010836c868b 0x13d2253c0210b25))))) (q (q (q (q (w 0x8402344af8042 0x10f6010843c808f 0x6d2259c0210b11 0x842ad41b58042) (w 0x24fc13988268043 0xb6c12e8993138e 0x223225dc88f10e6 0xa544a0425984b2)) (q (w 0x1a6406283a10d5a 0x24ac00886cd0f86 0x1b4043808f0302 0xc52081671632) (w 0xaba043c5690ade 0x268406244bd88fa 0x251a260c2db090e 0x42c09884c10582))) (q (q (w 0x1f0c2b786cd1366 0x50c52081450aea 0xad41584087810e 0xd8a15ac137090e) (w 0xe7406344cf8262 0x13d611d822c89d7 0x13f613384d1164d 0x13fe41782911059)) (q (w 0x1f12290ca5b04cd 0x8d61298629046a 0x149e4468ae10f5d 0x2012021c5090085) (w 0x14a6417882d18a2 0x20821e1c4370785 0x14de41888270296 0x10722a2c23b08d1)))) (q (q (q (w 0x10dc3aa455596ee 0x2a2c16184a70832 0x5bc11042c3901e 0x113c16187748ab7) (w 0x205a161c423088e 0x1b2c40c89f30ac6 0x4c440780c5095a 0x203421184771012)) (q (w 0x15fe328881c8afb 0x112424b85819036 0xbdc2be84771516 0x106c1fb88131516) (w 0x202420d82c316ee 0xed440642c396ee 0x4c454582c30172 0x48c16f42c388ee))) (q (q (w 0x20643ba87550456 0x884256816f02e2 0x182091c4231516 0x203c24b86db1522) (w 0x202416180c90246 0x18623b88130f2e 0x57c40085710209 0x2b642cd87f0820b)) (q (w 0x159c4068819072e 0x206c211847705f2 0x48e40a825714e6 0x20341da84210371) (w 0x2ddc09884771516 0x41640988bd020a 0xbdc4ad831108b9 0x18408283270246)))))) (q (q (q (q (q (w 0x20741fb88130262 0x2a2c23b881b0ca2 0x41609b83b480c3 0x8840b789210ee9) (w 0x194440e86db101e 0x11dc409881b00c2 0x1e5c54584030846 0x1dd42ad880e80c3)) (q (w 0x184091c4510892 0x1e5c545842308ee 0x108c23b812280c3 0x5bc46e41238f2e) (w 0x206c160857e8587 0x882091c4770246 0x1e5c188c4231776 0x2a2c18843279516))) (q (q (w 0x246a188c80f02de 0x1dd43aa8437160a 0x1e5c193816f02e2 0x5541438816864f) (w 0x20341ca89810f72 0x59c265892b00da 0xc9c407897d160a 0x1e5a091ca8b0246)) (q (w 0x48c03042879776 0x123c14689f080c3 0x194438a820f03f6 0x108c40387b713f2) (w 0x1c7c40d8a8b0f2e 0x83e40282770e62 0x206410783ed1039 0x2542208b4f0996)))) (q (q (q (w 0x18409184490896 0x1e5c18880619026 0xa362468650841f 0x2d3459a8b411031) (w 0x5c43aa82cd123a 0x20745dd81e3042a 0x206c13b86cf051a 0x203c107877508a2)) (q (w 0x108c091880500c2 0x2012030ca8b0f2e 0x48e40681050582 0x2e45458797050e) (w 0x2fd43ba420f80c2 0xbec404899b1582 0x8fc026861d0d36 0x120c15982b1131a))) (q (q (w 0x41409b8477090a 0x1edc40882c1100a 0x31436585eb100e 0x13605c82530c52) (w 0x2b043ba87c71011 0x204c3db881117ca 0x145402f4287803a 0x206c40c8377043e)) (q (w 0x202449388d50ace 0x1b41ca81151202 0x1dd407281690996 0x204c40387b71022) (w 0x38c12386330846 0x2e41438755003a 0x256436c847480bf 0x120c0df898d00be))))) (q (q (q (q (w 0x2014082813708ee 0x1c6400e804d0582 0x1af43658629183e 0x204c40680c504a6) (w 0x2e454587970846 0x136107880f00c2 0x31435e84231529 0x17e54580610172)) (q (w 0x203424381b30769 0x20743cb805f01c6 0x2a2c03080b9009a 0xda422d867080bf) (w 0x116451f8a9109f2 0xba2030c05f1026 0xd1431e846f0902 0x28c400e80bb01de))) (q (q (w 0x20441e88c1f0e32 0x2e408788070f6e 0x1af454883530896 0x95c38b80c50d96) (w 0x116451f82851012 0x27e40fd85130fe2 0x91c38f8061103a 0x1d6c40c84231516)) (q (w 0x116c40d881300be 0xdac0614061901a 0x28403440bb85ee 0x5740b181f5009e) (w 0x2404523880880d3 0x1a40988419131a 0x102c00e80e301ca 0xf4435e86cb0812)))) (q (q (q (w 0x11041fd80b9018a 0x1edc40882f107ca 0x20343ba8a8b0846 0x7602f84cb00c2) (w 0x1a660f897704ad 0x28607181070172 0x6b40638bc31029 0x6c10f833b0172)) (q (w 0x5a4045802b005a 0x20643ed8755072a 0x744b38809169e 0x203420c80a10996) (w 0x108c02f8a8b1026 0x18ac265801d0176 0x76030805f1026 0x22f424d8c310b01))) (w 0x2a2c409801d08ee 0x1554490401d80be 0x204c45e8403064a 0x2b81f2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,183),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(10,8296332496021207130562548075782162),(13,11677450286),(14,123709622239286),(16,4868332957025881613335841863295008),(18,14362001441),(21,66801084575022792263802934),(23,8634112118187878760498),(26,516155),(27,1139547610225057937),(28,106394769969700992501547040),(29,9298240005718076661856),(31,6493938540813246103686),(33,13208413754460539248678),(34,470970902420483849124629951613658542055430),(35,1382794583201389943367179211998806058018848802),(38,1139530014951440438),(41,792727552393306248),(47,119309226704950),(49,102265051635847),(50,792728652374745227),(51,623992509561148417973651103759),(52,409875950441316374),(53,614090802635468652944632037408),(55,100949475365900790123339790),(56,34155954825249060334985233),(57,1135030815048302737),(60,4612100399625046286362),(67,14429937839),(70,45944568216195854193926161),(73,103372345069028727178616854),(74,123709487775768),(75,100949475365906288218857486),(77,86321931640974),(78,24832032869),(79,1974318),(81,1121528263040417945),(82,14026924169),(84,138550948839487),(85,12550856851),(86,62871669594184056575180936),(87,8892267489019131265169),(88,136900942962833),(91,1540350375411466262),(92,14362787926),(95,2028471242300489109506482273075206),(96,111838108835818465202454612),(97,8117522241875204046988),(98,3506238),(99,508963937866727472),(103,827011653689239581708784320526),(105,9297807593624872656977),(106,481939041164967978),(107,1026944424595751069),(108,9187505493132288057501),(109,454633859402235799525011484646539853447182),(110,9150548933144977547322),(111,1026944424528289937),(115,9187406389748275994639),(123,118207567044691),(126,639039),(129,104576031414278396255363101),(130,3394610784961565253661),(133,102814740168732),(140,108202698242195238399959087),(141,9335079445721561817292),(142,75264487721597473333616847),(143,13892796561),(145,76471273119847124212039709),(148,68010047157495888950247560),(150,10201063448),(151,6862837357200896548879),(153,127008090284167),(156,62265066808017147323080719),(165,4169401058206027333664),(166,72543851184606650820051088),(167,4237634337359498115112781501210399971385606178),(168,1080966725309087856),(170,129205167112331),(171,1135020362305347662),(172,995414277253963912),(173,299615645461932311582196629529),(176,109415387544424806754304042),(188,24830951459),(190,34155954825249060804501518),(191,94018043199622),(192,12550848575),(193,124804368777350),(194,29319808829438023770046493),(195,14905419600110310195234),(196,95117554827398),(197,99515601338502),(201,194620672491619),(210,6789090952341408055430),(211,12618036865563303231567),(212,69520835506133846053937167),(213,59489078611643519304379446552884011050),(214,3800439155134609088574),(215,32439284391951),(216,6715407572583371096198),(218,4612231004014240030775),(219,136128068501605072126751663333406916403206),(220,1753174),(221,9187559536327413842064),(226,8486497688185728540878),(230,2170465435547780508135207559380998),(231,13355924648406880313355),(232,18777556488058128429460754557214982154),(233,9150593984536293769305),(234,108208048306936699987476518),(235,138553498763357),(236,129206643695786),(237,1585320401054597152),(238,1053937981860438154),(239,1053944578930204810),(240,846820506821127387566534443087),(241,1585320401323098144),(242,1414190210337841178),(244,16712007861),(245,1693419988130136120),(248,963870386017124486),(249,1693419987324829752),(253,1693419988130267224),(254,9150593984536695742522),(255,1657386792527724592),(256,1657386792527921232),(260,208915598770268),(261,138553297805468),(262,8855446057364291846193),(264,8855274878243026100282),(265,138553566240924),(266,1585320401323098192),(269,208915598835804),(270,1657386792259289136),(272,436899747295903776),(278,279253966913945622),(279,124523824041336581714018383),(280,2028404386284037923462673126735878),(282,481919248948961327),(283,1139543212178546903),(284,1085492869623087313),(288,59485062437019639940397353020015870024),(289,6862873421734660751393),(290,10268778631),(291,3383358),(292,100067639189650),(293,1116995522328051832),(295,9150287690828867944476),(296,102266662387770),(297,3539006),(298,6125881982250684735367682497757198),(299,3440702),(300,1117015860944019485),(301,968360241749172248),(302,3407934),(303,76171514195260714602135752),(307,3473470),(309,16980582641),(310,3948017612972844769342),(313,114860719424487787185266717),(314,9150292205975515480184),(315,3383355),(316,75264524637605818315497672),(317,436897547735777312),(318,111834493805477350249201714),(319,579423645831947342402778808346),(321,3394610777814538248221),(327,8486470661086043586694),(328,481941789675601958),(329,8855450581309045489808),(330,12322906976431257542670),(331,108203325476540737525571663),(332,1139534415615557660),(333,886440030163260555902298308687),(336,9187577554574280925337),(340,63778251751486),(342,13577312602188029493265),(343,436899746759032864),(346,940939013525403961419945697309),(347,58827831918639),(353,4612122915973915451417),(360,12618009843415447429145),(362,1035913683047768091),(363,58827831894042),(365,8389353535),(372,14794739153262386675778),(382,262473514573395310948597170186),(383,76473745668182069678473425),(386,14429692051),(388,247614002861602096447494873094),(389,118761685926041),(390,3579078221850168524829),(391,112443752373287389384835154),(397,8265109704713872482328),(398,136903694917813),(400,279249568330498086),(401,247614305056154502556540813318),(404,75264635318065312367788238),(405,968357492835819654),(406,138555176919241),(409,463901001410535438),(411,3948067150369521066031),(412,229252134264858),(413,14429577351),(416,76171182108771459246047288),(418,11419119015780872510427149576291800975199168512006),(421,136904567431383),(422,1116978477548396571),(423,121509860958346),(426,1630361895557636173),(428,1504253408134668358),(429,9335174029561080512725),(430,15200626076826045120544),(431,9298194954321929101383),(433,3959873562),(438,2028404387190879880142281521676302),(439,14363025559),(443,544992735422562360),(445,8633913996085943459883),(446,1504246261309063238),(447,1504246261309063182),(448,1504246261309030414),(449,1504245711217672206),(456,463901001343385614),(459,414381199000584218),(460,1139543212178546904),(473,1531967),(474,414381199336128538),(476,702628066148712473),(477,123709555286161),(481,8265109705263225643104),(482,12987016787981905813536),(486,1085492869623152793),(487,37783101309046415067308049),(489,2028466291749516073564784185065478),(491,747786514375157185341655736334),(492,3800425643785434152982),(493,972895731307430035),(499,4464548965584940433470),(502,9335079445721696100561),(508,32342566113845914806902846),(511,995412625906122888),(512,9150598488137800417432),(515,1013429227600052344),(517,1540279456911474710),(518,1540279456911376406),(519,1932092074401251350),(521,27808651554922486080708630),(524,819741454247182390),(527,118761685377159),(531,3569951698200114756318835157188630),(538,76473708734157127096631496),(539,14429593735),(542,3948013103325702045758),(543,118209245290641),(545,1121521666105204940),(546,118211795427475),(550,16711549081),(553,103367622153040725921095702),(555,63777177845810),(559,70728875868538639284846730),(560,15033671776),(561,100067639132214),(562,8855473062466562695215),(563,102265051529354),(564,481917599077490714),(565,8855256894083166822423),(566,4464634531777159290905),(567,1558296054712647754),(568,1558296054712647706),(569,1558296054712582170),(580,91280430010248384808935471),(581,100949253950924861789822993),(584,7600743172038122463310),(590,1139536064882999453),(591,264950301457015742814237351950),(593,138553499295900),(594,1053968769124950074),(595,3579064710501731868689),(596,563013731606028350),(597,100949106403997718168330257),(598,4169401060405654708286),(599,4464548962835691454496),(600,614090803336724210853124178064),(601,940945655644524570919362306096),(605,1135030263882711069),(606,4612122917624391122976),(607,1053968768856514614),(608,4612167953620597448730),(609,13892788359),(610,8892326057807338651848),(615,10402357303),(617,1917155),(618,1884387),(619,14564352151),(620,8264843986837359870045),(621,1932092624492707862),(628,16711983320),(629,4169432588351221252144),(631,76171477058551796005568664),(634,279255616248537110),(635,91277847448039477437923375),(636,1026944424058880157),(638,486447590540820522),(639,70730646787437730873163814),(640,14429659151),(641,136351522848888),(648,12550545547),(651,118211392782471),(652,14020088512500718198876),(653,13282196222757367775272),(654,123157383315552),(655,14430101639),(656,2973758),(657,109412398870107956376723535),(658,15369699448),(659,856729468851143229779579912251),(660,886435798775119776134115835951),(662,15100256345),(664,93696215411453014768295958),(667,594278926303777227467062198304),(674,481917599413035034),(676,12282208403),(677,7932780074412939157537),(678,277331515939597768003812868140),(679,14228807831),(680,8855432569109761081488),(681,118761685942470),(682,8154433776309922652310),(683,15101263965),(684,123708951314577),(686,1080994218401956012),(687,9150269686871960772624),(688,1135039063399309484),(699,111830250545357214578073655),(711,9187505493132019638479),(712,37783396411922196894187582),(714,8412728729038313152669),(723,7896134300738774040720),(729,37783101264010418793480221),(732,14020088508102268952667),(733,36574286124867380446691360),(735,1026922431410020487),(737,37782879876059936313393181),(738,118209513709706),(742,227808473500905415388657041433),(743,118761684885575),(744,10537345171),(749,13624287371),(753,12618117929805699014681),(761,12483674283),(765,8855378519866314449039),(768,13892968595),(770,12215238719),(778,14351864145614343323654),(779,12618117932005862875158),(780,199027308986435),(782,15089733908562725388294),(786,14832787602),(787,9187577558973267247304),(788,3547451),(789,15101296841),(790,14315123789751604543522),(795,8486322008206566809616),(797,11745280145),(800,138555109974133),(801,118209782194321),(802,1135044010866049236),(804,11745337483),(806,1080977166776877137),(808,68727597662270),(809,900817241850847366),(810,837755300987248698),(812,4612194984014522073136),(815,136351657099416),(818,15436324966),(821,109412398870107956041179215),(827,3547447),(828,14020088508102268903453),(830,10335953035),(831,100953940049993599566864398),(835,14564352146),(838,68915413320605305875996705),(840,8892019777293851410572),(841,14942313105852063088706),(842,702645114417979425),(843,1035908187906162790),(844,1080944184179867760),(845,15052993570294320398402),(847,1135043457620213877),(848,702641815480746012),(853,3481935),(854,3514703),(856,3187027),(857,1116972981198831736),(862,3514711),(864,1026944424327389329),(866,16913440989),(869,3514715),(870,1053922586415644778),(872,139102046748750),(875,8855274904080005603375),(877,9335079445721964552407),(880,119311374639250),(881,100949253977952506867752974),(883,1121520016770629777),(886,1035949424760234190),(887,4612122917624927993888),(889,8855473083357954695207),(890,3416427),(897,98967590502428),(900,8486497688185728516296),(904,12987070831177165439005),(906,563016479780880440),(907,3449203),(908,1540281106246066246),(913,136905574064281),(919,1414180314733232157),(921,1139547610225058000),(922,9150548930945954291766),(925,1013428126947156118),(929,111834272426525270594928690),(933,7896026202252887867535),(937,1053968771675086944),(940,1080987069696835665),(941,1085492869622636697),(958,12987070831177367224352),(969,8633918497494601515146),(975,1044962122310926407),(993,927821796849270862),(994,1414189110826254383),(997,12765561280206010277917),(999,4612194984016132833342),(1003,5608458770086332391440),(1009,221199),(1011,138550546104444),(1015,12987016787981905428497),(1019,563016481123303486),(1022,37783101309046415067316241),(1023,12618036867212570648598),(1025,136904298914000),(1056,1396148323836420134),(1062,12987016787981637378080),(1117,12322934001327489499206),(1123,4464621029226359275576),(1124,76171477301707687070253112),(1125,93694961032856553415557145),(1127,62871522002217068389302406),(1128,12618608822715979259926),(1129,13577312604388730871887),(1130,1139547610225057999),(1132,118207634554904),(1135,2535600817311215543840439949131810),(1137,12618608887587232473110),(1143,8855446079355061403737),(1145,118211594494102),(1146,1121520016770597048),(1147,1026937277300465809),(1149,309519165923712734181814820878),(1150,1080949679992873053),(1152,16617195862012337906097615151594356742),(1153,10268819591),(1159,118211527385238),(1161,1139536065151049873),(1165,14429667481),(1166,14429659278),(1167,128654941454442),(1169,13892968602),(1170,6937178363375470057013415110172694),(1172,7674746338161263214731),(1173,14429937811),(1176,3514721),(1177,125909182128248),(1178,132506252411081),(1179,616566683526024983688425119951),(1180,3449143),(1181,231453774987314),(1183,3416379),(1184,80273610948698),(1186,125356406571179),(1187,1134987379708313724),(1188,1008886590141939808),(1189,837749804301860922),(1190,837755852756664378),(1191,12349464721),(1192,1135009373028253852),(1193,123709823754385),(1194,1139536065151566031),(1195,563013732679901246),(1196,1139536065151492249),(1197,1139536065151606984),(1199,10537320595),(1201,13892042798),(1202,11437814525719537303574),(1203,1026944424327389391),(1204,563012083009683518),(1207,7822338331537795268742),(1209,594278926599015239825683587153),(1210,16980418780),(1211,3449175),(1214,1761415),(1216,819735405792378934),(1220,3547439),(1221,118761685434515),(1222,1558295504688332826),(1224,114360820310152),(1225,3416445),(1226,1080966172666945587),(1227,8264843959346414444571),(1228,13893066891),(1230,113261778665550),(1231,8486430115490425069607),(1233,117659825176662),(1234,14315123807345938333762),(1236,11745312907),(1237,10336018579),(1238,12550611091),(1239,15101264077),(1241,102814740168794),(1244,1117016417008984216),(1246,172627285434394),(1248,3383631),(1250,12322888959833724805134),(1251,3416411),(1253,139103322112205),(1254,1558366973212639306),(1263,139103322177693),(1264,126450683011155),(1266,13208413754460270542886),(1267,1008919573410086987),(1268,12322933991431280402446),(1271,16711983288),(1273,12765628834750780792858),(1274,138554573168849),(1275,2028466290842674116885172300431366),(1277,1396148323836420118),(1279,16980418618),(1284,98967590404112),(1285,1035927975893524519),(1286,1026944424528707788),(1287,1121521666641600657),(1288,1135009373095297180),(1290,126455918198886),(1291,1121521666642116753),(1293,3121529),(1295,1482928),(1296,1121520016703504534),(1297,9150620988537844391975),(1298,1666385741552508947),(1299,3416435),(1301,91277847263391892178780174),(1302,55617118538808251510825103),(1303,1139536065151565969),(1304,1666400589724663858),(1305,13651153631024446398519),(1307,12549873719),(1308,69518621698681120282239015),(1309,1711436585662947419),(1311,1026944424931295389),(1312,14429839495),(1313,13208332681418425950255),(1315,13892763783),(1316,1558296054712688666),(1319,13356005721448725102666),(1321,9187564041576979865757),(1322,1666385743700254775),(1323,11476877451),(1324,131953744543791),(1325,3481963),(1329,2089335797133173826439968242941962),(1334,8486470663288824971407),(1335,8486470663288824971398),(1336,13577366650333239574576),(1337,3449191),(1338,8634112112688173015079),(1339,123709555384531),(1340,12322906976431257542726),(1341,1026944424662982860),(1345,12765583798203610259485),(1346,11745239063),(1348,109412398870107956040917039),(1349,12214329398),(1350,136903694680169),(1351,123314123386405015691821122),(1358,126456119541907),(1359,1507377),(1367,13892763793),(1373,9335151511563212128460),(1383,8486475169637500305608),(1389,12550643854),(1391,75264118786712700272099528),(1392,12765583798204147130397),(1398,100949475365906288218857546),(1399,1040450275608510671),(1401,1228939),(1403,12081004634),(1405,131957033582792),(1408,15302107275),(1412,12215099446),(1413,203426093613138),(1416,118207567044679),(1420,11745312913),(1426,12550848566),(1428,106390084321065885076029457),(1429,10537279627),(1430,15200662114420969373776),(1431,131953744789648),(1433,221207),(1436,136903694680181),(1437,66498447057536491931697290),(1438,842273197286178962),(1439,11585037213481465929757),(1440,16174743697),(1446,101716369547318),(1447,1085492869623152852),(1448,123709555335313),(1450,1085492869623152855),(1451,14430118089),(1452,15975159617400802197518),(1453,1261583),(1456,8265109701964690702432),(1457,98416425255046),(1458,136905572950073),(1461,15369437304),(1462,118207634554970),(1464,1026944424595398801),(1465,29922832695026112912244742),(1467,14832787611),(1470,963870386017198219),(1472,13355929156955920621615),(1473,8486511180284925698087),(1474,1026944424595808413),(1480,13893197963),(1481,10537255051),(1485,12550643862),(1493,837769598330044479),(1496,11745304711),(1500,138548934877277),(1510,1008891537675518010),(1511,810742501329756218),(1517,9150287705671201398812),(1518,1121528813669064924),(1519,8855364996965891448886),(1520,1121521663957368967),(1521,1134986279055695888),(1523,8264979100320718872634),(1527,53199082445646305766228104),(1534,819754100107386934),(1535,9150422813659485626426),(1540,8412728728488557338831),(1542,1080981022584717456),(1546,8634085150470546735193),(1548,16443400338),(1550,1711436585461702748),(1551,1540281106246066198),(1552,10268844167),(1560,1121521666642018461),(1562,1134986277444886544),(1564,648550783880749072),(1566,8633724794875492786192),(1567,1121528813870317752),(1569,13208332681419566997542),(1571,131953476337776),(1572,13651032017342168522807),(1573,1135035756072149085),(1574,122407096840672632358789126),(1576,13208350699117684908079),(1577,1053910490579599466),(1580,94909827478753528008081455),(1587,9150422813660022513722),(1590,6641602571443454615585),(1595,98967925956720),(1597,7600761203479598972961),(1599,9297843639464321851425),(1600,8855139800492855271457),(1604,927838841628008529),(1610,1040450275608486038),(1612,1008908581582118970),(1613,16107413616),(1614,15704760426),(1615,837755303000948879),(1617,13892821131),(1618,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521361 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc1ff80a51239 0xd9c40980f90056 0x1e5c0b7880e80c3 0x22e409849d12b6) (w 0x5bc050c2cf0f2d 0x1d5402683ba8177 0x203c24d879702da 0x22e3ba808b0176)) (q (w 0x2d3416f82c917f9 0x2a2c09140bb859a 0x2832077c0b908ee 0x1840b8880f092e) (w 0x204c07780bb0eaa 0x28ba030c0a10116 0x1e5c0b7880f009a 0xb3c05d87751026))) (q (q (w 0x203c02684c88117 0x1d54167879702e2 0x2012026c0610116 0x91c3988b2504e6) (w 0x94c31480c50d96 0x2034545804d103a 0x1b3c10a40618f2e 0xb7c09280b28117)) (q (w 0xf405289028167 0xa8c26681590662 0x2044c0403d88b6 0x2c2403040a580f6) (w 0x2ee19680d680c3 0x35e05c873500d1 0x3be409801d16e1 0x283208acc090991)))) (q (q (q (w 0x45451f8499075a 0x106408380d6822b 0x1b40b4816701c6 0xd1206bc80d1516) (w 0x5f41e9840b01ca 0x204405c87350606 0x1af43ba88070f6e 0x314356838106fe)) (q (w 0x3bc3aa8b571516 0x20744068319072a 0x125411c881913be 0x132451f83ad1012) (w 0x35e06b84cd1026 0x2ec4324809b1301 0x26e03680750fd2 0xed451880bd0689))) (q (q (w 0xe040be830307a2 0xac05c809b06fe 0x95c06b86ad0e2e 0x203440c8809018a) (w 0xe5411c8319075a 0x207423b8a3f092a 0x20444ef84c9099a 0x2a2c40988070f6e)) (q (w 0x7440d80ef0eaa 0x744ef80ba8057 0xae409802b1862 0x26e618858f1709) (w 0x2ee4138c99055d 0xcca05ec3950429 0x13dc44340d780da 0x3be293887e81cb))))) (q (q (q (q (w 0xabc25782590f5d 0x4964cb88728247 0x20920acc3a30429 0x57611680690476) (w 0x1a20b1c243104d 0x4045b041b3822e 0x20c5be80ac837f 0x2ccc03440ad8c76)) (q (w 0x2b40128605076a 0x1b0419a842314f6 0xb3c23b895b145e 0x83e24b84930006) (w 0x3a42e681170825 0x4dc1b14117826e 0x6443d382c104a2 0xb34001804d059e))) (q (q (w 0x3a40ae420f841e 0x94160828b0c0a 0x108c53d887f015a 0x28bc3608037066a) (w 0x83c43b877f12b6 0x124c001804d059e 0x5b43bf40ad892e 0x1d5a0aec75d0f42)) (q (w 0x13401282c1022e 0x283208bc16d0006 0x256c08b820f96ae 0x125c23b816d0ec2) (w 0x83a08bc2cf02ba 0xa6416787a7092e 0x6cc116420f822e 0x1e6401a823b01d2)))) (q (q (q (w 0x45c10780250582 0x2b40ae8003009a 0x4143bb404d859e 0x2543b680250582) (w 0x2b40ae804d025a 0x592026c2cf08ee 0xb2463640ad899e 0x147208bc2cf059a)) (q (w 0x45c096c2cd0592 0x5c4381404d809a 0x5c43ab41179412 0x112c18541b38f32) (w 0x90e2698504841f 0x1bbc40e82cf00bd 0x203400e880f1516 0x1e8a00ec0610846))) (q (q (w 0x141c27542598976 0x86411581e91902 0xa2c38a41e9943e 0x3a4034888110fe) (w 0xa1e38b8256850b 0x61641881850f59 0x2f9c23f83390f2d 0x14da146c25d076a)) (q (w 0x1d7a14cc827194a 0xf4416842b18fae 0xb4620780c48567 0x292217dc26312a1) (w 0xecc5d54311890e 0x21da193c18f0322 0xb3c25042db85b6 0xcd629f84fc8663)))))) (q (q (q (q (q (w 0x191216dc2db0fcd 0xbd4179889f080e 0x11f443b434589ca 0x25d425a833086cf) (w 0x31b2198c2f305ea 0xdae0c78191057e 0x30844d6851112dd 0xdfe17a82f305de)) (q (w 0x884211843b0a49 0x11f41bf878506d6 0x6440c783310fce 0x15b428c889686d7) (w 0x108c42a84e9113e 0xcc43f38221078a 0x1cc43678191031e 0xafc08b43a3848e))) (q (q (w 0x1f9c23e83a306d6 0x45e0c8818f0662 0x21da1b5c2a313dd 0xb6a08bc89b022e) (w 0x45c0c8818f0662 0x1f9c23e8968822f 0x45c5d5889b0662 0x21dc0c88003031e)) (q (w 0x1f9c1b384ac85b7 0x6440c78bab1136 0x108c08b80030662 0x15b442a436789d2) (w 0xb6e16d889706ce 0x20ac13b87311475 0x21dc08b82db0c82 0x6440c783310fce)))) (q (q (q (w 0x13441e382a8822f 0x1c5421181d3159e 0x1f9c25a82ef0b5a 0x28542b188970662) (w 0x6440c781170aca 0x86419942db8b96 0xefc03a859906cf 0x139417982ef0ec2)) (q (w 0x12d4001881309ce 0x6440c78565142a 0x45c1b985690ff2 0x227c14082da8747) (w 0x1fe416c836b1682 0x204c08b83730ad2 0x20aa1b5c3a30006 0xb0c42087a7057e))) (q (q (w 0xa0415284e90846 0x1f9c1298677033e 0x63c2b28a150662 0x15a43fc82d90322) (w 0x1e140018813022e 0xa2c16d42c386d6 0xdac3c282c316d6 0xdcc2b487f905b2)) (q (w 0xb0e08b80031026 0xb0c42a8567022d 0x204c2678922822f 0xb0e00182c11056) (w 0x72c0d783911429 0x225c161801b0ae2 0x644160856d1056 0xc1938813031e))))) (q (q (q (q (w 0xa0446587848587 0xd145b589331346 0x67c2b688970086 0x95c50a867714e6) (w 0x63c0c8857104a6 0x226c00183271026 0xb0c08b88850ace 0xb0e001832712c6)) (q (w 0x9bc1a580e91345 0x63c0c88281054a 0x45c44283271026 0xcca16dc7850006) (w 0x14244f280c706f2 0x29cc0cf8b6b153e 0x215400d881304ae 0xcc600183270586))) (q (q (w 0x46417c873b10cd 0x24cc071850913ca 0xcc414082db04de 0x94c12b867714e6) (w 0x204c0cf82c310aa 0x45c44283270036 0x1a7c23643318006 0x108c22582c10f0a)) (q (w 0xbe40e585531056 0x1344148886702c2 0x6442b18897066e 0x1bd40cf82f5031e) (w 0x204c198889b04ba 0x45c44283270036 0x172c16188550006 0x2dac49982da82c3)))) (q (q (q (w 0x67c129867702c2 0x2214193801b1026 0x10320b0c003022e 0x108c07481950f3e) (w 0x13a43c282db1346 0x227c5b589330696 0x13940c784e30322 0x45c44280031026)) (q (w 0xcc64fd89fe85b7 0x204c0c781910d3e 0xc19382530cee 0xadc5e7896e868b) (w 0x38c134816515e6 0xbcc0c782ef0322 0x9a6001881305ea 0xd144ab83311145))) (q (q (w 0x178c433831304d2 0x172c40987850516 0x19dc12b897705b6 0xbe4001832704a6) (w 0x138c27281950a0a 0x1f9c1e7876084d3 0x63c0c882c106fe 0xb0c42a8003064e)) (q (w 0xade11d82b68627 0xcc600188131056 0x2cbc16f80670409 0xc4c1528269153e) (w 0xb6c2e583310582 0x95c4c4867712ee 0xc9c00d819104a6 0x225c2b2889b0586))))))) (q (q (q (q (q (q (w 0xc0b088930ad6 0x77a0b0c57300cf 0x88c10b8bef057e 0x2cb20efc067031e) (w 0x27a426689c10846 0x77c3b083c10742 0x14019802d004e 0xbcc17782f9062a)) (q (w 0x227c28485790a56 0x285408b88850696 0x63c161885502c2 0x91c59640278322) (w 0xf041d084cd0846 0xc9c17982ef0ec2 0x22141a5889f0006 0x15e41618855022e))) (q (q (w 0x1f402981b0805b 0x3cc07d812112de 0x253c11182a50e76 0xbbc2848027005a) (w 0x19c00182f505e6 0x45c442834b113e 0x6440c78161142a 0xb62b48066804f)) (q (w 0x9e01680271135 0x19c013856f112d 0x59c267882a804f 0x19c0018813010e) (w 0x1032013c02700da 0x28242668423150a 0x19c016889b00de 0xe54180825712ee)))) (q (q (q (w 0x268c0b08a15138a 0x1aac42a8191031e 0x45c442832704ce 0xce16180270006) (w 0x1334071842307b1 0xbcc17783c102d2 0xc08b8885064e 0x9c4d182c310aa)) (q (w 0x6440c78161142a 0xb6019806d005a 0x18ec07187ff10ed 0x95c4bb89a310aa) (w 0xc19382c3004e 0x6440c78161142a 0x244c013c067005a 0x1fc47b8392805b))) (q (q (w 0x10541b74033804e 0x2cf422f879280a7 0xbc41f88b3a80cf 0x95c11d893a80df) (w 0x1b3434b894b09a2 0x131a03fc98100fb 0xfbc53b40f38c4a 0x133207dc02712ce)) (q (w 0x3ca08bc0cd0dc2 0x45c07d80cd0822 0x4241b740f381f6 0x4261f9862681f7) (w 0x20ca08bc2f107b9 0x11fc3f740ef81de 0x20643aa880d0f2e 0x2e441a84121901e))))) (q (q (q (q (w 0x5862b6854f05e2 0x3f41578b9303ad 0x203a0c7c08906e6 0xec0ff8a9f12ca) (w 0x1c140c78b831116 0x6c12b82471272 0x251a0c7c37301fa 0x63c0df8b6d097a)) (q (w 0x3cc071837301fa 0x15c41f181070aea 0x159c2b68abb01f6 0xf841f882f11832) (w 0x19c03f418f819a 0xe541c9815f0112 0x3f42b8856d031e 0x15d407d83c706e6))) (q (q (w 0xf8c083816100a6 0xfd40374053819a 0x57c2a5868d07be 0x3cc4a48053010a) (w 0x9c066818b0312 0x6fc467854a80cf 0xd9408b80f9020e 0x59c02d835105d6)) (q (w 0x14c07980cd071e 0xbb41ee405b8ada 0x33420a8031062e 0x22401480668063) (w 0x15c402d80310726 0xebc08488f68063 0x1224213405b804e 0x220c4448887179a)))) (q (q (q (w 0x94c4c48131107a 0xd041f88aba80cf 0xfcc077843b0772 0x1b2c1e381470066) (w 0x42c1b980fd018a 0xeac02d831b02de 0xdcc07e80670d2a 0x33407180f9020e)) (q (w 0x15c407d806101e6 0x15d400d85670ada 0xe1c1c2837301fa 0x14c018838b02ce) (w 0x50403e403389ae 0xf8c0838033027e 0x15b4018838b02ce 0x3ec02980610ae2))) (q (q (w 0xdcc07e83c7019a 0xce0cf82908063 0x14e4c086970d9a 0x37a02dc0271601) (w 0x6a45ac4067804e 0xbda037c32104a6 0x9c4ac407d804e 0x226013895480ff)) (q (w 0x259a066c02712b5 0x9c53d40df804e 0x3ce013823881df 0x32007c027001d) (w 0x9c004400d804e 0x3ee01384428013 0x2d3a084c02716a9 0x9c21a4117804e)))))) (q (q (q (q (q (w 0x63e01382fe82c3 0x1b020c8c0270e65 0x9c5f041a9804e 0x36601380d883bf) (w 0x251210bc0271861 0x9c1f64239804e 0xb0e01386da84d3 0x46a16dc0270b29)) (q (w 0x9c51f411b804e 0xbbe0138a2e85db 0x1d6a179c0270731 0x9c50642f5804e) (w 0xbfe01388d485ef 0x283a189c0270b7d 0x9c27c4315804e 0xc9e0138a16862f))) (q (q (w 0xf32198c02717b9 0x9c11b4345804e 0xde0138036846f 0x294a1a5c027126d) (w 0x9c08a4351804e 0x9e013809a822b 0xbc417582ed022d 0x45e07485308137)) (q (w 0x6a16bc13105ad 0x203c01a8889056e 0xade41385690006 0x20c067c9e7019d) (w 0x222406286ad00da 0xbae4288827006a 0x5a4178c0e313f5 0x24e44138003101e)))) (q (q (q (w 0xd96413803504ae 0x21cc0eb857504fd 0xc0c082c10282 0x23c175427f8262) (w 0x9fc15b83651116 0xadc175888a811f 0x33a13fc08f1246 0x15a4062888b0d5a)) (q (w 0x1b4041827f0302 0x248c42880031112 0xd427a40cf811e 0x23c067816684ff) (w 0xb7c10c84b2811f 0x60441340cf8502 0x15d43ac42eb806a 0xb7c10c82230cb2))) (q (q (w 0x223c2b4888b05d6 0x22240478281025a 0x3b4206408f8006 0xe5c23983d306ea) (w 0x1b2c35e84b70736 0x36c1c042eb818a 0xd962908a4e81b7 0xdae57780311929)) (q (w 0xa1c17282e714a9 0x207a01ac035050f 0xb64019436f850e 0x158c42285690fda) (w 0xce17085651086 0xdd617382e11485 0x21141ba856b1085 0x1aa437a8a73149e))))) (q (q (q (q (w 0x211c17382e30d4e 0xd9442243758066 0xb6417382e30ada 0x20ea1b2c033108e) (w 0x132c0988477072e 0x1b441e839502ce 0x20dc1c188bb06fa 0xb8c170837506ca)) (q (w 0xcc42382d905ca 0xd94160884a86cb 0xb6414343658fda 0xa1e1b2881f0fda) (w 0x211430c81d101a9 0x16a428682330ada 0x29cc38b8a5b09e6 0xb84153825704ce))) (q (q (w 0x441f82e705c6 0x211c14381f905ca 0xdbc1b980fd0066 0x6421837301fa) (w 0x186201ac035103d 0x13cc1be857b0ade 0x99c53986ab14b6 0xb9c17182e104ae)) (q (w 0xcc4238843050e 0xd451b8001106e 0x201a000c2870ae6 0x2d92000c0010006) (w 0x115c11680690b56 0x41c08089468067 0xc1421b8274806b 0x7460f6823881fb)))) (q (q (q (w 0x1bbc11080d31169 0x34e12386cf03b6 0xe447783a70561 0x34e12386cf01a6) (w 0x193213ac95301dd 0xa1e110827b08fe 0xb3400182c91755 0xc0c080030152)) (q (w 0x60628481f28153 0x5d40bd8c430fa9 0x7ce05480c482f7 0x91a158c0a904a5) (w 0x2a413d42d98152 0x8b6054822c84f7 0x129a12ec0a904b9 0xb863c5888b11de))) (q (q (w 0x2a406286ad01b5 0x886054822085c7 0x20c2172c0a90769 0x26ac0038151099e) (w 0x78a173c0031032 0x820f1c8fd1902 0x222c47781850156 0x5b443e886d07a2)) (q (w 0x1eb4173878b0ece 0x1af405b84c88043 0x27ec2e6867508ee 0x155c23840ab87a2) (w 0x1a1435e86cb0126 0x2ac14588b3137a 0x2ae1e88819026e 0x8ec182872f0f59)))))))) (q (q (q (q (q (q (q (w 0x21f440c82530c52 0x15c454e40b78152 0x8205bc0b70c02 0x1eb42358aaf0156) (w 0xc43e80b710da 0x864af82e70f16 0x94c33b89fb1031 0x5cc06940ab8152)) (q (w 0xb3c45980271116 0x47c3b380ab0516 0x404436887d0f16 0x38c06480ff1032) (w 0x2ae05482e70042 0x2de44588ef03c5 0x1804036836d0035 0x2ac3d6813708ce))) (q (q (w 0x38c15388990016 0x21f401080ff1032 0x2492010c0a90002 0x21b423580c50d7a) (w 0x22ca055c0a904ca 0x1e2c05583150c2e 0x11ac43e80c50d7a 0x994173830510da)) (q (w 0x2a417040ab8152 0x2a4034887c81a7 0xb8c1ca821681ff 0x3fc21984291166) (w 0x1d9c069816700da 0xc14436846b0156 0x1e2c44c87dd016a 0x8442d887d05ce)))) (q (q (q (w 0x2062055c265027a 0x2b82055c0ab0a92 0x222c05b81e301ee 0x232205bc7ad10fa) (w 0xa2c1ca84cb092e 0x3bc17c88b30702 0x106c2108a210846 0x34403680a910b6)) (q (w 0x314356816508ce 0xb9c3c5800b0202 0x20640558021054e 0xb8a069c0a90006) (w 0x108c21484cd072a 0x11ac233806d01fe 0x2d400580d310da 0xb9c3c588990fba))) (q (q (w 0x2ac010885b054e 0xa1a005c00310fa 0x34e054888b11de 0x31436786cb016d) (w 0x34c08080a9048e 0x1eb4005888b1902 0x2e17380210156 0x86005892b1061)) (q (w 0x23bc001846b00d1 0xb9c43e802110da 0x67c08b40218152 0x7c10340ab8152) (w 0x1a6c17e861d0a5e 0x82400080a906ae 0xe542fd80db0036 0xb4423784cd135e))))) (q (q (q (q (w 0x108c2148431026a 0x1b2c60f831107a2 0x1cc44c486ad0d7a 0x121c1238253018a) (w 0x24ac07188b510da 0x594160821300da 0x22643ee80b502ce 0x50c173878b10fa)) (q (w 0x1eb4010800b1062 0x36c42d401f8152 0x1334264839501b2 0x185c21184291166) (w 0x22643ee80b500d2 0x38c173878b10fa 0x4044368adb00da 0x31435e86ad1736))) (q (q (w 0x2c4188021003e 0x272c17b400b8152 0x860548204803f 0x81a05bc0a90405) (w 0x2a413740c58152 0x366054827081a7 0x1c5206dc0010399 0x2a437740f78152)) (q (w 0x4d605484ac81ff 0x99a09ec0a904ad 0x2a413641858152 0x78e00082e8839b) (w 0x2692101c0010d25 0x434d42058002 0x91e0008614840f 0x6b200ac0010029)))) (q (q (q (w 0x2a400d41ad8152 0x94e00088de8037 0x1f3a12bc00114c5 0x2a414842658152) (w 0x9b605482a884cf 0x1532137c0a9055d 0x2a432842718002 0xa4605487fc850f)) (q (w 0xc82118c0010461 0x2a425442a98152 0xb860008c4c855f 0x231a171c0a90681) (w 0x40a742e78152 0xba60548376829f 0xe5a0a5c0a90295 0x2a41f342f78152))) (q (q (w 0x95605482548643 0xf621a0c0a90fed 0x454743578152 0x35605480d486cb) (w 0x5f21b7c0a907f1 0x2a4035417d8152 0xdd6054846c80d7 0xba1bbc0a9093d)) (q (w 0x2a42c8402f8152 0x31e05480c686ff 0xdb2127c0a9049d 0x129a1b6c0010152) (w 0x2a42d943858152 0x1e60548078870f 0x11a0dac0a90369 0x10f2000c0010152)))))) (q (q (q (q (q (w 0x2a402940478152 0x48e054812280a7 0x7a2037c0a900dd 0x2a414c41e98152) (w 0xcd605483348533 0xb42146c0a90519 0x2a403442d18152 0xe2e054853680d3)) (q (w 0x4121c7c0a90979 0x2a44b441058152 0xe4e05484fc8723 0x13fa1cbc0a91455) (w 0x2a411a43998152 0xa160548284846b 0x45a05dc0a90175 0x2a417541178152))) (q (q (w 0xce054803285d7 0x7c2054c10702c9 0xec41a541f18006 0xd461a883308697) (w 0x11a21d1c00309dd 0xd641b243ab847e 0x3ae0758405002a 0x150428d82030de1)) (q (w 0x6f610e81ff037a 0x8b40f9859f09b5 0x7fe14580e906ea 0x73a101c6bd03e5) (w 0x79410441cf868e 0x1d8c0b9878683cb 0x236046801086cb 0xeb642e828b0ef5)))) (q (q (q (w 0x28221d7c22b0cbd 0xe4a1d8c2cb058e 0x10944fb43b38002 0xee64ca8818876b) (w 0xa1a1dfc5730035 0x11f44a043cd88fa 0x30d45958437128e 0x10ec1ba43cf860a)) (q (w 0xdd21e9c76917c6 0x251c21d83758b5a 0xf4c21b8b2b01fa 0xc0308305059e) (w 0x38c05640fd82e6 0xb043cc89fb015b 0x3dc15887b10cee 0x3f45ed87af0516))) (q (q (w 0x3f6001806102de 0x291a1e9c28b04fd 0x3621ecc0110a96 0x44611d88410222) (w 0x59a1eec94f0035 0xf621efc085099e 0xf6634a83051946 0x59c085894d0f31)) (q (w 0xf64042843707be 0x5bc0b9800300c2 0xaf415d8c6c810b 0xafc12843d98f32) (w 0x5bc1ec82c70596 0x23ec2b586cc87b3 0x31dc199839d0cca 0x6c1638b2b0432))))) (q (q (q (q (w 0x65c0f3823087c3 0x82406980b7033a 0x262433b813b0556 0xac4116836d0e62) (w 0xa0413f413b85b2 0xb3c4a383e105be 0x59c58c80e300da 0x10dc1828b2b02ca)) (q (w 0xc1b1806083cf 0xb2c4ce81e70262 0x2140018061058e 0x2f44c8423187b2) (w 0x40409d832b0226 0x1b404186a10036 0x1943d881d70502 0x89c16682df007e))) (q (q (w 0x7a4367870303ea 0x12d4001806105b2 0x31ec07e83d9086e 0x5bc3d087a5010a) (w 0x2e4c2a5403f8462 0xec434a408582d2 0x1a5201fc173007e 0x23205ec4b50636)) (q (w 0x214182833b00b6 0xfe01f80bd04b6 0xf0a042c0950f01 0xfc230408d860a) (w 0x2f3433e8948812b 0x2f621b82a71256 0x184413812506c5 0x5b43af80bd0006)))) (q (q (q (w 0xfc04280950f46 0xbbc1618274812b 0x91c270862c81fb 0x8ec0e181c90b4a) (w 0xdd441a411382ee 0x2dcc08941259066 0x65c09281c30392 0x1c5c05b8021033a)) (q (w 0x4f412684231312 0x29c00784cd0562 0x3f41d18219044e 0x57c05a80d11442) (w 0x19c233814700da 0xfc042800300c2 0x112447a40b7812a 0xa2c16f86b3014e))) (q (q (w 0x252c11d822d0502 0x5940b380e30202 0x2140018061016e 0x29e21b8095007e) (w 0x5fc15c85c502c9 0x2b7a05bc4371256 0x1acc36683c70ad6 0x121c14384c105ee)) (q (w 0x251c03982130f86 0x4c449589410582 0x10dc05b810b0282 0x112039c095014e) (w 0xe04092883300ee 0x1bb427d82f90bc2 0x3074417853b082e 0x1eec39886ad0d96))))))) (q (q (q (q (q (q (w 0x20d441288211052 0xd8c16c81f31062 0x132423b8b7707fa 0xedc4fa81a901de) (w 0x84c4948395077a 0x4c40a2805900a2 0x2cac33e80fd0ab2 0xc03080730bb6)) (q (w 0x11604a803f010a 0x1663ab816d0f31 0x184098813f06c6 0x11401f80850006) (w 0x16461c836280e7 0xc030814902da 0x1de022803f010a 0x11243d48c3f165d))) (q (q (w 0xa2c08887af033e 0xac411686770502 0x1840fc80590476 0xb6c06140a78006) (w 0x2d5c17640b78882 0x2dc061c4c9099a 0xfc0428077014e 0x2540b280e3008a)) (q (w 0x13e0398167009e 0x1ce3b3816d0f59 0x1da42af82e70ec5 0x133421184490ae2) (w 0xe8c036836680ef 0xdac08e84670ec6 0xea4220811b0992 0x1de2b3807701be)))) (q (q (q (w 0xdac23380d70f51 0xb9a053c0df0882 0x1ebc3d480b78516 0x133421184490ae2) (w 0x1dc0b6821f014e 0xc030856700e6 0x11404a803f010a 0x18c0544077809e)) (q (w 0x7e403b84670122 0x2962027c04f008a 0x26c1638003054a 0x1542031c44901de) (w 0x1324266849501e6 0x254027811500c6 0x5b43d8404f808a 0x121c12740638ed6))) (q (q (w 0x57403bc5cb050e 0xafc160806300e6 0xfc0428045009e 0xafc143806280e7) (w 0x1cc11b810908ee 0x13c022803f010a 0x5b43b44073812a 0x13141e040a78f5e)) (q (w 0x1334160834b0416 0x29c22484c9135e 0x13c022803f010a 0x13c15f8073012a) (w 0xb7c10c8290808b 0xb3c15287e7123e 0x1f0c0c580110a76 0x290434c818302fe))))) (q (q (q (q (w 0xc5c04d836906c2 0xc223844901de 0xb2c3248115060a 0x13142a8404f8186) (w 0xa1c0534073865a 0x13c026806300e6 0xfc04280450036 0x2542648477099a)) (q (w 0x136022801b0aea 0x4c433b82f102c9 0x29c14583630562 0x13c02c804d0892) (w 0xfc042800300c2 0x11400d8087012a 0x28440f681b0807f 0x88c041806701fa))) (q (q (w 0x21c01f8437129e 0xc04a80450036 0xeec2b98708807f 0xe8c224832716a2) (w 0x1c22022c0670446 0x1322026c4c90776 0x93c3d6405984ea 0x24c410a40638f62)) (q (w 0x1ce1b1894a80cf 0x247402a84c30582 0x24204ac91b0262 0x15400780950012) (w 0x184166891b123a 0x25601f82c90006 0xb3400782cf028d 0x247402a8095010e)))) (q (q (q (w 0x25601f82c91236 0xb04166800f00e5 0x1841648095086e 0x4c448e80550006) (w 0x692039c03f1236 0x914329409582a6 0x9840958127089e 0xa7407c891d143e)) (q (w 0x1594051409b807e 0xccc14386970496 0x21c4d9801b090e 0x251c48d86a105a6) (w 0x2540a98a2c810f 0x247402a806d010e 0xb7c0f7800f0432 0xdc2043c91b01f2))) (q (q (w 0x22a04ac38d0712 0x2cc1ca825905b2 0x15cc21181d70122 0x7dc0fa809514da) (w 0x24ac48e805505ba 0x18404d8087001e 0x1f4210841b0006 0x128c07c88f3088a)) (q (w 0x174448d80d1041e 0x7aa045c073007e 0x25242118a3b1436 0x25607c820f0836) (w 0x2ddc26482af1291 0x1544a080950d0e 0x22c4a386b30b5a 0x15404382810546)))))) (q (q (q (q (q (w 0x1cc01f891b123a 0x1ce04d800300c2 0xfc039833b1239 0x1ce10c83d6807f) (w 0x1540a380d1041d 0x21e07c891d02ca 0x1a62045c10107b5 0x30f41c140958016)) (q (w 0xf7c4c0409b93d2 0x133c0f340a38c86 0x28c3e186431302 0x2cac21b83051296) (w 0xe02046c2bf011a 0x12dc10440a39622 0x802053c2530402 0x29c1d283210be2))) (q (q (w 0x1c1438f828903f6 0x97416c82e91326 0xb3448f40a7885a 0xe9417e40a98592) (w 0x24c41f4821502b2 0x7cc17b8283055e 0x4d442c85750036 0x21ec23f8895115a)) (q (w 0x1eac05488b10082 0x5144178691193a 0x59c0b4813100a2 0x1e240b8876500f6) (w 0x10664e87ab02de 0x4c40f982eb00cd 0x3c4557816510b2 0x1f6461080410d9a)))) (q (q (q (w 0xc40b8025112a 0x1e2443d847f007e 0x1eac0b8876502de 0x98c1504041993a) (w 0x22b4063891f0a0e 0x11345a08219044e 0x12e421688af0546 0x1d943c480410846)) (q (w 0x32743d5817102de 0x9bc020c03f004a 0x312a028c87b08fe 0x19e02082210152) (w 0x113410c8a8d0439 0x98c48f40b38546 0x34436640c38bca 0x7bc061405580aa))) (q (q (w 0x152061c2a3089a 0x2474185891b083e 0x30c457842d10d6 0x9ba02ac0670846) (w 0x2c400d4067873a 0x1eac16788b08163 0x21641ce8051071e 0x15a4456887b0082)) (q (w 0xbe40ea40c38aea 0xc406984170502 0x30543b28aaf01c6 0x12d407f8b290846) (w 0x159c45680550082 0x30c00d88a5033e 0x19dc16c86cf102e 0x15c409e8a730562))))) (q (q (q (q (w 0x2a445840318006 0x22b2018c87b0062 0xd5c0a588a50aca 0x12d44358c1501d2) (w 0x1e2400188170082 0x31e018885900aa 0xe7c64480650ec9 0x15402d87ab00a2)) (q (w 0x35e48f803110b2 0x108c6298b390435 0x1eac23f8221078a 0x1b3c2e5829f058e) (w 0x216443d82d90e62 0x2ba06fc0410062 0x22b448f87650452 0x1441e28395073e))) (q (q (w 0x21ec16c86cf08fe 0x104018885900aa 0x41c051405181be 0x1b3403a839f070a) (w 0x1eac04683050eca 0x1ab406f80d700a2 0xc442c80c703e6 0x6c02a8789096a)) (q (w 0xf4c40b40318186 0x1e2401888af0006 0x16b42dd405180aa 0x10416288b11896) (w 0x10ec00188170516 0x1543c48031115e 0x146028882f0f56 0x1b3428f838510b1)))) (q (q (q (w 0x2340b28765027e 0x38c074886b060a 0x205c25a87ab00a2 0xc4457843b0006) (w 0x882028c0550f12 0x10ec020887b08fe 0x1e240288031115e 0x64133403180aa)) (q (w 0x12c06a4017802e 0x8ec01940198092 0x20340d688148083 0x15bc00d40499012) (w 0x3a44bb88e28097 0x229a024c049027a 0x1d0a028c8570296 0xee413e40558476))) (q (q (w 0x9ea051c25d144e 0x142c10340af874a 0xf541e5833f002a 0x2344576839d09e6) (w 0x1ab40bd8301034e 0x4f453981f30d7a 0x7f41c5401589a2 0x31e19182d08187)) (q (w 0xdba053c509014d 0x22cc45488af073a 0x29e206ac85d10fe 0x137c46940d78b9e) (w 0x151c29a40df89ba 0xbd43c340ef838e 0x3fe44380f38f52 0x10b4229884d114d))))))))) (q (q (q (q (q (q (q (q (w 0x2bdc023899c820f 0xe3c41a4111923e 0x8444104113904a 0x189c1e38b0a822b) (w 0xad43ce411b959e 0x1df4326411d90b2 0x23c00d412583b6 0x4ee248885c8257)) (q (w 0x169444085ad10fd 0x271c49f811c827f 0x7fc3bb411d9326 0x132c31583c08293) (w 0x56660e883482a7 0x2ba0aec0311111 0x41c4cf40af8872 0x29c01241079446))) (q (q (w 0xcd41d940a7807e 0x57c18380da82bf 0xe64286823d0466 0x20a40cf852901b2) (w 0x20bc402882d0f76 0x36e09e8a731272 0x6020afc0a71069 0x215c42e83ad0276)) (q (w 0x1ffc410413b90b6 0x80c0b6c82d104a 0x1ddc08b883282e7 0x1c43ab4117833e) (w 0xe8a038c82d1042 0x8941d141778456 0x1ddc05b88328303 0x217a05bc82d1062)))) (q (q (q (w 0xeba08ec84f023a 0xd4417a81838006 0x696098811e832f 0x5620d3c5750035) (w 0x94416382c917ce 0xb7c11582271062 0x67c2b8882c82b3 0x20940ac828101a6)) (q (w 0xb6439882b10cee 0x2abc07181a702ba 0x5740d281a70a8a 0x83407241a58ada) (w 0x1f12072c827056e 0x452141a98476 0x1bcc59488aa8003 0x3620e1c19f0c6e))) (q (q (w 0x20c2056c23b015a 0x20cc02180d98ace 0x38c06d4043905a 0x5c23c81690612) (w 0x9543f7835d00da 0x10c13586d71062 0x20b452184f1063e 0xdcc00184a50a52)) (q (w 0x26240f9893105b2 0x2094414813d14e6 0x18a400d81a90eae 0x6a441385710562) (w 0x18a42ba801b02ba 0xe9c06c40438562 0x209c3ab80430226 0x6c2b6815d0352))))) (q (q (q (q (w 0x69415886290aea 0x6c072815c8087 0x1b416b816681b3 0x3961588989072e) (w 0x61c12b82e10755 0x14e42a18349046a 0x1edc40884bf0726 0x6840cc825d0dea)) (q (w 0x6c1bd80e5102a 0x20142b6815d0aea 0x15c40018819101a 0x1d62021c0430ace) (w 0x1ae035826f087e 0x252c0c3c19f0159 0x34453741998d2e 0x25f40cc810102ca))) (q (q (w 0xe2a068c2b10cee 0x16c64c419998ce 0x16e4108831078a 0xd8c0cf82cf05a9) (w 0x6c068805b015a 0x19dc0f989310ade 0xe3c4a0405b8562 0xf3c182839f128e)) (q (w 0x6a0abc1571772 0x45408940d181a2 0x67c33282d48343 0xac433b80ad06c6) (w 0x6862b7801b0342 0x193202dc04300b6 0x4c41678123051a 0x41c05641238006)))) (q (q (q (w 0x48c0b280e302da 0x7cc49886bd0006 0x2b2083c2b10cee 0x19dc00188251416) (w 0xb3c14641238562 0x69609180030262 0x594071804102d9 0x41c09183d1034a)) (q (w 0x7cc35e856f0036 0x10c02d81a10372 0x2b45c1804a8083 0x209c15886770006) (w 0x1062b1804100b7 0x41e11d8c49027d 0xa52020c56b0081 0x208408a81990a02))) (q (q (w 0x2bc120413f904a 0x1344284847b08f2 0x214c427885b10ba 0x2be09e8a7310ae) (w 0x1a5c359815b11b1 0x4044c5415b851e 0x29040a5842302b6 0x26a204aca41012a)) (q (w 0x2bc04a815b899e 0x4fc0d4801b00d6 0x18a40f986ad0806 0x142035c15d0562) (w 0x8ec2168743002a 0x28c061809d01aa 0x574001806b0372 0x104021813d0e2e)))))) (q (q (q (q (q (w 0x1460d4801a802b 0xd8c1d28019017d 0x3ec13d822106a6 0x16ac1e383290846) (w 0x13440d185a50b52 0x1f0442d823b015a 0x19dc410885710a6 0x6609e87170562)) (q (w 0xf1c2838265061d 0x1ae2e583290bc2 0x16ac13680d70181 0x78c358871b00d6) (w 0xd5408d8319040a 0x4541e2842307d6 0x20a441884a50716 0x1c5c0f989310d5a))) (q (q (w 0x100c12e86f5027a 0x154c17c811080d7 0x2561ad82c9059a 0x2545dc864902ad) (w 0x52c1ce83c50846 0x25652081f31262 0x254005815b0d31 0x1ac0d4801b1482)) (q (w 0x5415886290032 0x66021804102ba 0x4f438b80551041 0xd1c00b80c680ab) (w 0xf1421580eb06b2 0x4541808aed012e 0x20a441688310716 0x5ec0f989310d5a)))) (q (q (q (w 0x6f200bc13d14e6 0x59c10c806d138a 0xd8c140813105be 0xfac21580eb13f6) (w 0x52c1ce80df078a 0x19dc0f989310d5a 0x28c16c87050562 0x6e402a817b002e)) (q (w 0xc00a85cb0032 0x10c09e8a7302ba 0x45c040158082 0x6c5c181cb1512) (w 0x222c04788870ea6 0xc44188270f9a 0x1bd409e8a7302ba 0x6020801504ba))) (q (q (w 0xefa00ac13f0185 0xac431480178352 0x1ab400080150033 0x10c020815d03e6) (w 0xa544a68b5a802b 0x1ab409988250176 0xa62035c82103e6 0x454211806b0166)) (q (w 0x1c140ae88310716 0x5c0ae406b85b2 0x5403582b10c52 0x600080410086) (w 0x4413808f00a1 0x1040ae82b10c52 0x2ec16781128003 0x1cc2cc4015856e))))) (q (q (q (q (w 0x141c00a839506f2 0x15a400d85291486 0x20941a185330a7a 0xac44c4815d0006) (w 0x97437a813d14e6 0x56252882d1042 0x57400a81a9013d 0x10c2b282b10c52)) (q (w 0x2852000c0010082 0x86403740158592 0x14611380648083 0x6c032c19f01c9) (w 0xb242b48251142a 0x267c072406b859a 0x2082037c0031042 0x327c48e4073823a))) (q (q (w 0x19943d4408f9236 0x282057cb3f012b 0x2f7c402880d061a 0xc0008043101e) (w 0x20741c7880c8167 0x203c5ef80b30177 0x2ce02180010006 0x2a0c05040bf8ac6)) (q (w 0x7cc365880d0686 0x574404880f100a 0xc0218001017e 0x8fc51284688143) (w 0x73c072823504ae 0x205425f801b01de 0xc40885650ad2 0x97437a813d0e2e)))) (q (q (q (w 0x2014050881d0166 0x405f815d1012 0x2202000c0030086 0x27a021c78f0566) (w 0x3c04740a18396 0x20c40168070811f 0x67c16a83628167 0x15b400d80b3015a)) (q (w 0x19dc04781b90ade 0xb3416482cf0562 0x13340e284c88167 0x107205fc2e70846) (w 0x9a40718161064a 0x7c14989fb181a 0x2fc005883101fa 0x12d405980850516))) (q (q (w 0x2fe15886770ada 0x306419834d06c5 0x38c606890f02c1 0x20b44fd80fd003e) (w 0x19dc060828b017e 0x12d4042856d0562 0x78205fc0b3059e 0x1c7c09d80ad17fe)) (q (w 0xf44001819f05b2 0x19dc0f986bd0246 0x10cc0ff40c18562 0x3043c388a90187) (w 0x6e42b7856d0036 0x52059c0b3017e 0x2cc0004015859a 0x6a453a80ac817f))))))) (q (q (q (q (q (q (w 0x30615886290cee 0x30405b84230111 0x2de2ba801b00fe 0x23e16482cd011d) (w 0x1b4448f82970a05 0x6e40518015059a 0x29cc16482cf011e 0x5605b8003027a)) (q (w 0x23e00f8b570199 0x23c00f82690991 0x20cc2848528803f 0xc0608831105a) (w 0x1eaa047c13d14e6 0x277c23b8105039a 0x78421180dd0992 0x28c09d829b07a2))) (q (q (w 0x1af400a801f0372 0x29cc16c871f03e6 0x5605b8003027a 0x53200fc001017e) (w 0x2de401844901fa 0xf622d803d0991 0x54c0ec856f0be5 0x31e09882e4817f)) (q (w 0x15bc00d85a70246 0x2dc0dc80bf08ee 0xdc01e819105fe 0x1dfc09b8338817f) (w 0x108c024876d0eee 0x5b206bc0030992 0x63a06fc77701d2 0x125c066855d065e)))) (q (q (q (w 0xb3412e82cf01ae 0x37c11d802f0b56 0x1af401b803d0372 0x7cc0c882ff016e) (w 0x400f802f817e 0x20842848118803f 0x2fe418882d1066 0xf02066c43f0089)) (q (w 0x26bc2668555064a 0x3e4225891b0992 0x22dc139887e81af 0xa2c41940eb9066) (w 0x22aa07dc0ad01a6 0x67c511882d036a 0x38c07c808501f6 0x6c068812315e6))) (q (q (w 0x19dc25a80030ade 0x28cc45540d18562 0x3e641688a913c2 0x15bc00d8187017d) (w 0x19dc06881b901f2 0x4f438b8a730562 0x7c00080bf8ada 0x15d4047801a81a3)) (q (w 0x4161d0826481f7 0xc2a089c2230035 0x112c48d805916ee 0x15dc43d405981ae) (w 0x35e41788af1162 0x134414b81071065 0xc05180d700aa 0x4143ab40d78372))))) (q (q (q (q (w 0x11a082c8351042 0x217c1af88810742 0x19243d640478ed6 0x21f445a8699056a) (w 0x35a083c00b1062 0x16409e871714e6 0xad404a405981f6 0x20b443c88a51156)) (q (w 0x7cc3658059012b 0xb6439882b10c52 0x26bc1e084cc80b3 0x3ac14582e30846) (w 0x334027821300c6 0x7cc36584b5010a 0xb6439882b10c52 0x6e406b80f8809f))) (q (q (w 0x29cc047801b009e 0x16407d813d0e2e 0x7c00080d1009f 0x4c403a836c80b3) (w 0x6e42d3801b01d2 0xc540418466810b 0xa8c17d85e8819b 0x112402640d188b6)) (q (w 0x2bec06880df0372 0x7cc35e83150426 0x6ec03881b8809b 0x67c0568831009a) (w 0xac433b856f0036 0x133c2d340718ada 0x1ea418a803d0376 0x7cc365856f04e6)))) (q (q (q (w 0xb6439882b10c52 0x22ac43c882d0ada 0x195460e407180e2 0x2b44188835105e) (w 0xb6439882b10cee 0x22ac15a87a881af 0x67c505882d114a 0x9c2ba801b01ae)) (q (w 0x18a40f986cb0006 0x1c416c87310562 0x2df2026c04d004f 0xc066863b008a) (w 0x114060801a808b 0x84c57d80d1009a 0xdf2022c071062a 0xd0c33584ed0742))) (q (q (w 0x208441781050eae 0x1364188835104a 0x85c16583950221 0x1cbc43d40cd858e) (w 0x142c0a740d18f56 0x11c07784f30a7e 0xc0406680d109a2 0x27402a81750336)) (q (w 0x8ec05681b90146 0x18a433b80030376 0x29cc16c87310562 0x114026813d0e2e) (w 0x1ab412e86f5004e 0x22d2013c07103e6 0x9c04a4045808e 0xac431481f30d96)))))) (q (q (q (q (q (w 0x9e03882d90e62 0x7e000801f00b2 0x1e22023c06b105d 0x2a2026c8af0156) (w 0x15a400d804700ca 0x11c060882c808f 0x7c2b185690036 0x1662b1801e80ab)) (q (w 0x20bc4f987e306ed 0xf241384095904a 0x1f2c10481e5067a 0x1eac43d81370506) (w 0x143c04a80e51162 0x67c04381b90232 0x15a4039801b18b2 0x15e41a282f508ee))) (q (q (w 0x18a40f986cb04ba 0x29cc16c87310562 0xbb2043c567027a 0x2a608482db126a) (w 0x864060812f07ad 0x6041d181770036 0x262412e80a900e6 0x2ae00185670562)) (q (w 0x67c08b80e50099 0x6e404f82b10cee 0x212026c0870156 0x65c05487630ad2) (w 0xad407987a9021e 0x215c45288ab10f2 0x1cc4026882d1122 0xac416c86cb0c52)))) (q (q (q (w 0x402c856703e6 0x20b202ac055003e 0x6e403980c1012a 0x9e412e86cb0036) (w 0x11dc10581f30ad2 0x158c1a883310ace 0x7c02a805984d6 0x524419401f8002)) (q (w 0x1ce0dc80dd00ab 0x772042c1f90121 0x20c00d408783f2 0x2465d8801a8107) (w 0x1e4a054c1b10035 0x2c6400d40ab83f2 0x3360fc820c8183 0x6a06bc1f901b1))) (q (q (w 0xfc012401b820e 0x1744651894a804b 0x2b40cf80f881b3 0x20cc0af883081bb) (w 0x8ba06fc7bb104e 0x311c4ce850905b2 0xb2409681d30a06 0x3ae1668001007e)) (q (w 0x4d423f82cf0f51 0x229c43c8857085a 0x9407588871152 0x372075c56d0002) (w 0x4f438b82b10cee 0x9407580df0096 0xe741bf40dd8002 0x21e4455885701df))))) (q (q (q (q (w 0x37444388a9114e 0x15b4000802501d6 0x39c50f40dd8ac6 0x20c44108251012e) (w 0x1ab41588677015a 0x25e0cf826b03e6 0x67c04b80ad104d 0x3742b682b10cee)) (q (w 0xce204bc001004a 0x25c416866505aa 0x25e025825d059a 0xd8a019c3d10065) (w 0x6740c986dd05c2 0x3760568c49033e 0x38c23e80c702c9 0x5e406e8173106a))) (q (q (w 0xac433b812307a2 0x15b402d813d0e2e 0x9429580970096 0x3d4152405b8002) (w 0x20c1ee80a902d2 0x5ca04bc0030226 0x5a409880e306c6 0xe7433f806d02ce)) (q (w 0xb3404f86d10146 0x7cc356812b007e 0xc00081a7004a 0x74404b40a380b6) (w 0x21f204bc113143e 0xdfc3e48879014e 0x35404b80450eb2 0x940d3812b02ba)))) (q (q (q (w 0x402d80a3013e 0x51c16581de812f 0x5a40648b7d021a 0x2c4060808307ba) (w 0x6a041c03f0006 0x1134048821914e2 0x1a5460e8c9a8037 0x1143ac801b18fe)) (q (w 0x57404f80970106 0xb6439887050256 0x9744e382b10c52 0x4012805b034e) (w 0x6a4416401b8146 0x1161588629066e 0x20e00d805b011d 0x24602d815d00d6))) (q (q (w 0x6c000806501bd 0x1d5a04bc05b02ba 0x7cc35684ab00ca 0x1ae035808e8147) (w 0x21e2041c5670105 0x221c45488ab01de 0x40128097114e 0x11f404a408f8122)) (q (w 0x271c0328825106a 0xf3443c409584ba 0xadc04a88a91156 0x6c041806f011e) (w 0x4012805b02ba 0x1b412a40838122 0x36c0718169155e 0x20b44188821033e)))))))) (q (q (q (q (q (q (w 0xc13581a9008a 0x11615886291312 0x34c412828102b1 0xb64398819f00ca) (w 0x57400d82b10cee 0x2bc43c408f80b6 0x2abc4104091905a 0x23c41380e3012a)) (q (w 0xac4314809100ca 0x57400d8083008a 0x116000802500b6 0xd940e580410899) (w 0xc03780a3105a 0x130c06c4041804a 0x1a5a037c1630366 0x130c3d485d11946))) (q (q (w 0x19431b836502e2 0x35c020806f01ca 0x20c1588989008a 0x57400d80010006) (w 0x1061df801b80b6 0x2082022c56b0035 0x32641a1894d148e 0x59409882e5131a)) (q (w 0x94412806901c6 0x18a44e381a903fa 0x57401f82b104ba 0x16e0008041008a) (w 0xfc0b2874b02cd 0x1be2b8801a80cb 0x209441a85b91061 0x57416781a9104e)))) (q (q (q (w 0xb64398801b0aca 0x10402282b10c52 0x4d41518ca48107 0x20840d98c9902b2) (w 0xfc41388251062 0x1cc400d856502ba 0x4022805b05b2 0x18a40d4806f0106)) (q (w 0x104022815d0562 0xfe09b80788037 0xc00d80610001 0x6e0ff80b88003) (w 0x1e22020c571003d 0x1540d488af03fe 0x1fc04481a70846 0x15b4158862905fe))) (q (q (w 0x10602080250002 0x42b38027009d 0x1062b680410ae2 0x2022c0b30001) (w 0x15ac2b18045017e 0x1640178070808b 0x1444a540558002 0x1b9c18e808b04a2)) (q (w 0x422481bb086e 0x132448089cc80a3 0x24c1818429047a 0x3a4168840b0066) (w 0x1ddc02880b907a2 0x1eec41488251042 0x1af400080410006 0x152028c1f30d96))))) (q (q (q (q (w 0x54022c0450ad6 0x1ac45240158002 0x11400a8047013e 0x3fc2198374802b) (w 0x229443c88ab056a 0x13c026882d1152 0x1b2c16c8731096a 0x114158862903e6)) (q (w 0x5400f80250002 0x122a00fc3bf002b 0x3f403940478742 0x7c0238757005a) (w 0x20bc00081f30d5a 0x20940208821008a 0x141c121404d9062 0x26c10f82ad05f2))) (q (q (w 0x6c3c4404f8eca 0xbbc01680fd0846 0x22bc456887b009e 0x7c0d781a910b2) (w 0x1c1402080ad032a 0x19dc0f986ad05b2 0x5400182b10c52 0x15940268001008a)) (q (w 0x14b407b401b802a 0x1b5c148401f8682 0x7a016c8310eae 0x20cc418853f019e) (w 0x1cc43828835105e 0x4022801b05b2 0x22c40da887a803f 0x18a41df81a9115e)))) (q (q (q (w 0x11400a801b0562 0x5600a8565003e 0x1d5c4128047077d 0x10441788311042) (w 0xdc01781f30d5a 0x6e0008045002a 0x21ec3c480e90065 0x18a400d823b002e)) (q (w 0xf40dd82b10172 0x1140208037005e 0x5e00a80010006 0x114417802d077d) (w 0x1c8a00dc0411042 0x6c02883270d8a 0x20d40008015004e 0xc54027401b802e))) (q (q (w 0x6bc05680d1032a 0x1c1435686770c52 0x8ec0f982b1077e 0x5400b802704ee) (w 0x10442c801b0002 0x7e022887b115a 0x5400b8019004d 0x5e00f801b0002)) (q (w 0x400b856500b1 0x87c3aa4015802a 0x87440e804b05de 0x1c1423b8395050e) (w 0x17c13b84c9099a 0x206428480030056 0x206c40a8001100a 0xa1a00bc003002a)))))) (q (q (w 0xbcc264881d08ee 0x54000802b00be 0x5440d80170006 0x40c40440178006) (w 0xa1c40e8089101a 0x1e5c02f84c908ee 0x1b2c00188170056 0x201440d801703e6)) (q (w 0x5e00180150002 0x1d5405c807502f9 0xdc0258809016e 0x5c40a800105fe) (w 0x6600a80031032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835194),(1,183),(4,12081004679),(5,16107331696),(6,12081004683),(7,12081004691),(8,657604719695413264),(10,1523767),(11,16644882618),(12,1139542662892535994),(14,14564114486),(16,1360113478899384334),(18,704545),(21,123707273224246),(24,15704342625),(26,1135025313731919996),(28,106394769969700992501547040),(29,9298240005718076661856),(30,136904298406032),(31,563000537063579677),(33,103372455420679263642902583),(36,8486430115491096485913),(37,1925166),(41,579425458335458254081504100399),(47,119309226704950),(49,1135043461646614556),(50,819739804778512417),(51,508960090381475872),(52,50033685356566),(59,702630269467631707),(62,14228750536),(66,7600707155339020124207),(67,1053936882281431087),(70,123159732002961),(78,24832032869),(79,1974318),(80,132498332278827),(82,819735406262214710),(85,8633918497493259206703),(91,9335174029560744960206),(92,14362787926),(93,9297978721613478543392),(94,1008924526581522528),(97,66526292402201),(98,1360112928808026126),(102,8855446040868395819055),(105,1396146674501730326),(133,102814740168732),(143,13892796561),(144,871582331471045677205097463840),(146,106394327491052997184258080),(148,68010047157495888950247560),(156,62265066808017147323080719),(158,420),(168,1080966725309087856),(170,129205167112331),(174,15705309290),(188,24830951459),(191,94018043199622),(193,136355616325777),(194,424),(196,95117554827398),(197,99515601338502),(200,139104932864208),(211,1695790),(213,59489078611643519304379446552884011050),(214,463920795304517711),(219,136128068501605072126751663333406916403206),(223,1008924524165546080),(225,3925274199448751257291472777364877342654390304),(230,481935743771099215),(235,138553498763357),(248,117657945882758),(249,428),(265,138553566240924),(272,53332488683552),(284,12081004715),(292,100067639189650),(293,1116995522328051832),(303,76171514195260714602135752),(309,16980582641),(311,53332488618016),(313,114860719424487787185266717),(315,3383355),(322,9298275954241552441369),(323,8389599324),(327,8486470661086043586694),(340,26391433527334),(344,432),(364,413),(370,50583642497050),(379,50583642456090),(383,139104932864207),(392,12765709898994048802842),(393,101716369547399),(403,136904298954897),(406,138555176919241),(408,136905372737756),(423,121509860958346),(439,3948067152569081397327),(451,4612194978516896579613),(455,563003285842821152),(456,68727060914268),(457,59380809392170),(474,136129065503743931046655107892832507150342),(479,1892398),(512,9150598488137800417432),(539,14429593735),(561,100067639132214),(562,8855473062466562695215),(567,1558296054712647754),(600,614090803336724210853124178064),(608,4612167953620597448730),(609,13892788359),(618,1884387),(620,8264843986837359870045),(651,118211392782471),(655,14430101639),(657,109412398870107956376723535),(688,1135039063399309484),(737,37782879876059936313393181),(779,12618117932005862875158),(788,3547451),(827,3547447),(828,14020088508102268903453),(844,1080944184179867760),(854,3514703),(862,3514711),(869,3514715),(870,1053922586415644778),(881,100949253977952506867752974),(897,98967590502428),(904,12987070831177165439005),(907,3449203),(908,1540281106246066246),(940,1080987069696835665),(993,927821796849270862),(1011,138550546104444),(1023,12618036867212570648598),(1025,136904298914000),(1167,128654941454442),(1173,14429937811),(1176,3514721),(1187,1134987379708313724),(1188,1008886590141939808),(1209,594278926599015239825683587153),(1214,1761415),(1220,3547439),(1222,1558295504688332826),(1228,13893066891),(1230,113261778665550),(1238,12550611091),(1241,102814740168794),(1244,1117016417008984216),(1285,1035927975893524519),(1290,126455918198886),(1308,69518621698681120282239015),(1323,11476877451),(1324,131953744543791),(1325,3481963),(1337,3449191),(1403,12081004634),(1438,842273197286178962),(1457,98416425255046),(1462,118207634554970),(1470,963870386017198219),(1473,8486511180284925698087),(1510,1008891537675518010),(1519,8855364996965891448886),(1552,10268844167),(1571,131953476337776),(1576,13208350699117684908079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521361 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1b2c31482731019 0x9dc0f982b10e62 0x40158797100a 0xc00a8019103a) (w 0x11dc01f880c8033 0x641358331103a 0x40158797100a 0x6600b8003002a)) (q (w 0xe5405c836f1019 0xbfc0c88809016e 0x205c00b88150002 0x6e00a80030032) (w 0x17c26484770721 0x6c40e80030056 0x5400c88171032 0x203200dc0010006))) (q (q (w 0x202440e80a10b86 0x205c00d856704d6 0x1e5c40280170032 0x400180150056) (w 0x118a00cc56b002f 0x6e00182c9059a 0x11dc00d83911039 0x2064015805f0992)) (q (w 0x6400188170aca 0x60008015002e 0x200c264832d04bd 0x1ffc3c340158892) (w 0x200bc77b0efe 0xec1c94019854e 0xaec000401b910e 0x9e0a28000803f)))) (q (q (q (w 0x2015c1410001 0xafc000402d8286 0xce1608000805f 0x201bc2bd0001) (w 0x26cc000403b935a 0x6600c8bcc807f 0x2020c92b0001 0x42c00040458496)) (q (w 0x1360a88000808f 0x2027c0ab0001 0x2cf4000405182aa 0x1664cc800080ab) (w 0x2ea000c0bd0001 0x13043e1405b97be 0x9c0988047007e 0x10bc024405f805a))) (q (q (w 0x1f9a00bc0170093 0x247c623899d0a46 0x296c01b8af7142a 0x7c04f81a7030a) (w 0xfa025c04b0066 0xefc025406185ca 0x282c0e18b828097 0x2bdc33c870280d7)) (q (w 0x1e3a037c91f0fce 0x1c644088b70c2e 0x212039c17f00a9 0x1d60b381650052) (w 0x154124818d010d 0x1e0038079809e 0x6fc01a838f16d9 0xd6025808502d6))))) (q (q (q (q (w 0x49203fc08102cd 0x16c021803912e6 0x10e05c89310d7a 0x1344a383870f85) (w 0xb40138019008e 0x11f41da846e80b7 0x3b41cd81ad07a2 0x1dec3c3877f0f1e)) (q (w 0x5c01c876f0eea 0x24c436586bd0092 0x144039401783e6 0x15452b80728073) (w 0x14602b80548093 0x3e01b801f001d 0x1f0a02bc0030072 0x75c03d869900ce))) (q (q (w 0x6046800102ce 0x3600f80370019 0xcc0008759006a 0x34a01ac5650003) (w 0x38c052807b1472 0xb7c0b281670502 0x2db2033c0030456 0x252409c80110dc6)) (q (w 0x574147800d0f86 0x403381f30d5a 0xd402b82b10cee 0x122000c0410096) (w 0xbc0eb400d8006 0x214443983d1039a 0xc01980b902ba 0x10c2b280168023)))) (q (q (q (w 0x2d401d809d0022 0x7cc09e8717001a 0x15c00080330172 0x1fc03a40018006) (w 0x60258001000a 0x16c02f85630061 0x62c0c480330fce 0x401680270032)) (q (w 0xdc00f80088003 0x15b4000c001000b 0x11940d58766801b 0x314154826f0132) (w 0x1740e0806b0036 0x1cc02a81d70242 0x26240f98931005e 0x57409e8a730562))) (q (q (w 0x408f80030096 0x145c00685710066 0x159c00040118002 0x160c62840118022) (w 0x84066846504de 0x24c4005812100d6 0x29cc158898903e6 0x42005c1d7027a)) (q (w 0x108c20b40118082 0xbdc11082f9078e 0xfc00c84d900a6 0xb401580270262) (w 0x44006851f0ae2 0x4600080030096 0xc00680790095 0x200bc00100b2)))))) (q (q (q (q (q (w 0x159c00540198ae2 0x13c5b1816b00da 0x16408f8033005e 0x12c0ae80170002) (w 0x1c00c8003001a 0xc025800d00b2 0x18405c40078002 0xac0eb81310006)) (q (w 0x2e0088033000e 0x1e843bf842f0e21 0xb9436788731102 0x75c00584c305b2) (w 0x2e400381310056 0xc00080110066 0x59c01480568003 0x3c032400782ca))) (q (q (w 0x14403c400b8006 0x1c00580f1001b 0x5940b380030096 0x5c43ae400b8002) (w 0x3e01282e50f42 0x3c0b78c210efd 0xb9401f88730f42 0x2c098802b03ae)) (q (w 0x600080250066 0x32005c0cb009d 0x30c43f400f8072 0x32008c80d0efe) (w 0x59c001804b0202 0x2a006c00702ca 0x1c006810d16fa 0x59c01480030096)))) (q (q (q (w 0xec007400782ca 0x5940b38029000e 0x251a003c04b0006 0xb401386cd00be) (w 0x14ec2b185608017 0xdc1938239069e 0x400f8007004e 0x52006c56b09aa)) (q (w 0x12c04281f10ac6 0x15ac0008007004e 0x22007c033001a 0x7c0078009806e) (w 0x3c002800a801f 0x311a002c0070066 0x251c022818300ee 0xac013803f0316))) (q (q (w 0x140198007005a 0xc44038400f806e 0x7cc00886bd0d96 0x100407183bd00c6) (w 0x20421b81690172 0x84c0018131001e 0x1c01580010066 0x158c52c400f800a)) (q (w 0x9c025818b054a 0x140018007005a 0x25f42584015801e 0x1c640db877a802f) (w 0x108c00e828500d2 0xb940bc84770992 0x27400883d1131a 0x4f435e86cb0e2e))))) (q (q (q (w 0xf9400180b903e6 0x5a001c9b900fa 0x84c00780150ac6 0x1c01580010066) (w 0x4c4001400f800a 0x1401580010426 0xcc007800b0026 0x3c005897d000e)) (q (w 0xf2001c0070066 0xcc0018001001a 0x1142438286800b 0x9c01f8047128e) (w 0x140198007005a 0x49c01b8312800b 0x8c094845501c2 0x14006c0f502d2))) (q (q (w 0x7c003802d0056 0x2a002c0010006 0x7c0198005001a 0xb401580010006) (w 0x1bc0264001800e 0xb401580270312 0x2400382d90e62 0x159c00f80010ada)) (w 0x330002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h79 h80 h84 h94 h95 h96 h97 h109 h119 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521361 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4032,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1151 u55 55),Z2166,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z331 79),(R Z4132 u109 109),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1394,Z2335,Z3593⟩,⟨(R u79 Z551 79),Z1763,Z2630,Z3817⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),Z2874,Z3931⟩⟩,⟨⟨⟨Z113,Z4053,Z113,Z113⟩,(R u96 Z1210 96),(R (R Z2222 u111 111) u123 123),Z3331⟩,⟨⟨Z383,Z4151,Z383,Z383⟩,Z1436,(R Z2377 u109 109),Z3658⟩,⟨Z599,(R u34 Z1811 34),Z2681,Z3859⟩,⟨Z936,Z2021,(R u57 Z2932 57),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z194,Z4088,Z194,Z194⟩,Z1256,Z2250,Z3433⟩,⟨(R u1 Z426 1),(R u96 (R u94 Z1530 94) 96),Z2460,Z3726⟩,⟨(R u79 Z647 79),Z1860,Z2756,Z3881⟩,⟨Z1023,Z2060,Z3007,Z3993⟩⟩,⟨⟨⟨Z261,(R Z4114 u109 109),Z261,Z261⟩,(R u94 (R u82 Z1331 82) 94),Z2273,Z3538⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1932 98),Z2805,Z3911⟩,⟨Z1076,(R (R (R Z2115 u97 97) u109 109) u121 121),(R (R Z3118 u123 123) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R Z2191 u59 59),(R u63 Z3265 63)⟩,⟨⟨(R u79 Z341 79),Z4136,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1403,Z2341,Z3608⟩,⟨(R u79 Z557 79),Z1768,Z2652,Z3828⟩,⟨(R u82 Z902 82),Z1991,(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1223 96),Z2227,Z3339⟩,⟨⟨Z398,Z4156,Z398,Z398⟩,Z1459,(R u63 Z2385 63),Z3683⟩,⟨(R Z613 u80 80),(R u98 Z1828 98),(R Z2699 u84 84),Z3863⟩,⟨Z961,Z2039,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4099,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1285 u121 121),Z2255,Z3452⟩,⟨(R u65 Z443 65),(R u96 (R u94 Z1539 94) 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3738⟩,⟨Z671,Z1872,Z2767,Z3885⟩,⟨Z1037,Z2065,(R Z3016 u121 121),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4118,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1355,Z2281,Z3543⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1943 98),(R u127 (R u119 Z2841 119) 127),Z3916⟩,⟨(R u18 Z1095 18),(R u34 Z2125 34),(R Z3123 u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u119 Z1165 119),Z2200,(R u63 Z3270 63)⟩,⟨⟨Z349,Z4141,Z349,Z349⟩,(R Z1415 u32 32),Z2349,Z3632⟩,⟨Z571,Z1789,Z2656,Z3832⟩,⟨(R u82 Z914 82),(R u119 Z2003 119),(R u119 Z2891 119),Z3941⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,Z2232,Z3384⟩,⟨⟨(R Z404 u80 80),Z4161,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1471 u30 30) u61 61),(R u63 Z2396 63),Z3697⟩,⟨Z618,(R u98 Z1838 98),Z2719,Z3873⟩,⟨(R Z967 u84 84),Z2045,(R u57 Z2969 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4105,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1297 18),Z2259,Z3489⟩,⟨(R u65 Z450 65),(R u94 Z1546 94),(R u57 Z2499 57),Z3759⟩,⟨(R Z695 u30 30),(R (R Z1903 u97 97) u109 109),Z2779,Z3899⟩,⟨Z1044,(R u57 Z2076 57),Z3086,Z4003⟩⟩,⟨⟨⟨Z306,Z4123,Z306,Z306⟩,(R Z1367 u59 59),(R Z2299 u61 61),Z3575⟩,⟨(R u79 Z539 79),(R u98 Z1739 98),Z2604,Z3799⟩,⟨Z792,Z1955,(R u127 (R u119 Z2849 119) 127),Z3921⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3194,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R Z2218 u111 111),Z3319⟩,⟨⟨Z363,Z4145,Z363,Z363⟩,(R u96 Z1426 96),Z2370,Z3639⟩,⟨Z587,Z1799,Z2670,Z3840⟩,⟨Z924,Z2014,(R Z2911 u128 128),Z3945⟩⟩,⟨⟨⟨Z158,Z4081,Z158,Z158⟩,Z1247,Z2240,Z3399⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2453,Z3719⟩,⟨Z637,Z1850,(R (R Z2726 u55 55) u61 61),Z3877⟩,⟨(R u18 Z981 18),Z2054,Z2978,Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4109,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1322 82),Z2267,Z3505⟩,⟨Z472,(R u63 Z1571 63),Z2541,Z3763⟩,⟨(R u94 Z716 94),(R u34 Z1916 34),Z2789,Z3906⟩,⟨Z1069,Z2086,(R Z3096 u59 59),Z4007⟩⟩,⟨⟨⟨(R Z322 u15 15),(R Z4127 u109 109),(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1389 u95 95) u123 123),Z2330,Z3582⟩,⟨(R u79 Z545 79),Z1746,(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u18 (R u1 Z838 1) 18),Z1965,Z2859,Z3926⟩,⟨Z1129,(R u98 Z2157 98),(R (R Z3201 u30 30) u61 61),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4033,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1153 u55 55),Z2170,(R u63 Z3236 63)⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1397,Z2336,Z3594⟩,⟨Z554,Z1764,(R u119 Z2639 119),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),Z2878,Z3932⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1216 96),Z2223,Z3333⟩,⟨⟨Z385,Z4152,Z385,Z385⟩,(R u96 Z1439 96),(R Z2378 u109 109),Z3661⟩,⟨Z601,Z1824,Z2690,Z3860⟩,⟨Z937,Z2025,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4091,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1262,Z2252,Z3436⟩,⟨(R u65 Z434 65),(R u94 Z1535 94),Z2461,Z3733⟩,⟨(R u79 Z656 79),Z1866,Z2757,Z3882⟩,⟨Z1025,Z2061,(R Z3012 u121 121),Z3994⟩⟩,⟨⟨⟨Z262,Z4115,Z262,Z262⟩,(R u94 (R u82 Z1332 82) 94),Z2274,Z3539⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1936 98),(R u127 (R u119 Z2834 119) 127),Z3912⟩,⟨(R u18 Z1077 18),(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R Z3119 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1159 119),(R Z2193 u59 59),(R u63 Z3266 63)⟩,⟨⟨(R u79 Z343 79),Z4137,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1404,Z2343,Z3611⟩,⟨Z558,Z1770,Z2653,Z3829⟩,⟨(R u82 Z903 82),(R u119 Z1994 119),(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1228 96),Z2228,Z3341⟩,⟨⟨(R Z400 u80 80),Z4157,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1464,(R u63 Z2388 63),Z3684⟩,⟨(R Z614 u80 80),(R u98 Z1829 98),Z2700,Z3864⟩,⟨Z963,Z2041,Z2965,Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4101,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1286 u121 121),Z2256,Z3456⟩,⟨(R u65 Z446 65),(R u96 (R u94 Z1540 94) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3739⟩,⟨Z676,Z1875,Z2768,Z3886⟩,⟨Z1038,(R u57 Z2067 57),Z3071,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4119,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1363 u59 59),Z2283,Z3560⟩,⟨Z528,(R u98 Z1735 98),Z2594,Z3792⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1944 98),(R u127 (R u119 Z2843 119) 127),Z3917⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3177,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u119 Z1171 119),Z2205,(R u63 Z3272 63)⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,(R Z1416 u32 32),Z2367,Z3633⟩,⟨Z572,Z1792,Z2664,Z3833⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R Z2006 u111 111),(R u119 Z2895 119),Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1239 57),Z2233,Z3392⟩,⟨⟨(R Z405 u80 80),Z4163,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1473 u61 61),(R u63 Z2399 63),Z3704⟩,⟨Z625,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u18 Z971 18),Z2046,(R u57 Z2971 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4106,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1303 18),Z2261,Z3493⟩,⟨(R u65 Z452 65),(R u94 Z1551 94),Z2511,Z3760⟩,⟨(R u94 Z703 94),Z1905,Z2781,Z3900⟩,⟨Z1052,Z2077,(R Z3092 u59 59),Z4004⟩⟩,⟨⟨⟨Z307,(R Z4124 u109 109),Z307,Z307⟩,Z1375,(R Z2300 u61 61),Z3577⟩,⟨Z542,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z795,Z1958,(R u127 (R u119 Z2850 119) 127),Z3922⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),(R Z3198 u61 61),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1185,(R (R Z2219 u111 111) u123 123),Z3325⟩,⟨⟨Z377,Z4146,Z377,Z377⟩,(R u96 Z1427 96),Z2371,Z3641⟩,⟨Z588,(R u34 Z1800 34),Z2671,Z3847⟩,⟨Z926,Z2016,(R u57 Z2920 57),Z3947⟩⟩,⟨⟨⟨Z159,(R Z4083 u109 109),Z159,Z159⟩,(R u57 Z1248 57),Z2242,Z3417⟩,⟨(R u1 Z420 1),(R u96 (R u94 Z1527 94) 96),Z2456,Z3721⟩,⟨Z638,Z1852,(R Z2751 u125 125),Z3878⟩,⟨(R u18 Z983 18),Z2055,Z2991,Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1323 82),Z2268,Z3517⟩,⟨(R Z483 u2 2),(R (R Z1574 u15 15) u32 32),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨(R u94 Z717 94),(R u34 Z1917 34),Z2793,Z3907⟩,⟨Z1070,Z2094,Z3111,Z4008⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4128 u109 109),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1390 u95 95) u123 123),Z2331,Z3586⟩,⟨Z547,Z1751,Z2623,Z3810⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,Z2871,Z3928⟩,⟨Z1130,(R u98 Z2158 98),(R u94 Z3222 94),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1154 u55 55),Z2179,(R u63 Z3246 63)⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1398,Z2338,Z3595⟩,⟨(R u79 Z555 79),Z1765,(R Z2644 u123 123),Z3826⟩,⟨(R u18 Z894 18),(R u119 Z1987 119),Z2879,Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4055 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1217 96),Z2224,Z3335⟩,⟨⟨Z386,Z4153,Z386,Z386⟩,(R Z1444 u84 84),(R Z2379 u109 109),Z3680⟩,⟨Z611,(R u98 Z1826 98),(R Z2696 u84 84),Z3861⟩,⟨Z938,Z2028,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4093,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1264,Z2253,Z3437⟩,⟨(R u65 Z437 65),(R u94 Z1536 94),Z2472,Z3735⟩,⟨(R u79 Z658 79),Z1867,Z2761,Z3883⟩,⟨Z1027,Z2062,(R Z3013 u121 121),Z3995⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,Z1341,Z2275,Z3540⟩,⟨Z516,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1938 98),(R u127 (R u119 Z2837 119) 127),Z3913⟩,⟨(R u18 Z1083 18),Z2117,(R (R Z3120 u123 123) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4040 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1161,(R Z2195 u59 59),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z344 79),Z4139,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1410,Z2345,Z3613⟩,⟨Z562,Z1777,Z2654,Z3830⟩,⟨(R u82 Z910 82),Z1997,(R Z2884 u55 55),Z3938⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1231 u84 84),Z2229,Z3343⟩,⟨⟨(R Z401 u80 80),Z4158,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1469 u30 30) u61 61),(R u63 Z2390 63),Z3686⟩,⟨(R Z616 u80 80),(R u98 Z1836 98),Z2707,Z3866⟩,⟨(R Z964 u84 84),Z2042,(R u57 Z2966 57),Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4103,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1288,Z2257,Z3458⟩,⟨(R u65 Z447 65),(R u96 (R u94 Z1541 94) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3756⟩,⟨(R Z692 u30 30),Z1877,Z2776,Z3895⟩,⟨Z1039,(R u57 Z2070 57),Z3082,Z3999⟩⟩,⟨⟨⟨Z300,Z4120,Z300,Z300⟩,(R Z1364 u59 59),Z2289,Z3572⟩,⟨Z532,(R u98 Z1736 98),Z2597,Z3794⟩,⟨Z788,(R u98 Z1948 98),(R u127 (R u119 Z2846 119) 127),Z3918⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2134 34),Z3188,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1174 119),Z2211,Z3317⟩,⟨⟨Z354,Z4143,Z354,Z354⟩,(R u96 Z1421 96),Z2368,Z3635⟩,⟨Z573,(R Z1795 u97 97),Z2665,Z3835⟩,⟨Z917,Z2011,Z2901,Z3943⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u57 Z1242 57),Z2235,Z3395⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R u94 Z1479 94),Z2435,Z3716⟩,⟨Z627,(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R u18 Z972 18),Z2051,(R u57 Z2972 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4107,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1316 82),Z2262,Z3495⟩,⟨Z460,(R u63 Z1566 63),(R (R Z2538 u97 97) u121 121),Z3761⟩,⟨Z704,(R u34 Z1910 34),Z2787,Z3901⟩,⟨Z1058,(R u57 Z2080 57),(R Z3093 u59 59),Z4005⟩⟩,⟨⟨⟨Z310,(R Z4125 u109 109),Z310,Z310⟩,Z1381,(R Z2302 u61 61),Z3578⟩,⟨(R u79 Z543 79),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,(R u127 (R u119 Z2852 119) 127),Z3923⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u98 Z2152 98),(R (R Z3199 u30 30) u61 61),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R Z2220 u123 123),Z3327⟩,⟨⟨Z378,Z4149,Z378,Z378⟩,(R u96 Z1432 96),Z2374,Z3644⟩,⟨Z590,(R u34 Z1801 34),Z2673,Z3854⟩,⟨Z934,Z2019,(R u57 Z2921 57),Z3949⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4085,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u57 Z1251 57),Z2243,Z3427⟩,⟨(R u1 Z423 1),(R u96 (R u94 Z1528 94) 96),Z2458,Z3722⟩,⟨(R u79 Z645 79),Z1854,Z2753,Z3879⟩,⟨(R u18 Z985 18),Z2057,Z3003,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 (R u82 Z1325 82) 94),Z2270,Z3525⟩,⟨(R Z506 u66 66),(R u96 (R u94 Z1643 94) 96),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R Z719 u80 80),(R u34 Z1922 34),Z2802,(R Z3908 u109 109)⟩,⟨Z1072,(R (R Z2112 u97 97) u109 109),Z3113,Z4009⟩⟩,⟨⟨⟨Z329,(R Z4129 u109 109),Z329,Z329⟩,(R (R Z1392 u95 95) u123 123),Z2332,Z3589⟩,⟨Z548,Z1752,(R u119 Z2626 119),Z3813⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),Z2872,Z3929⟩,⟨Z1140,(R u98 Z2160 98),(R u94 Z3223 94),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1155 u55 55),Z2181,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z340 79),Z4135,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1402,Z2339,Z3596⟩,⟨(R u79 Z556 79),Z1766,Z2647,Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),(R u119 Z1990 119),(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),Z2226,Z3337⟩,⟨⟨Z389,Z4154,Z389,Z389⟩,Z1447,(R Z2380 u109 109),Z3682⟩,⟨(R Z612 u80 80),(R u98 Z1827 98),(R Z2697 u84 84),Z3862⟩,⟨Z960,Z2031,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1273,Z2254,Z3439⟩,⟨(R u65 Z440 65),(R u96 (R u94 Z1538 94) 96),(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R Z669 u109 109),Z1868,Z2762,Z3884⟩,⟨Z1032,Z2064,(R Z3015 u121 121),Z3996⟩⟩,⟨⟨⟨Z277,Z4117,Z277,Z277⟩,Z1353,Z2277,Z3542⟩,⟨Z521,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1942 98),(R u127 (R u119 Z2840 119) 127),Z3914⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1162 119),(R Z2196 u59 59),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),Z4140,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1414,Z2348,Z3620⟩,⟨Z565,Z1780,Z2655,Z3831⟩,⟨(R u82 Z912 82),(R u119 Z2000 119),(R u119 Z2888 119),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2230,Z3349⟩,⟨⟨(R Z403 u80 80),Z4160,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1470 u30 30) u61 61),(R u63 Z2394 63),Z3688⟩,⟨(R Z617 u80 80),(R u98 Z1837 98),Z2710,Z3868⟩,⟨(R Z966 u84 84),Z2044,(R u57 Z2968 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4104 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1290 18),Z2258,Z3488⟩,⟨(R u65 Z449 65),(R u96 (R u94 Z1542 94) 96),(R (R Z2487 u80 80) u128 128),Z3758⟩,⟨(R Z694 u30 30),(R (R Z1900 u97 97) u109 109),Z2778,Z3896⟩,⟨Z1043,(R u57 Z2074 57),Z3085,Z4000⟩⟩,⟨⟨⟨Z304,Z4122,Z304,Z304⟩,(R Z1366 u59 59),(R Z2297 u61 61),Z3574⟩,⟨(R Z533 u15 15),(R u98 Z1737 98),Z2598,Z3795⟩,⟨Z790,(R u98 Z1949 98),(R u127 (R u119 Z2847 119) 127),Z3920⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2145 98),Z3191,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3318⟩,⟨⟨Z356,Z4144,Z356,Z356⟩,Z1424,Z2369,Z3637⟩,⟨Z584,(R Z1796 u97 97),Z2666,Z3837⟩,⟨Z922,Z2013,Z2904,Z3944⟩⟩,⟨⟨⟨Z146,Z4079,Z146,Z146⟩,(R u57 Z1245 57),Z2239,Z3397⟩,⟨⟨(R u1 Z415 1),Z4167,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u94 Z1481 94),Z2450,Z3718⟩,⟨Z628,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61),Z3876⟩,⟨(R u18 Z974 18),Z2052,Z2977,Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2266,Z3496⟩,⟨Z471,(R u63 Z1568 63),(R (R Z2539 u97 97) u121 121),Z3762⟩,⟨(R u94 Z707 94),(R u34 Z1911 34),Z2788,Z3902⟩,⟨Z1063,(R u57 Z2083 57),(R Z3094 u59 59),Z4006⟩⟩,⟨⟨⟨Z319,(R Z4126 u109 109),Z319,Z319⟩,(R Z1388 u95 95),Z2329,Z3579⟩,⟨(R u79 Z544 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),Z1962,(R u119 Z2855 119),Z3924⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2154 98),(R (R Z3200 u30 30) u61 61),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨⟨Z379,Z4150,Z379,Z379⟩,(R u96 Z1433 96),Z2375,Z3651⟩,⟨Z595,(R u34 Z1802 34),Z2678,Z3858⟩,⟨Z935,Z2020,(R u57 Z2922 57),Z3950⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4087,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u57 Z1254 57),Z2247,Z3432⟩,⟨(R u1 Z424 1),(R u96 (R u94 Z1529 94) 96),Z2459,Z3724⟩,⟨(R u79 Z646 79),Z1855,Z2755,Z3880⟩,⟨(R u18 Z986 18),Z2059,Z3004,Z3991⟩⟩,⟨⟨⟨Z249,Z4113,Z249,Z249⟩,(R u82 Z1329 82),Z2272,Z3536⟩,⟨(R Z509 u66 66),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u79 Z761 79),(R u34 Z1924 34),Z2804,Z3909⟩,⟨Z1074,(R (R Z2114 u97 97) u121 121),Z3117,Z4010⟩⟩,⟨⟨⟨Z330,(R Z4131 u109 109),Z330,Z330⟩,(R (R Z1393 u95 95) u123 123),Z2333,Z3591⟩,⟨(R u79 Z550 79),Z1754,(R u119 Z2627 119),Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1982 u55 55),Z2873,(R Z3930 u109 109)⟩,⟨Z1141,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
