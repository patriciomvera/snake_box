import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2501339 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15435874371) (lf 548875) (lf 548875)) (lf 96768768688270) (lf 123709085524113) (lf 3260675)) (node (lf 3422773267) (lf 101167352037526) (lf 136903762043081) (lf 3211591)) (node (lf 18144022454287) (lf 4094107697) (lf 53332555800609) (lf 3416479)) (node (lf 7046832169) (lf 58829979607051) (lf 1941613) (lf 13825064990))) (node (node (node (lf 13490069641) (lf 15369683030) (lf 13490069641) (lf 13490069641)) (lf 97318524493969) (lf 5973385299) (lf 3244315)) (node (lf 47832447049751) (lf 833265998702641304) (lf 12765570287405265141786) (lf 3424599)) (node (lf 6509830175) (lf 1745097) (lf 1876069) (lf 113259361976336)) (node (lf 58827831877675) (lf 5167996941) (lf 7315726385) (lf 15033172003))) (node (node (node (lf 1171471) (lf 16644833376) (lf 1171471) (lf 1171471)) (lf 12483723443) (lf 16443416725) (lf 3309863)) (node (lf 1269787) (lf 103366643826858) (lf 68725718605853) (lf 3342691)) (node (lf 417827) (lf 13893181639) (lf 1612345298024710182) (lf 10201096216)) (node (lf 3288703019) (lf 44535523139599) (lf 8389566549) (lf 128654538260526))) (node (node (lf 82209907429036952849072140) (lf 1499191) (lf 972895731106496662) (lf 3391803)) (node (lf 1286173) (lf 103916399665309) (lf 123709890928797) (lf 3539313)) (node (lf 10847144912192706764834) (lf 99135754527527676485877768) (lf 1117020815994978472) (lf 10469531676)) (node (lf 15906349229) (lf 53331750412361) (lf 1711436585663037500) (lf 113262180548666)))) (node (node (node (node (lf 1368201) (lf 117661569302606) (lf 1368201) (lf 1368201)) (lf 3288719405) (lf 5839167571) (lf 3416479)) (node (lf 99516339658901) (lf 3825655849) (lf 136903762026649) (lf 3162443)) (node (lf 86441664369572614550798350) (lf 1441185969646010416) (lf 12986944728738600517664) (lf 3441023)) (node (lf 12416524455) (lf 120410416455883) (lf 68726792478765) (lf 827422))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 97318323159184) (lf 7852466261) (lf 3359007)) (node (lf 14429905047) (lf 33539064487979) (lf 120960977617098) (lf 3391835)) (node (lf 2214797329) (lf 1876181) (lf 958565) (lf 9664503824)) (node (lf 58827831861259) (lf 14027432139) (lf 202317388120112) (lf 2031651))) (node (node (node (lf 43433863553039) (lf 15704342629) (lf 43433863553039) (lf 43433863553039)) (lf 4094107701) (lf 48934106488855) (lf 3326251)) (node (lf 32437673615379) (lf 102816283967642) (lf 53332555702301) (lf 3309929)) (node (lf 1417385) (lf 127008023109831) (lf 127558852821158) (lf 123155503644696)) (node (lf 4094042157) (lf 12322848423588720623630) (lf 1135041811574325428) (lf 12214362166))) (node (node (lf 114910844559501) (lf 30239992635415) (lf 53332287348821) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 139100906021021) (lf 6510338139) (lf 3473779)) (node (lf 12282306727) (lf 14564335817) (lf 1630362445917470794) (lf 123155772080156)) (node (lf 26941189349415) (lf 5436465169) (lf 16980353213) (lf 12483076154)))) (node (node (node (node (lf 1630351) (lf 15369617486) (lf 1630351) (lf 1630351)) (lf 3288719377) (lf 5839151123) (lf 3547567)) (node (lf 1237015) (lf 11511025036863824265240) (lf 9150593986187843240136) (lf 3359055)) (node (lf 18144022470681) (lf 1441184869865881632) (lf 15101305041) (lf 83572547584016)) (node (lf 15637815465) (lf 119860593524939) (lf 110016824868412175078228012) (lf 2031646))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 3959857203) (lf 14564368595) (lf 3522847)) (node (lf 101715631349911) (lf 94902964506261946789871642) (lf 120410617757850) (lf 3318163)) (node (lf 88521223381137) (lf 56630151028807) (lf 2007269) (lf 16644177936)) (node (lf 102816082665643) (lf 14832771277) (lf 7852548147) (lf 11677491246))) (node (node (node (lf 43433863667727) (lf 16912449637) (lf 43433863667727) (lf 43433863667727)) (lf 12416622771) (lf 12617996333166656798742) (lf 3162419)) (node (lf 50031738740763) (lf 4094124061) (lf 123709890978005) (lf 3457387)) (node (lf 1876141) (lf 1646665) (lf 7047274569) (lf 128653061865496)) (node (lf 11879686315) (lf 114363102478534) (lf 136904835801273) (lf 123157516910646))) (node (node (lf 7674566190327676371080) (lf 11437260579116744491030) (lf 53332287234073) (lf 3522881)) (node (lf 121508719730837) (lf 516151) (lf 6376087639) (lf 3309941)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 130307900334283) (lf 128653330300956)) (node (lf 11142112670088899674150) (lf 53331750363153) (lf 2072825) (lf 16644522042)))) (node (node (node (node (lf 891803995751956616) (lf 138552290541646) (lf 891803995751956616) (lf 891803995751956616)) (lf 3288670225) (lf 14363033811) (lf 3244303)) (node (lf 47832447000599) (lf 136901614297257) (lf 51133398212635) (lf 3162451)) (node (lf 2214846489) (lf 811075) (lf 7181492323) (lf 95667175669776)) (node (lf 8560118009301034123400) (lf 1679437) (lf 1135037413930598604) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 15033213024) (lf 95118293082253) (lf 95118293082253)) (lf 3959840787) (lf 14832836821) (lf 3260709)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 68725987057755) (lf 3514795)) (node (lf 123156108116112) (lf 12027736546106405347394) (lf 56631493189671) (lf 10200834072)) (node (lf 102266259734699) (lf 15906480269) (lf 203417436569650) (lf 123156980039726))) (node (node (node (lf 13892722831) (lf 138553901154406) (lf 13892722831) (lf 13892722831)) (lf 12685090997) (lf 119311441649815) (lf 3424567)) (node (lf 120409073885339) (lf 8389107765) (lf 121510733455517) (lf 3375473)) (node (lf 30239724216359) (lf 5973352521) (lf 136904835915945) (lf 10469269532)) (node (lf 12685025453) (lf 113813011087502) (lf 68727329366077) (lf 128655075131446))) (node (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 119311441764505) (lf 3227973)) (node (lf 8117414157133615939724) (lf 4228341791) (lf 6376054815) (lf 3187075)) (node (lf 3288670247) (lf 58829979623499) (lf 129758144512170) (lf 11677319198)) (node (lf 97318524510351) (lf 123709085573321) (lf 3162371) (lf 14630469699))))) (node (node (node (node (node (lf 1161964990027153418) (lf 15704342595) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96768768655502) (lf 1008921229187940496) (lf 3293443)) (node (lf 5570256915) (lf 100617260679318) (lf 119311441666201) (lf 3293511)) (node (lf 18144022421519) (lf 4094107681) (lf 53332555735073) (lf 3359103)) (node (lf 3825541129) (lf 99739700883462732043010058) (lf 8389501035) (lf 14362001438))) (node (node (node (lf 11342651529) (lf 126458199326806) (lf 11342651529) (lf 11342651529)) (lf 97318457409704) (lf 6241820755) (lf 3277083)) (node (lf 12282175639) (lf 1116994424628740264) (lf 121510733439179) (lf 3490135)) (node (lf 2214830105) (lf 1876169) (lf 827491) (lf 117657408552976)) (node (lf 32438747488267) (lf 6241787981) (lf 7315529777) (lf 1876003))) (node (node (node (lf 17043571204107) (lf 138553498501216) (lf 17043571204107) (lf 17043571204107)) (lf 1482805) (lf 1761367) (lf 3162411)) (node (lf 32437673631771) (lf 103366643826842) (lf 68725987057749) (lf 3424615)) (node (lf 811043) (lf 127008023060679) (lf 128108608643271) (lf 113259898847256)) (node (lf 4094009387) (lf 44535523106831) (lf 8389566517) (lf 16644423726))) (node (node (lf 82209907429036952849072136) (lf 31339772796967) (lf 118761685827734) (lf 3506491)) (node (lf 33537051025421) (lf 139100906021045) (lf 123709890863261) (lf 3359091)) (node (lf 100617059377319) (lf 14027399367) (lf 1925227) (lf 113260167282716)) (node (lf 15906218125) (lf 5436465225) (lf 1711436585662906428) (lf 117660227125306)))) (node (node (node (node (lf 1630345) (lf 119860592590926) (lf 1630345) (lf 1630345)) (lf 3288719405) (lf 6107603027) (lf 3449251)) (node (lf 117108525703317) (lf 3825655833) (lf 123709622395033) (lf 3195211)) (node (lf 86441664369572614550765582) (lf 1441185969646010400) (lf 12986944728738600452128) (lf 3473791)) (node (lf 15637749927) (lf 129206509478091) (lf 8389501005) (lf 1875998))) (node (node (node (lf 1812045835) (lf 123159932829786) (lf 1812045835) (lf 1812045835)) (lf 1466419) (lf 5973385237) (lf 3408159)) (node (lf 117659959230615) (lf 33539064487963) (lf 120960977617050) (lf 3490139)) (node (lf 53328528744465) (lf 125358554317000) (lf 1876195) (lf 15369109520)) (node (lf 90067113590792198824411146) (lf 14832738507) (lf 202317387923504) (lf 16912449571))) (node (node (node (lf 25840603750411) (lf 15705350250) (lf 25840603750411) (lf 25840603750411)) (lf 3825639445) (lf 47834326425623) (lf 3359023)) (node (lf 50029859659795) (lf 1548349) (lf 68725987057693) (lf 3342697)) (node (lf 1482921) (lf 14430101703) (lf 127558852591782) (lf 10201374744)) (node (lf 3288702989) (lf 12322848423588720590862) (lf 16712016089) (lf 113261912113206))) (node (node (lf 114910844559497) (lf 11437260579666835947558) (lf 53332287348809) (lf 3408193)) (node (lf 103914386186389) (lf 1135011022429913260) (lf 6510338135) (lf 3506547)) (node (lf 127005875314855) (lf 15638077641) (lf 1630362445917470762) (lf 10469810204)) (node (lf 26941189349391) (lf 6510223437) (lf 1139544861982818492) (lf 15369453626)))) (node (node (node (node (lf 1368215) (lf 126457662455886) (lf 1368215) (lf 1368215)) (lf 401455) (lf 102157552558725185994768402) (lf 3383707)) (node (lf 17044108140563) (lf 101717107974297) (lf 9150593986187708924056) (lf 3457359)) (node (lf 2214846493) (lf 581699) (lf 15101206689) (lf 85771570872336)) (node (lf 12416524425) (lf 128656686547147) (lf 139104127639757) (lf 16912449566))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 14832804051) (lf 3178789)) (node (lf 119307280490633) (lf 11584834534455804051498) (lf 1810525) (lf 3375457)) (node (lf 123705863938193) (lf 56630687899719) (lf 1892455) (lf 138548129792016)) (node (lf 129204361732267) (lf 15906513101) (lf 7852417075) (lf 113261375242286))) (node (node (node (lf 9961593097067841052682) (lf 16913309820) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 12685058227) (lf 12617996332616565440534) (lf 3277107)) (node (lf 85231410240267290920763402) (lf 8389107771) (lf 123709890977997) (lf 3539307)) (node (lf 1876149) (lf 5436416071) (lf 7047274537) (lf 16644243480)) (node (lf 12684992683) (lf 936862535504150670) (lf 1121530463204868280) (lf 12214640694))) (node (node (lf 7674638247921714299016) (lf 101717107957927) (lf 12691760790363645214744) (lf 3547567)) (node (lf 6936696433977169445004) (lf 516143) (lf 6376087631) (lf 3342709)) (node (lf 15503581351) (lf 1663051) (lf 130307900137643) (lf 16644276252)) (node (lf 11142112670088899674126) (lf 6510223377) (lf 2072801) (lf 138550948364346)))) (node (node (node (node (lf 1188972293469110281) (lf 119861129461846) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 401449) (lf 14631469267) (lf 3457297)) (node (lf 30238650327059) (lf 136901614297241) (lf 12765570287955625001034) (lf 3342675)) (node (lf 53328528793625) (lf 630857) (lf 106993846205060452603936802) (lf 100065222246416)) (node (lf 1400875) (lf 5436448843) (lf 1135037413930598572) (lf 13825064995))) (node (node (node (lf 112710479126669) (lf 15369764960) (lf 112710479126669) (lf 112710479126669)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3309861)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 53332555816989) (lf 3539297)) (node (lf 123156108083344) (lf 12027736550504451858498) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 128654538801323) (lf 8707854109071898132620) (lf 203417436438578) (lf 11677769774))) (node (node (node (lf 113811198713999) (lf 16644915306) (lf 113811198713999) (lf 113811198713999)) (lf 12416622741) (lf 118211661586583) (lf 3522871)) (node (lf 12483526811) (lf 4094009373) (lf 139103053766861) (lf 3457393)) (node (lf 56628003282983) (lf 7047094345) (lf 1117020816129425608) (lf 95667980976156)) (node (lf 11879686285) (lf 1712209) (lf 68727329235005) (lf 16644489270))) (node (node (lf 1812127763) (lf 101167352135846) (lf 123709622509769) (lf 3293509)) (node (lf 8117414155484147122316) (lf 4228309039) (lf 6375989279) (lf 3219847)) (node (lf 3825541159) (lf 58829979639883) (lf 129758144315562) (lf 12214255646)) (node (lf 96218744414351) (lf 114912858284177) (lf 3187075) (lf 15033172035))))) (node (node (node (node (node (lf 1171593) (lf 2031683) (lf 1171593) (lf 1171593)) (lf 96218677297294) (lf 1728595) (lf 3326211)) (node (lf 5570453523) (lf 1515577) (lf 136903762043033) (lf 3342663)) (node (lf 17044242358287) (lf 4094042145) (lf 53332287299617) (lf 3383707)) (node (lf 7046897705) (lf 99740291179273090748661770) (lf 7315742797) (lf 14630469662))) (node (node (node (lf 13490135177) (lf 128657222615126) (lf 13490135177) (lf 13490135177)) (lf 97318457409680) (lf 7852433491) (lf 3375389)) (node (lf 14429659287) (lf 1116994424494424216) (lf 121510733373595) (lf 3211609)) (node (lf 2214830097) (lf 1745101) (lf 860261) (lf 119856431841296)) (node (lf 58827831894059) (lf 5436448781) (lf 7047094321) (lf 15435874339))) (node (node (node (lf 25840603766799) (lf 15435874405) (lf 25840603766799) (lf 25840603766799)) (lf 3825639475) (lf 48934106587207) (lf 3244331)) (node (lf 50029859676187) (lf 103366643761306) (lf 53332555767837) (lf 3457383)) (node (lf 368681) (lf 14430052551) (lf 127008828350631) (lf 117657945423896)) (node (lf 3020251149) (lf 43435743043599) (lf 13724936101521842143284) (lf 138550143057966))) (node (node (lf 82209907429036952849055752) (lf 31339772796951) (lf 118211594469526) (lf 3522875)) (node (lf 85835946946058649289785356) (lf 103916399599773) (lf 139103053717661) (lf 3391859)) (node (lf 11745435815) (lf 14564270279) (lf 59930565173323) (lf 117658213859356)) (node (lf 8707709976289488486540) (lf 6510223439) (lf 1711436585126035516) (lf 119859250413626)))) (node (node (node (node (lf 1237135) (lf 123159127523406) (lf 1237135) (lf 1237135)) (lf 3288719401) (lf 6107619411) (lf 3482023)) (node (lf 116560313385109) (lf 3825639449) (lf 136904298930329) (lf 3244363)) (node (lf 86441664369572064459407374) (lf 1441185969645944864) (lf 12986944728738332016672) (lf 3506559)) (node (lf 12416589993) (lf 129207314784459) (lf 8389500973) (lf 15435874334))) (node (node (node (lf 1812062219) (lf 14630559834) (lf 1812062219) (lf 1812062219)) (lf 32439284441139) (lf 7852499029) (lf 3473695)) (node (lf 1253401) (lf 33539064422427) (lf 120960977551514) (lf 3244381)) (node (lf 6509830169) (lf 1630279) (lf 1908965) (lf 126453501706256)) (node (lf 90068884478223274941366282) (lf 15906480331) (lf 202317119488048) (lf 100067235512366))) (node (node (node (lf 43432789794827) (lf 2031717) (lf 43432789794827) (lf 43432789794827)) (lf 7852204085) (lf 12617996333166656897094) (lf 3457327)) (node (lf 32437673615371) (lf 4094124085) (lf 105180088500219139439820828) (lf 3359083)) (node (lf 1876137) (lf 15503843527) (lf 127008761233574) (lf 15369175064)) (node (lf 7315267629) (lf 12322848423038629232654) (lf 16712016057) (lf 117659958689846))) (node (node (lf 114910844690577) (lf 11437260579666835947542) (lf 53332287348761) (lf 3473729)) (node (lf 121506572230797) (lf 1135011022027194524) (lf 6510338127) (lf 3178869)) (node (lf 15503532199) (lf 15638143177) (lf 1630362445917274154) (lf 15369207836)) (node (lf 26941189316623) (lf 53331750395921) (lf 778303) (lf 126456320278586)))) (node (node (node (node (lf 1630359) (lf 128656685744206) (lf 1630359) (lf 1630359)) (lf 3288719377) (lf 120410953392339) (lf 3178761)) (node (lf 30238650343447) (lf 136901614297269) (lf 1794139) (lf 3490127)) (node (lf 53328528793629) (lf 614467) (lf 1013430876934635680) (lf 9663922192)) (node (lf 15637881001) (lf 128657491853515) (lf 139104127639725) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 16644784218) (lf 5033385995) (lf 5033385995)) (lf 3959873587) (lf 16443416787) (lf 3195173)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 53332555817045) (lf 3408225)) (node (lf 123705863905425) (lf 56630687948871) (lf 57731273482311) (lf 85772107743256)) (node (lf 129205167038635) (lf 14027432077) (lf 6644457523) (lf 117659421818926))) (node (node (node (lf 9961593105863934074890) (lf 128658296356966) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 12148170901) (lf 119311441748167) (lf 3309875)) (node (lf 85232590831888008332066826) (lf 68723570860061) (lf 123709890977949) (lf 3244397)) (node (lf 125356406571176) (lf 5973286983) (lf 13282128667113555558440) (lf 138548666662936)) (node (lf 11611234445) (lf 114363102478478) (lf 2072701) (lf 15369420854))) (node (node (lf 7674638256168252850316) (lf 101717107957911) (lf 123709622509781) (lf 3178821)) (node (lf 8117288054694580748428) (lf 516127) (lf 6376087583) (lf 3252619)) (node (lf 15503646887) (lf 50033081294923) (lf 129207851638955) (lf 138548935098396)) (node (lf 11142112670088899641358) (lf 123709085573325) (lf 2040033) (lf 13825065027)))) (node (node (node (node (lf 10268844169) (lf 123159664394326) (lf 10268844169) (lf 10268844169)) (lf 401425) (lf 14631485651) (lf 3490065)) (node (lf 47830836371475) (lf 136901614280857) (lf 12765570287955625000986) (lf 3359063)) (node (lf 2214846481) (lf 11953940565911115726914) (lf 15436906723) (lf 102264245534736)) (node (lf 32438747504683) (lf 6241755211) (lf 1067481769849749676) (lf 14362001443))) (node (node (node (lf 112161729937549) (lf 126458870415456) (lf 112161729937549) (lf 112161729937549)) (lf 102816619602099) (lf 14564368533) (lf 3326245)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 68725718605909) (lf 3162467)) (node (lf 319523) (lf 118211393167559) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 128655344107691) (lf 1695823) (lf 203416228479026) (lf 15369355310))) (node (node (node (lf 13892968591) (lf 138554169589866) (lf 13892968591) (lf 13892968591)) (lf 12685058197) (lf 118761685926086) (lf 3211577)) (node (lf 14631010459) (lf 8389107757) (lf 121510733389981) (lf 3482023)) (node (lf 56628540203047) (lf 7047159881) (lf 1117020816129425576) (lf 100066027552796)) (node (lf 15906250925) (lf 53331750412365) (lf 68726792364093) (lf 138550679928886))) (node (node (lf 3422740499) (lf 101167352135830) (lf 136904298930391) (lf 3342661)) (node (lf 8117414157133615890572) (lf 4228309023) (lf 1843297) (lf 3375485)) (node (lf 7046766631) (lf 50033081278475) (lf 1062978719843958954) (lf 12482723870)) (node (lf 792729753094504590) (lf 123709085573265) (lf 3195139) (lf 827459))))) (node (node (node (node (node (lf 1237129) (lf 16912449603) (lf 1237129) (lf 1237129)) (lf 1450033) (lf 50033618231379) (lf 3350935)) (node (lf 10182981059645284720658) (lf 3825655861) (lf 123709622493337) (lf 3424585)) (node (lf 86441664369572614550798358) (lf 3825606689) (lf 12986944728738600517712) (lf 3408255)) (node (lf 11879653543) (lf 99740291233316286277107722) (lf 7315742765) (lf 15033171998))) (node (node (node (lf 92919001391241) (lf 16644751446) (lf 92919001391241) (lf 92919001391241)) (lf 97318457376912) (lf 6241853525) (lf 3490077)) (node (lf 118209782161559) (lf 1531963) (lf 120410684874907) (lf 3359067)) (node (lf 6509830173) (lf 1876173) (lf 893029) (lf 123154966773776)) (node (lf 58827026554891) (lf 7315628109) (lf 202317388120144) (lf 15704342563))) (node (node (node (lf 43432789811215) (lf 15436914790) (lf 43432789811215) (lf 43432789811215)) (lf 7852171315) (lf 48934106587159) (lf 3309867)) (node (lf 50031738724379) (lf 846779546229620890) (lf 68725987057741) (lf 3178857)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 127558852821190) (lf 119856968712216)) (node (lf 7315234859) (lf 12322848423588720623686) (lf 1117027413064843444) (lf 102266795671606))) (node (node (lf 114908697043081) (lf 31339772698647) (lf 1777753) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 139103053652125) (lf 3424627)) (node (lf 127005338443943) (lf 15638012103) (lf 58830516477995) (lf 119857237147676)) (node (lf 1433647) (lf 53331750412305) (lf 16980484285) (lf 123157785346106)))) (node (node (node (node (lf 1368207) (lf 13825253454) (lf 1368207) (lf 1368207)) (lf 3288719401) (lf 50033618214931) (lf 3514795)) (node (lf 116560313417877) (lf 3825541145) (lf 136903761928345) (lf 3342667)) (node (lf 1318945) (lf 1441185969377509408) (lf 15101305049) (lf 3539327)) (node (lf 11879653513) (lf 129207314800843) (lf 7315497005) (lf 15704342558))) (node (node (node (lf 2885804043) (lf 15369715802) (lf 2885804043) (lf 2885804043)) (lf 3691421747) (lf 6241820693) (lf 3490079)) (node (lf 48932092846103) (lf 32439015923739) (lf 990912328639266970) (lf 3342685)) (node (lf 6509830161) (lf 47834058006599) (lf 1941733) (lf 128652524994576)) (node (lf 90068884532266470469812234) (lf 13758980237) (lf 7852548179) (lf 102266258800686))) (node (node (node (lf 43433863536651) (lf 2031845) (lf 43433863536651) (lf 43433863536651)) (lf 7852236853) (lf 12617996333166656897046) (lf 3522863)) (node (lf 50029859659787) (lf 4094124077) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 1482925) (lf 15503909063) (lf 1908841) (lf 126454038577176)) (node (lf 7315365933) (lf 114912858300615) (lf 16711884985) (lf 119858981978166))) (node (node (lf 6493974569610265067656) (lf 11437260579666835849238) (lf 53332287332377) (lf 3506497)) (node (lf 121506572181645) (lf 516155) (lf 6510338079) (lf 3277173)) (node (lf 12282355879) (lf 15638012041) (lf 1630361895557480490) (lf 126454307012636)) (node (lf 25841409253391) (lf 6510223433) (lf 25636356158) (lf 128655343566906)))) (node (node (node (node (lf 1630375) (lf 16644685902) (lf 1630375) (lf 1630375)) (lf 401453) (lf 119861130461395) (lf 3211535)) (node (lf 47830836387863) (lf 101717107875993) (lf 51133398278171) (lf 3539279)) (node (lf 18144022437905) (lf 680003) (lf 1859683) (lf 9663963152)) (node (lf 15637749897) (lf 128657491869899) (lf 130307900154029) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 3691405331) (lf 14295916693) (lf 3227941)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 53332555817037) (lf 3490145)) (node (lf 123156108116120) (lf 12027664488512367419458) (lf 57731273482279) (lf 10200793112)) (node (lf 129205167055019) (lf 15906611405) (lf 203417436569682) (lf 119858445107246))) (node (node (node (lf 11745239183) (lf 16644882534) (lf 11745239183) (lf 11745239183)) (lf 16443154611) (lf 119311441748119) (lf 3359031)) (node (lf 85232590957988797898440714) (lf 4094074909) (lf 139103053766869) (lf 3285391)) (node (lf 1368103) (lf 7047028807) (lf 136904835915977) (lf 10469228572)) (node (lf 15906218155) (lf 114363102445710) (lf 68727329366109) (lf 126456051843126))) (node (node (lf 7674638256168252850312) (lf 100617327796375) (lf 136903762043093) (lf 3195205)) (node (lf 8117414157133615939732) (lf 4228341815) (lf 6376054863) (lf 3449251)) (node (lf 1384489) (lf 58829174317131) (lf 129758144512202) (lf 286750)) (node (lf 11142112669538808283150) (lf 114912858316945) (lf 16913465568) (lf 14362001475)))) (node (node (node (node (lf 11342585993) (lf 14362124374) (lf 11342585993) (lf 11342585993)) (lf 97318524526737) (lf 1744981) (lf 3178773)) (node (lf 47832446984211) (lf 136901614182553) (lf 12765570287955624935450) (lf 3408215)) (node (lf 53328528793617) (lf 1679561) (lf 15705342179) (lf 9664225296)) (node (lf 58827026571307) (lf 7315497035) (lf 1135037413527748780) (lf 14630469667))) (node (node (node (lf 112161730035853) (lf 128657893703776) (lf 112161730035853) (lf 112161730035853)) (lf 12215287987) (lf 14832803989) (lf 3162407)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 68725718605901) (lf 3309923)) (node (lf 352291) (lf 127007486189767) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 1417261) (lf 44535523139655) (lf 2007157) (lf 126455514972206))) (node (node (node (lf 113261375783055) (lf 16913465468) (lf 113261375783055) (lf 113261375783055)) (lf 16443154581) (lf 118761685926038) (lf 3359035)) (node (lf 14631256219) (lf 8389107741) (lf 139103053766813) (lf 3506545)) (node (lf 10847144907794660253730) (lf 5973286921) (lf 1049465172316979368) (lf 102265050841116)) (node (lf 12684992653) (lf 5436465229) (lf 1711436585663037532) (lf 12482797626))) (node (node (lf 5570224147) (lf 828762948696850582) (lf 123709622509721) (lf 3162439)) (node (lf 18144022454295) (lf 4228243487) (lf 53332555800657) (lf 3391869)) (node (lf 3825606697) (lf 58829174300683) (lf 129207784521898) (lf 548894)) (node (lf 96768768688294) (lf 123709085556881) (lf 3227907) (lf 1876035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218639382150f71 0x218e10e82130e31 0x21961f284ed078d 0xf52433c3690655) (w 0x18a2434c3d906c6 0x21ae33486298e0a 0x41a436c7050cd1 0x484437c2f501a2)) (q (w 0x20d43c887f109d2 0x21ce1fb83d490e3 0x1844338487580b6 0x19ba43bc30f0ce3) (w 0x21e6317830f0c1e 0xc3a43dc0c10585 0x3443f3487d843a 0x2206241832a90ff))) (q (q (w 0x1eb2325c7050c95 0x1432441c2f305e2 0x1fb2442c12109de 0x1aca443c83101a2) (w 0x1c0c2f748898c52 0x1c14381488b8c26 0x223e2f7888d8d66 0x1c1432f48918a1a)) (q (w 0x22561f987149127 0x1504362c60d0d89 0x22661c784a8912f 0xf5a44dc18b0ac1) (w 0xea4433489d801a 0x1b62450c3d7113f 0x229638188a38e0a 0x229e1fb83fb0655)))) (q (q (q (w 0x1b52454c6110c61 0xc742c886790dea 0x187635c861c8b23 0x6dc10246d58dbe) (w 0x22b60ae81f09157 0x1b62457c16f0501 0x84c18748b18c96 0x22d638685ee9167)) (q (w 0x18c42f786110e1d 0x1de40db877c8c63 0x22e6048827c916f 0x22ee2a081570505) (w 0x22f61f9812b0a19 0x42245fc0a508c5 0x22841ec48c181a2 0x13a427787849143))) (q (q (w 0x20ac27a87869187 0x6940f948c39186 0x48408e8726918b 0x23260b9854a918f) (w 0x1942465c3fd07ad 0xb4c18446518df2 0xd8c1b48462919b 0x21ee165887a919f)) (q (w 0x1d9c3b1838f0ee1 0x183432681f491a3 0x227e218889e91a7 0x2d246ac1710a91) (w 0xbbc18648d7852e 0x236e35c86b691b3 0x1b7434948dd8cde 0x1a5635c869491bf))))) (q (q (q (q (w 0x142a305c60b0cb1 0x1c1435346599112 0x1982470c6b31113 0x238e31586618e02) (w 0x18f418e86070cf9 0x239e1fc832a91cb 0x239a474c34907a1 0x1c242f748e789a6)) (q (w 0x136c1c484ac8e13 0x220623c888091d7 0x19b2476c60d0c99 0xa1413748d391a6) (w 0x23c61fa832a91df 0x195e33487050cad 0x23ce29185270ad1 0x1a72350c6f70d41))) (q (q (w 0x1b74385469d8e0a 0x7d4326c5ef0c9a 0x193e308864e91eb 0xcaa47bc1710505) (w 0x8d413848f989b6 0x23f634e86b291f7 0x18ba47fc7010dfd 0x197c15a460f8c1e)) (q (w 0x23ea309c6690c26 0x1bec31a42f785ee 0x552317c1470cba 0x19d418e465f9042) (w 0x2406429815491f7 0x181e0a386070c79 0x92e18e824b0cfa 0x182630486e50b75)))) (q (q (q (w 0x217a31ec2f10ef5 0x13ac3c349038be6 0x223c285490589f2 0x242646e830c920f) (w 0xad2485c1b70af5 0x234c186490d846a 0x243e382869091a7 0x1c0435449118d66)) (q (w 0xf5a34fc69f1227 0x237c3164915867a 0x10fc078808e8c5b 0x5c42a540f184ba) (w 0x245e0b88204887f 0x246616982d10ee9 0x17bc186886d0e05 0x217248dc2df0e07))) (q (q (w 0x1de248ec77105be 0x20d248fc2f505e6 0x205a490c79109ea 0x209a491c79109f6) (w 0x42a492c79109f2 0xa42493c2f510f2 0x1e0a317c84d0c5e 0x2416482881d09de)) (q (w 0x24a641e84ef0f19 0x20fa495c5190f1d 0x24ac277892d8a32 0x24c612a808e925f) (w 0x24ce3c584ef1075 0x1c3249ac4dd01e9 0x18c4085470d8d72 0xda41d48402926f)))))) (q (q (q (q (q (w 0x1b6a49cc3d707b2 0x1304415493b8c1a 0x167a49ec7691086 0x100a49fc52f0766) (w 0x1b324a0c321064a 0xd341eb46cd8e0a 0x2516108830e9287 0x1b9a4a3c4050961)) (q (w 0xea41ca46e78dee 0x1b8e38286e29293 0xa8a382c34b07ad 0xe4a151c149029e) (w 0x252e25584b10756 0x25363e7815d1061 0xf5a4a7c19506e1 0x964161495187b6))) (q (q (w 0x184c185495384a2 0x255637c85f88c27 0x255e0a380030c66 0x1b924acc19f034e) (w 0x17e400146e58e02 0x541eb45f98bf6 0x256e0e881bc8bf7 0x1d4a4aec23504d9)) (q (w 0x6943e1495f8516 0x184433249618fe2 0x19960ae85408c23 0xf6228ec52b0a39) (w 0x8542d64963871e 0x228c348496587e6 0x1836306866c8d23 0x228e27684ef0f01)))) (q (q (q (w 0x228c40684fb0f0d 0x259e461838f1147 0x1b6a4b4c19b0409 0x1b6e187860d8c1a) (w 0x25ae39b84ef0e91 0x25b63e884ef0ef5 0x23e24b7c2350b79 0x23e625484d789ae)) (q (w 0x1ee44b8c4ef0ef1 0x20fc277878e92e7 0x1b4636e86d092eb 0x25de0e981d90401) (w 0x171a4bcc1870401 0x1c04367497b84ae 0x25f621a84188d9f 0x7ca4bfc6110565))) (q (q (w 0x8544b288b19162 0x260628c882492cb 0x1a2234cc6f90d31 0xe0c33a86898df2) (w 0x13444734983863a 0x26161c784b091cf 0x179243ec5ed10f9 0xcf423149878b06)) (q (w 0x262e2c185aa9313 0xf62361c6f70d85 0x134c195498d8692 0x264626984a8931f) (w 0x264e009801708c9 0x118a4cac14f0451 0x227c231499788ea 0x11d423d832a913f))))) (q (q (q (q (w 0x266e1a584649333 0xcaa4cec22b0505 0x13444c7499f8866 0x89c0a4822489a3) (w 0x89e1e7845c844b 0x23c24d0c6d10ad9 0x22c42d548f187f2 0xc4aa86749163)) (q (w 0x8cc4ab4675863a 0x23940a34955845a 0x269621884189347 0x269e3d6828b0e75) (w 0x1432484c9090a11 0x1ae436f49a987e6 0x22fe44088be8dbf 0x1c6a4d5c38f07a1))) (q (q (w 0x26be3d689ad808a 0x26c627c8097020d 0x18aa2a2c5450a39 0x223c28449b38e02) (w 0x26d64898706911f 0x12e44dbc5ef0936 0xdf433a49b989d2 0xd8c2a549bb86ea)) (q (w 0xb7c18549bd86d6 0x15bc15785bc937f 0x270e2c185689383 0x23f622888fd0a19) (w 0x19d2354c9b30d51 0xcaa203c40f080e 0x127a243c48b090e 0x41a245c37b018a)))) (q (q (q (w 0x21024d9c2f90186 0xe424e2c8430be2 0x1d24e3c32b082a 0x11924e4c079000a) (w 0x12e424f49cb8692 0x25e64bc8204939b 0x17ba4e7c5f305d9 0x2c05b49d18e0e)) (q (w 0x1814333868e93a7 0x15da4eac003070a 0x275e1c585938b26 0x178235bc6df0d6d) (w 0x169a36fc2d90b86 0xc3a4ecc55107de 0x86c2d48185123e 0x23924edc6d90cd2))) (q (q (w 0x276c28481470852 0x1acc3dd87950f62 0x1f142ef83ef07d6 0x1f0a472c9710dfa) (w 0x239647289db8be2 0x142c47282d90bc9 0x1bf435987c512e2 0x25c616582c491cb)) (q (w 0x1cea4eec3e50b4d 0x1c3435149df8236 0x132c447470d8bde 0x5a414b828093c3) (w 0x279625c888e93c7 0x1bfe37f87010e0d 0xc72380c5df0bde 0x1bf42f0467d8cfa))))))) (q (q (q (q (q (q (w 0x26409688fc8e0f 0x1a8e35c86a291fb 0x1bfe2f786ff0bc9 0xae44f3c6110e1d) (w 0x19cc32d49e98bde 0x17bc136870f0cb7 0x117400a845e8ce7 0xf5400883d093d7)) (q (w 0x27be00683d893db 0x9c24f8c99b0696 0xf942d549f38cb6 0x9ec009827c93eb) (w 0x27e6050810693ef 0xa02452c8a50bdd 0x5414149fb831a 0x27fe0b5854893fb))) (q (q (w 0x152233cc6790639 0x1532500c547002e 0x226c2a64a03869a 0x3c1eb489b8a8e) (w 0x277e4ef8778940b 0xcac478838b13d9 0x26461c68990940f 0xc72504c18b0abd)) (q (w 0x13d42f7467b8cf6 0x283608a85089417 0x1aaa507c1210ef1 0x279c2f746ab8d72) (w 0x1a9e43686a693cf 0x15da436c0a104d9 0x279c15a4a118722 0x282c446850a9427)))) (q (q (q (w 0x26d424e488d8972 0xcd41e349b58bde 0x285619a88649417 0x42250bc34908b9) (w 0xcb41e54a19808e 0x24436e84630d26 0x1a4e2f789370e16 0x171a50dc28b061d)) (q (w 0x14c42e445c78a62 0x1676297859c8b93 0x156a2aec52d0ab9 0x14b42af455b8a5a) (w 0x158629685608abf 0x16622cfc52f0b3d 0x14bc2cd45998a5e 0x25ee298897a8b37))) (q (q (w 0xcea0d6c13f0359 0xc541c3433b8626 0xe1618a8384870f 0x6ba1c1c3150705) (w 0x14942aa41af827e 0x171629485c48aab 0x104a11dc1410475 0x4fc0d54413862e)) (q (w 0x58609e81608357 0xce20afc13d02bd 0xc4c19b43398626 0x146e0a1851a866f) (w 0x278a437c4f510dd 0x13a44e649e38146 0x233617788cc939b 0x18ba4fcc2fd13f1))))) (q (q (q (q (w 0xc544ea462f8f52 0x256609f895893ab 0x27924ddc3151375 0xc5c20349e589d2) (w 0x2236277888c880f 0xa47ec46d11f9 0x181400146038c06 0x17f62fe80028c0b)) (q (w 0xa2ffc5ff0005 0x18cc0a340038c02 0x18ce31a81468c03 0x51a31ac637028d) (w 0x18ec0a346378c72 0xc7633b831c828f 0x17ba1b0c68706c1 0x1c2c2f746398e1e))) (q (q (w 0xd8637b83608bdf 0x189a30dc6dd0c35 0x1be435e46278d72 0x19de37c867e8c77) (w 0x190a31fc6f90c7d 0x1bec34546438df2 0x17f637d85fc8cff 0xc72319c6fb0c65)) (q (w 0x1bd42ff431d8df6 0x18d637a86348bff 0xa33cc6f50cf1 0x1b5c31b40038dae) (w 0x1a0e35886828c6f 0x19ea301c6b10c05 0x199c324467b8d62 0x181633386048c93)))) (q (q (q (w 0x146e29183190a35 0x25ea28fc52b0a3d 0x13e44fc4667886a 0x1a2e19683d08d0f) (w 0x128422981050799 0x17bc48986a111be 0x282a358c9d10e12 0xb4418546b986f6)) (q (w 0xb0c0e981ba8d7b 0x222c33446d78592 0x1bd645285aa8dbb 0x27b237bc60d0b55) (w 0x18b408446f98712 0x1bee08487788c5b 0x17ba385c39507a1 0x1c3e3e089c30da2))) (q (q (w 0x42c4fcc09d0c09 0x287616e86069417 0x236250fc32f0ce9 0xc3a510c2d30c1a) (w 0x6542b04a238dba 0x1bde37b830c944b 0xf22513c6050d35 0x18b602383e90c5a)) (q (w 0x1bfa514c1a11345 0x1bd237fc7c10b06 0xdc1c146f58b06 0xb4c06c87ae9457) (w 0x26fe4df830b0eb6 0x41a516c4050955 0xc2a517c8b50c1e 0x1b741854a318ce2)))))) (q (q (q (q (q (w 0xc4633883109467 0x15fc51ac1d70b3d 0x2442314a378aee 0x28ee04c844e9473) (w 0x26ea45cc22b1171 0x19ec3644a3d865e 0x29061c784ac947f 0x27aa521c24104f5)) (q (w 0x129c4f64a45882a 0x16342c589a2948f 0x292e11585b89493 0x169a452c8a50b4d) (w 0x1a1419c4a4d8b06 0x3042564a4f8c0a 0xdcc2544a5186e6 0x1a5422983c7080a))) (q (q (w 0x294e38488b50d42 0x117a52ac38f146d 0xb4c3814a57880a 0xc3c30685ac94b3) (w 0x296e2fa87c28c1b 0x119252ec08d01f9 0xdec4db44658022 0x1394273832a936f)) (q (w 0x139e28b85bc89cb 0x117252fc12d0615 0xd0c2a34a618836 0xe8c1ce83c694c7) (w 0xf1c018860494cb 0xeb41c94a678796 0x29ae132823a94d3 0x19e633c86ad099d)))) (q (q (q (w 0x16e42db80850825 0xf1c01883868d5b 0xebc0384a6d8796 0x277e05289de94df) (w 0x29c61c687bd117d 0x15a2539c34f08c5 0x1b2a53ac3a7073a 0x21451346cb8c0e)) (q (w 0x2162db85b90d5a 0xb0a1a3c3470a99 0x132c5064a2781b2 0x283606c875b0ef2) (w 0xb1453bc253047d 0x19640834a798592 0x29ee334830e8cb3 0x264619284191321))) (q (q (w 0x295a53ec3350899 0xe4c2564a578122 0x137426c832a8727 0x15fc1db8a3489b3) (w 0x19140d64a358aee 0x1a2447d4a7f8c6a 0xcd41ce8a8194da 0x109c1f28a1508d6)) (q (w 0x28fe51f85549507 0x6041ae84c3098e 0x169c2d5850b0a1a 0x17bc45a893b11b6) (w 0x2a1e34885aa950b 0x902544c3e50a15 0x2a2e141828104a2 0x2742294a8d82ea))))) (q (q (q (q (w 0x11dc1954a8f8822 0x2a0c2854a918902 0x294c1e581030a1a 0x17bc46f8563066a) (w 0x294e1f288b511b6 0x23ec2dd82370bf1 0x2a423785d70f5a 0x10144ef850d0a16)) (q (w 0x29c422e84630e76 0x16ee1968331009a 0x119c39d811b0a19 0x165c0dc473b890a) (w 0x16da3d6c5770afe 0x1a2428d8a6d088a 0x11ac2eb88fb0c76 0x162c442850b08d2))) (q (q (w 0x2a1437388df11b6 0xf9438485ef116a 0x155c2a344458242 0x2194195832d13bf) (w 0x29c62bb8373071a 0x175c53885170109 0x1604026850b0986 0x1a4c37388df11b6)) (q (w 0x1c242f788b5150a 0x298a042c3e50a66 0x2a453946938aae 0x1ef4522808494c7) (w 0x1de43ca87b10f76 0x1ed43dc87c30f6e 0x152c0ba89a6810b 0x12b43388455137e)))) (q (q (q (w 0x22141c686bb0952 0x119c2e58a91090a 0x48422287b5010a 0x1ec43dd87bd07ca) (w 0x1edc2b187790f72 0x2163e185330f8a 0x111626184690a0d 0x123e24784890655)) (q (w 0x1edc3d887bb14a5 0xf242dd83c68b97 0x1e543d887bb06e6 0x154c10b86068b77) (w 0x1b7c2d385ab0cfa 0x1e543d887bb13b2 0x16042dd85768dbf 0x142c26184c70dbe))) (q (q (w 0x1c2437387c50242 0x24ec46f89d111fe 0xf9445a88db0bde 0x172c3da83e50e76) (w 0x1edc3bc87b90f86 0x1efc45a88db0a3a 0xec44334085810a 0x48428545bb8872)) (q (w 0x1ee41f288b511b6 0x2163bc80850966 0x2122e5c4190951 0x484542408593b6) (w 0x1b7e29987b10f76 0x1b7a39dc2d30615 0x1ef63e283e50b06 0x1f02433c2d311b1)))))))) (q (q (q (q (q (q (q (w 0x8c42dc47bd8f7a 0x192430381ab0b86 0x177a4d3c7950f76 0x269c33e84c30b82) (w 0x169c2d581c10aa6 0xdfc1bb89d90ad6 0x1eec38783e50b06 0x1bf436c85190f62)) (q (w 0x1b3c38486e71116 0x1ef43df87c113a2 0x2143bc87b90f8a 0x164a042c7c30be2) (w 0x8fc1604593871a 0x1ef61b985ca8bbf 0x1a3a4d3c5a30bc9 0xf2c536804d0c0a))) (q (q (w 0x6aa4dfc335151e 0x16da522c6010c86 0x212529c7090dce 0x142a042c7c30bea) (w 0x29c644586b3141e 0x2143e284b907ca 0x9c05e40858f72 0x1f0c2f88084804f)) (q (w 0x288651085ac810b 0x15e2042ca5b0109 0xdcc2be4a838a2e 0x2a1616989088afb) (w 0x1c36386840d14f9 0x12a253ec095020d 0xcaa549c3b7075a 0xf945264a958762)))) (q (q (q (w 0x2a6601c806e952f 0x26e422683730d15 0xc942e54a9b881a 0x172a54eca55146a) (w 0x3fc3bc4a9f8862 0x141c1ed8a9a9543 0x222c45a86b30d46 0x2a8e1a485469537)) (q (w 0x2262552c0371305 0x10437d4aa78862 0x2aa61c485ca8df7 0x1ee42338a0f111d) (w 0x2ab60eb81b89557 0x2abe1a5889d08c5 0x2ac647d86890709 0xf441968aa108a5))) (q (q (w 0x16f412385c49543 0x11b451d4ab38b6e 0x2ad602c83d49477 0x2aba55bc3251551) (w 0x222c359850b07b6 0x1ee404287b3141e 0xfac5584aab9556 0x127455080350a16)) (q (w 0x11ac23486b306e6 0x222c4dc86a11226 0x1eec38489d11536 0x103404287b30f62) (w 0x2a8614285d29537 0x158c54d4ab98b7e 0x239254dc5f10f8a 0x160c44582dd141e))))) (q (q (q (q (w 0x2a6c37fc7c10dfe 0xf62472c5f10f8a 0xf6c5384a9b869a 0x1edc55587b511ca) (w 0xf6c48348e58f72 0xfcc55a871894e3 0x1ecc44586b30a16 0xe3c54e4719810a)) (q (w 0xe3c5078718953b 0x1f1238cc0850f66 0x29c438c46ff8dfe 0x17c447286ff141e) (w 0x2c05d46ff8f72 0x30437d4719802a 0x239626c84ac8df7 0x2982538c3390899))) (q (q (w 0x2a9a555c321067a 0xcfc1e84aa78872 0x2aee33385ea956b 0x1bee1c786fb0959) (w 0x12b255ec38f13d9 0x291e1c78899148e 0xcda55fc3491409 0x1f0a560c31d0d02)) (q (w 0x86c30346ff8dfe 0x28408547c3842e 0x2b161b983d49587 0x21ca563c12113c9) (w 0xe2c1e848738716 0x21de43b86ba9593 0x2b2e18f83250921 0x267a566c0a110dd)))) (q (q (q (w 0x194c11d499f8756 0x2b3e11585bc8ca7 0xf6c2d386b70a19 0x2a8c2a6854f157e) (w 0x276455246b78692 0x1c3c367893b0ad6 0x1eec28c89d10bde 0x1f042c180850f62)) (q (w 0x1a8419c84508e1f 0xc40844aa58e12 0x2afe0d480cd0ada 0x23ec33b89f91549) (w 0x130c27f83ef0cfa 0x22a437d4aa5898e 0x14341a586bb07b2 0x12cc523838f07b6))) (q (q (w 0x1ee437f84b90f6e 0x1efa37dc0850f66 0x147c38785830d6e 0x2143d986fb0f82) (w 0x1bfc25c84c70986 0x1eb452a46b78f72 0xf640068a730a3a 0xe3c25680d90696)) (q (w 0x118c009854c8df7 0x147c38787bf0692 0x12cc35b84670df6 0x132c3ad84c70986) (w 0x1bfc3e284b90f6e 0x1ade04287b30f72 0x14744a080591535 0x291c1c78a9d0b96)))))) (q (q (q (q (q (w 0x11345068a2c8df7 0x2afc33b83390f5e 0x14341f78aa511f6 0x12cc3ca87b10f76) (w 0x12e43db84c70986 0x160c04287b90dfe 0x1a8c307888b0d66 0x1d6e4e886cf116a)) (q (w 0x1efc3ad84ff0dbd 0x1bec3e0870f0b06 0x2143d986b70f6a 0x1edc26384c30966) (w 0x1f143dc86ff0972 0x1ade0d4856e810b 0x280a042c0850ef1 0xd342a546df82ea))) (q (q (w 0x10c420d46fb82ea 0x1c1602c87048dff 0x226a042c9db0109 0x118a387c54706da) (w 0xcfc4ef475b8026 0x1e561d9832a8ef3 0x2123d7c40d089d 0x1132042c7b9141e)) (q (w 0x296c04247b3881a 0x1ede115827a810b 0x28523dcc611056d 0x17d43e847bb86e6) (w 0x17c43ed47bf8fb6 0x118a3e2c7dd0f83 0x190c0d749db8696 0xba43ae49df8c02)))) (q (q (q (w 0x283625c84bb0fba 0x92a507c4b91509 0x5fc0e583a50856 0x118a073c0e901ce) (w 0x17d43ed41cb88fe 0xe960db82c88497 0x80a215c5f10fb9 0xfdc1ca4a2d8026)) (q (w 0x132c2f24a4787b2 0x10c44504a5b8b46 0x2a164cd834b08c6 0x1812552c3e50f95) (w 0x178a55fc0c9019a 0x2b4616c830b049a 0x826104820d0c01 0x2b4e06580cf0c05))) (q (q (w 0x2b5627184e10655 0x2b5e166828d0615 0xb221c5c38b10e9 0xb1256cc2c504a6) (w 0x15c1014adb81b2 0x2b7e0db82c495bb 0x2752570c431082d 0x5c10249d58062)) (q (w 0x263e21c898e95c7 0x256e101895b0409 0x1a7e250869f0899 0x15fc2bc83ad0721) (w 0x2b9e48883c895cb 0x1c2574c2f51169 0x77c01e4aeb8016 0x118a576c0f501ee))))) (q (q (q (q (w 0x1d22577c2810b9e 0x2bc61458841090a 0xe24579ca910f21 0x24cc48288c31146) (w 0x153257bc4ef15eb 0x66c4b24af98a3e 0x147c2a783b30af6 0x152c38a89730656)) (q (w 0x17420a88cf0a9a 0x27c4006800f00b2 0x23a41a483d90082 0x228c48289330bda) (w 0x1e524b2c4ef1186 0x2bee4d58577119e 0x5744b68aef0f21 0x1c544b9821503ea))) (q (q (w 0x104007805900ba 0x259449485ed07b2 0x241445184ef0696 0x26764ce896c95fb) (w 0x267257fc2cb0619 0x1b8c0fa85bd02ba 0x17b437086d90c9e 0x2c062f88790933b)) (q (w 0x1b644ba898b0f26 0x1474325821515f6 0x1c544b9896515fa 0xf641ed805900ba) (w 0xd2c4cd841513da 0x230c45189051266 0x10e44f549658f0e 0x230c19584150952)))) (q (q (q (w 0x117257ec933120a 0x2bf41e78af795ee 0xcac20a87871146 0xfec46189051266) (w 0xf4a1fbc8a307ee 0x12aa57ec34b00b2 0xfdc3824b0389ae 0x24121fbc8a3120a)) (q (w 0x2bcc1b84b058152 0x2bdc48243718a9e 0x228c4f8890495e7 0xd2c3c38af313e3) (w 0x2412579c9051146 0x174a57bc8a30696 0x2ae42db4b078b7e 0x1b6433886e310fa))) (q (q (w 0x4bc10e898b0dc2 0xfcc1958a9106d6 0xf64006896490fb 0x21f41c489659146) (w 0x1c543c388a31266 0x1054202879307ee 0xf4243ec9051186 0x2c2646188a30712)) (q (w 0x1b344e1837307a1 0xfcc45185a70db2 0x160c3c383f70e2a 0xfdc003837087ef) (w 0x2c241958a9108c6 0x1e4420a893310fa 0x230c49789750f26 0x24141a58af3120a))))))) (q (q (q (q (q (q (w 0x24fc4d543719146 0x15dc2bf81d715ee 0x259c46188a30a3a 0x1a321b8c53306e2) (w 0xe0c12383f78c6a 0x228c1a589648c6b 0xdc658083708d1b 0x147c2a68af50eb5)) (q (w 0x24141b8878d0692 0x241434688a312ce 0xe24548884086e3 0x13bc22e89f10d1b) (w 0x241445188c306e2 0x81c57f487d9266 0x25962f682030586 0x228c482834b10f9))) (q (q (w 0xdc427789c490fb 0x69c0cf863493e3 0x270c2de85b702b6 0x1b3437181f503e6) (w 0x262c37086d90c9e 0x2bec4ba892f13e2 0xef42f685330a3a 0x10143d08839092a)) (q (w 0xe641ed804108ae 0x129c1e883690656 0x17402c886112e6 0x24cc46184151142) (w 0x228c43e890508aa 0x7ca31ac37109de 0x15ec370819b0c9e 0x15342a7851f0b5a)))) (q (q (q (w 0x218431a883d0a96 0x3c02c83b312e6 0xf6c1b4832b00ba 0x129c45083d10082) (w 0x13bc45189330bda 0x1154461841506e2 0x12b231ac87d120a 0x1532371c8c312ce)) (q (w 0x228c49988a1001e 0x241422a88c3082a 0x17445049f190fa 0x230c20a88a31266) (w 0x2bce43e890508aa 0x23ac421899d1315 0x101445183690806 0x24bc4ba897308ae))) (q (q (w 0x21f428f89f11252 0x18d437189051186 0xdc42778af310c2 0x1a3634683d08c6b) (w 0x115445189330c6a 0x13bc48288c310fa 0xf6c346463586e2 0x24cc00780590c6a)) (q (w 0xdc427784551146 0x10448288c310fa 0x105445189331142 0x21f448284551186) (w 0x24144f784628c6b 0x228c1a588a30c6a 0x270c4e2468d920a 0x10142de86e90da2))))) (q (q (q (q (w 0x24a4497897506e6 0xcac19e875b137a 0x228c49984150712 0x21f41b884ef0c6a) (w 0x1a344b389051186 0x1b4c33889648dc7 0x66c0e9856f0376 0x8d43f382c90586)) (q (w 0x45c49786e30456 0xfec4de87271252 0x259c4ba84a706e6 0x3445f896b0eb6) (w 0xcf42318b0512da 0x21f420a83890656 0x24141b884ef1266 0x228c461868d0c6a))) (q (q (w 0x1a364e1884286e3 0x228c31a8371155d 0x27b44514371920a 0x230c43e83710946) (w 0x128c00688688c6b 0xec419588cf1146 0x18d4499841506e2 0xdc648288c310fa)) (q (w 0xec60ec825305d9 0x2a5231ac6ff08c5 0xd8c25884ad0866 0x1b4e4a483d686c7) (w 0x255a371c89f07ad 0x5c414048618386 0x227e11a826a90fb 0x118a451caf10fa1)))) (q (q (q (w 0x230e1a5899b0862 0x15da467c34d15f1 0x1532482c57f155a 0xd8c1ea49298692) (w 0x56c4ab436387b2 0x266c461841a82b7 0x24ce3218600925f 0x7c24a4c3131581)) (q (w 0x2a8c42349658c9e 0x286a4b3c52b0a5a 0x1b8c4e5496b8426 0x174a371c349131a) (w 0x7842cf496d8abe 0x3c008854c92e7 0x26362f8882692eb 0x10624cec0150a99))) (q (q (w 0x262a4f8c4ad0866 0x26344144a1b87e6 0x27c64f884b0952b 0x27b2556c3db1589) (w 0x57441e4ac187b6 0x2bce2fa837095e3 0x16e257ac2bd0505 0xeb42bf4af78a32)) (q (w 0x14438a4af98af2 0x1143904afb8092 0xf2a57dcafb0f02 0xfa42d64aff866a) (w 0x2c260288936960b 0x1432578caf10fa1 0x113a573c3e515ce 0xb7c3b44b0b8142)))))) (q (q (q (q (q (w 0xf941e44b0d9086 0x15e44b982c4961f 0x25fc31c497395f2 0x2192588c2d312ff) (w 0x15e41b98581150e 0x191a543c3e50afe 0x552589c1ab0c06 0x236c3754b158fd6)) (q (w 0x2c5e00781fe8dd7 0x8fc1614b198402 0xafe11f82be9637 0x55458ec1b11631) (w 0xbd431e4b1f8f16 0x18f414d87908c7b 0x2c8e3c581549643 0xdec4c586910791))) (q (q (w 0x28c1414b2587d2 0x17b45924b2782de 0x2c8617a8b20964b 0xb02594c34d0031) (w 0x6240ff4b2b84b2 0xcb42a64b2d831a 0x2cc617385de965f 0x256a012c025016d)) (q (w 0x15e2599c2050366 0x2cd60d985958b2a 0x2cde0d889770589 0x1dd2595c2511655) (w 0x81259cc4b90976 0x213c0aa4b3b82de 0x2cfe0b78a8a967b 0xf1a5a0c2510505)))) (q (q (q (w 0x6241014b4386f6 0x2d1e0b78282968b 0x18d6008863508c9 0x20da58dc9531635) (w 0x2ce659c87670996 0x2d263e682fb0f69 0xb025a5c5190fad 0x6dc5724b4d85c6)) (q (w 0x2d3e0db857e95cb 0x1e3a49ecb391279 0x5cc1014b518b06 0x2b725aac97516a7) (w 0x6c45918b5782ca 0x2d6402b820096b3 0x2d6e02b81fc96b3 0x2d66110814b16b1))) (q (q (w 0xffe1ff84010655 0x2cb2516c00d1459 0x2b6a0dec149037a 0x1f45354adb85d2) (w 0x1a541e44a6b848a 0x2d76279837b116a 0x22925afc0d90955 0x3643be48a58b06)) (q (w 0x2d8616f82d30eae 0x283e27e8371141d 0x17440ca836d0ac1 0x2d8e25c87848ba3) (w 0xa025b2c5590a91 0xe3c1ea4b678b9a 0x4b41458a2296d3 0x146444b85ee9447))))) (q (q (q (q (w 0x2dae1b58560912f 0x2db63a9846d1081 0xdec42e4b6f904e 0x1d0c236880896e3) (w 0x20fc236875096e7 0x6440c5820296eb 0xc7c1ca886896ef 0x4460888a7c96f3)) (q (w 0x29f625984ab1279 0x1494189832f147d 0x1b1c31f8160947f 0x1e1a0bec17d0aaa) (w 0x1b1e4638715025e 0x1f2a463c089017d 0xa744634b7b80a2 0x11ec4c74b7d891e))) (q (q (w 0x263e2968a0888f7 0x1eba504c4f91615 0x2a45a347af89e2 0x122e279848a9617) (w 0x286235cc4f30d71 0x13ac2224a1989f6 0x230627a88c0888b 0x2b5a547c4f9151d)) (q (w 0x13e45614ad785de 0x2ba62778ae89587 0x2ac247ec4eb11f9 0x13cc3864ab1862a) (w 0x2c4e09f8b128e1b 0x28fa4b5c2f112d5 0x54c5be4a3f866a 0x18b627d862c968f)))) (q (q (q (w 0x1a7a524c5271491 0xbbc52c469f89e2 0x2c461778b1094b3 0x288a0adc13d02b5) (w 0x13e45054a2385e2 0x1ac627d86b089f3 0x28ea4dfc4fb137d 0xbe446044eb89d6)) (q (w 0x13c627887b285f3 0x2b0a3d9c4811555 0x13b458748c185fa 0x28ee2768a889417) (w 0x26da544c4ed15cd 0x75c2ce49b789e6 0x17fc30c80549557 0x129625283948c33))) (q (q (w 0x152a232c00d08c9 0x12cc2554ac3802a 0x2c3e28c853c95cf 0x268a5bec38f06c5) (w 0x55c10145858b0a 0x23fc4c349a38082 0xdcc34f46b58d6a 0x158234fc3d5065a)) (q (w 0x290a1a3c549068e 0x6e42bc4b7f82d6 0x1b2e36585549703 0x2e0e39383e91019) (w 0x17ea5c2c24104f1 0x2be42cf4b8780ba 0x1ebc40e4b898af2 0xdec2b74b8b9056))))))))) (q (q (q (q (q (q (q (q (w 0x2e3e0db8b18971b 0x16da5c8c0a704f9 0x138c4cc4b93881a 0x18e36a8062972b) (w 0x55236ac52b02a9 0x10d42e44b97847a 0x2e6e0e18a449733 0x3741624b9d806e)) (q (w 0x2a6e02e8a9a973f 0x28ea5d0c1730a39 0x36425646b58d6a 0x2e9616f89869747) (w 0xb2416282e5172d 0x2ea602b8204974f 0xa025d5cb9713ed 0x2e5c13e4bad802a))) (q (q (w 0x19f25d7c01302d2 0xa5413d4bb18f86 0x2ece3c58b23172e 0xdcc2a6890b0a3d) (w 0x1041e583c9065a 0x6c40ff820503ba 0x17d43c345ed8bda 0x152a5dac3e51217)) (q (w 0x5c40d889170022 0x2c1434885ec976f 0x87c38a8207176a 0x1df40d8817103fe) (w 0x1743c045ed85de 0x245c5db854f0bda 0xa6414a8b230362 0x8122f6c2ef0efa)))) (q (q (q (w 0x2ed60d8869180ba 0x1e143708b610621 0xc461f48b251316 0xc44592c5f10f25) (w 0x2c8415287370252 0x1e3c0068281050a 0x1043c087150af2 0x5240a78205058a)) (q (w 0x247a188c1b1176a 0x2eca5b0c63d02de 0x18f45b087910532 0xbbc3be891f0362) (w 0x2c8c14a879096c3 0x76458b89769767 0x1df412c8b230362 0xc4258bc91f05de))) (q (q (w 0x81c0ee821f04e6 0x17b428e8b1f0582 0x1df40a781b1054a 0x2c5c48f8b2105de) (w 0x2d840ff43119766 0xc4448f818d0312 0x3414043118c7a 0x8f42e445ed801e)) (q (w 0x17b459d891e8b93 0x16e258bc63d0622 0x7742bc4b1f8dca 0xaf44fb4b219712) (w 0x18f418882ef0efa 0x2ddc5cb4b61962e 0x1e2c0b785ed04f6 0x247c0d8863d0622))))) (q (q (q (q (w 0x2ece58b82ef0efa 0x1b442b585831649 0x1ba658b819b0dd2 0x1e142fa89391295) (w 0x16fc202840d0ba6 0xc4437485b90b7a 0xbbc3be81b70f1e 0x1e0c3c88b61162e)) (q (w 0x2e5c05480150442 0x9ec14082030456 0x1e34495816f0bda 0xc443c58bb311aa) (w 0x6dc28f81b10c7a 0x2c5c177877d123e 0x12c61b984b08623 0x2b9a374c17104f5))) (q (q (w 0x5ac5cb491f880a 0xa02573c27d0502 0xcd43c04b178152 0x2cac59686d4964b) (w 0x2ece17182c296c3 0x1f2a5dac74d02a9 0x1d9a5dbc81302ba 0xdec4154bb98186)) (q (w 0x3445dc4bbb901a 0x28404a87449773 0x2efe048845e977b 0x1d5a44fc2ef113d) (w 0x1f32063c0c701a2 0x2ef65de873d012e 0x45e08b811b0e4d 0x5525e0c83b02a9)))) (q (q (q (w 0xdcc2b64bc3908e 0x25964b28638978b 0x2f1e3ed815d10ad 0x9ba5e4c2ef0bdd) (w 0xbc4304bcb8142 0x284a5e6c1f503e2 0x1b6c5824a1385de 0x16560da85948db7)) (q (w 0xa02582c2130619 0x8cc1384bcf975e 0xad401981ac8467 0x167a5e8c2ef0566) (w 0x9340a343b98772 0x20325e9c52902f6 0x1a8c5c54bd580a2 0x2f5e17a83109717))) (q (q (w 0x88a5ecc2ff0621 0x63c1114bdb831a 0x1e320c7c07500e2 0x1d25eec74f0232) (w 0x80a5efc1e303ba 0x1143c1416582ca 0x15942bb882497c3 0x15961b985170b02)) (q (w 0x66c2b3857f1049 0x29525f1c3730a2e 0xf6c1f288090df2 0xdc4109896497cb) (w 0x5740f38b490bea 0x2e3c3f14b498f9a 0x2fa6261867a97cf 0x28725f5c38f1035)))))) (q (q (q (q (q (w 0x2c8458c4a1d85b2 0xb4c3f18bed836e 0x4843c14bef8baa 0x2fce051828097e3) (w 0x6d45d5c9e31755 0x2f125fac8210af2 0x16c10083d50336 0x2fde5f8830e978b)) (q (w 0x1b725fcc02f035d 0x209c2fa86dd86e2 0x2ff65f8886697f7 0x102c5244bff9052) (w 0x1d144dc828f051a 0x2f941f78bf51036 0x16a42d685810aca 0xa1440e879d0fee))) (q (q (w 0x20a444586d90a2e 0x209c2fa83710be2 0x20244e68bea97eb 0x15fc4b98a870182) (w 0x14dc0f8819b17c6 0x20a42fa881d0a6a 0x209c2f88bed0f6a 0x66c5a445378a2e)) (q (w 0x16a45fa85810af2 0x22d432786ab0a6e 0xdc444586d90c72 0x17c45f687b50bea) (w 0x1f8c5fb8517104e 0x17d440e8bfb17fe 0x14de41288270be2 0x222c37e89a7120d)))) (q (q (q (w 0x2c441188a48934f 0x15e4432819b06aa 0x1e743fb85810aca 0x2f2446f881d0a2e) (w 0x17c441485f506e2 0x14d45404565904e 0x20242b285a713b2 0x24ec40f87f7153a)) (q (w 0x2f941b88bc911be 0x17d440e88251036 0x224428b88270be2 0x131c261881b17ca) (w 0x86c1b889a70972 0x20745f88bed0fc6 0x84c3da8bef0bea 0x209c2f888290a6e))) (q (q (w 0x261a29ac517104a 0x19a416988670a06 0x14de36c898b0dfa 0x159626384c30cf9) (w 0x292640483db1789 0x260229ac5190a69 0xbcc3f187b517da 0x209c2f8853505de)) (q (w 0x66c5c445358a2e 0x7d2540c1bf1303 0x209a543c1f117f2 0x131c5f44a9d8bea) (w 0x207436e8bfc9693 0xdc444546dd953a 0x2fca5f1ca9d178b 0x1f343a28be582ea))))) (q (q (q (q (w 0xb743038289051e 0x2fdc142830d05b2 0x1d165f8879d103e 0x208c54e881d17f6) (w 0x2fa629a851b0d82 0x2fae5f682130f69 0xc2c12289e717a1 0x84c10b87c317e2)) (q (w 0x207c2fa8371103a 0x91616986490f3a 0x1b045f48bfb104e 0x1f8a4f3c5350a36) (w 0x175428b89e717d6 0x2f124f3cbe9104a 0x5cc5014bc58bea 0x2f1429b881c9407))) (q (q (w 0x279c4138be98bea 0x22941ae889097d7 0x9343e1856507de 0x2fc44c385e10616) (w 0x2f141b8881d0dfa 0x1e7440f87f70bea 0x2fac4138bf58b06 0x1f8c1698bfb13ce)) (q (w 0x2fc45fa830c97d7 0x209c5fcc5f5103a 0x21f25fec9e717f6 0x6143654bff945a) (w 0x2fdc4c585a907de 0x30062c1879d103e 0x292651d8a490a15 0x12cc25c8ba31035)))) (q (q (q (w 0x66c2b683731492 0x8743da87231632 0x1b4460082070426 0x1b645f885830bde) (w 0x2f141b8881d0d66 0xb7c3b288270bea 0x14d44f38bfb05b2 0x14d65f58bfd05ba)) (q (w 0x2a520b0c16103e1 0x2ddc1a345358a6a 0x2a0454349e78a92 0x2f5c29a4a4983e2) (w 0xdc45f787028a6b 0x20745f885f11052 0x26745b34a818bea 0x260a5f5c8d502e2))) (q (q (w 0x12e426384c307ca 0x261c4c589d9006e 0x23fc49d89c30ad6 0x14dc335866d0d9a) (w 0x14de2c182d310ce 0xb742a980371489 0x16a44e1856b05b2 0x19a436c86d1061a)) (q (w 0x14dc2c1888b0bde 0x2a044128beb1046 0xdc440e882917e2 0x207c3fb85f50be2) (w 0x209c0f385350f3a 0x2fb452c87e28a6f 0x2fc42f8882906e2 0x20a2366c5f5103a))))))) (q (q (q (q (q (q (w 0x2e724c1c5f117d2 0x270c2b58289050e 0x19a43688bf7061a 0x1e7440f888b0bde) (w 0x20944c185830a6a 0x20744148bf10d9a 0x79c2fa85f106e2 0x14de29b88270f9a)) (q (w 0xa142ec8a4b04f5 0x7c45fb830d02ae 0x222c47686e50cd2 0xdc429a85ef13a2) (w 0x15e40cd881d17e2 0x1b362fa87b50b02 0x19ec148846f111d 0x18cc0a3865d1692))) (q (q (w 0xfac0c282d905ba 0x16ac5fb830d06b6 0x222c49d86690b52 0x1e7440f87f70bde) (w 0x17d440e8bf106e2 0x209c13086cd0c67 0x2fc418646cd8a6e 0x20741b8888b0cd2)) (q (w 0x17642dc49838bea 0x208c500854f0b52 0x1b94524815d04c6 0x14d431c89d10c9e) (w 0x17d41b887cd0baa 0x1ed44128bc50db2 0x2fdc14486010c86 0x1e7440f8bc50cd2)))) (q (q (q (w 0xb642fa881d0f9a 0x260e4c182d305ba 0x209a520c0d91481 0x14dc41286cd1306) (w 0x1b3620c8b5e8a6f 0x14dc2c18633104d 0x10a4447463384c2 0x51c5a4867b0e02)) (q (w 0xa1c16e83eb07de 0x2fdc5fc898b0512 0x207433486d917e2 0x1fdc2fa8bc506e2) (w 0x209c2c1879d103e 0x2a5431987cd0a6e 0x180431f81608a6f 0x206c520876482c3))) (q (q (w 0x18ce25984b90996 0x2024391805b16d1 0x1f361ed83e507e6 0x1594404835514d9) (w 0x142c25c84c70c66 0x209440f87f70a1a 0x1644a146338d1e 0x29262b1851e9307)) (q (w 0x294a36ec6dd1051 0x15942e0888f0842 0x18cc1f583ef0cfa 0x17bc5f8874511be) (w 0x207c3fb8371103a 0x1acc3348a9d0a6a 0x1b743f1882917c6 0x29244c685370a3a))))) (q (q (q (q (w 0x175c35644218a6e 0x1f34448835d0b4e 0x91440d867d0d36 0x1b9425c84c70986) (w 0x27444d3893b0ce2 0x1fdc1698bc90c72 0x20a41b88535103e 0x17d440e8bf10be2)) (q (w 0x209421082130f6a 0x84c3da820717ce 0x91641388250842 0x2e7229bc3a70b21) (w 0x270c2b582d905a6 0x17bc33486d117ea 0xdc44148583178a 0x1e7440f85f50be2))) (q (q (w 0x108410d82130a6a 0x15aa122c827048a 0x12e428544218da2 0x1814342833a8a6b) (w 0x164602e895a8677 0x5c4319c2850f6d 0x1ab60b782028d37 0x17b435646dd80ba)) (q (w 0x9165eb82448e8b 0x2d923cec0cd0bf1 0x10845e447b582ce 0x1ee431c47b78b06) (w 0x13bc0908a328f73 0xc942698aa88f9b 0x7f60ab81fc89a7 0x121a29ac3f30a69)))) (q (q (q (w 0x12e432c498d87ea 0x269e27782ef01a2 0x1712519c3eb1761 0x18fc30045c5884a) (w 0x2926360851a8c7f 0x2432043c42f010d 0x8d4509442f85de 0x18c63188a18921b)) (q (w 0x9c2525c21314b1 0x1e72540c1f7020a 0x160c2d4479d8192 0x2a763ce8600952b) (w 0x25fa554c09b0bf1 0x16f24bfc2ef034a 0x146c2e2c5b90b8a 0x181c31d8b658de6))) (q (q (w 0x12c301463b8c02 0x2ec60ce81f0973b 0x15525b2c6c116c9 0x73c2d585a906b6) (w 0x1a9423945558392 0x7742bd4bc5863a 0xf841e341dd83a2 0x1a3c33e83870662)) (q (w 0x2f461188bd0870f 0x27fa5f1c5190b79 0x55c13f49ff832a 0x2fa61b983d297cf) (w 0x14644e886cf0add 0x290e0b18a4297d7 0x94e129825904f5 0x222a12cc05105f1)))))) (q (q (q (q (q (w 0x12e441a4bef85de 0x2b4c0a34bf190be 0x2fde196854a97eb 0xb0c16481d305d9) (w 0x17fc31080d683a7 0x2fe602e820281af 0x2fee189831708a5 0x55c0f682030109)) (q (w 0x2d4a5fec2070082 0xcb41e94b5380ba 0xa2410c830e9803 0x178e25c85e28433) (w 0x18022cbc5970af5 0xa2450e4c03850e 0x301e02680d6980b 0x1c825d4c1b71751))) (q (q (w 0x152a390c3f307ca 0x11c49b4c098ab2 0x6c410f82009817 0x2dee5bd877a981b) (w 0x2fda607c95f0fb5 0x1e7c06b4bf782ae 0x304e028810a9823 0x305611081630405)) (q (w 0x127260bc2130e05 0x23d2223c6ab088e 0xcb427848f582ba 0x22d42238a2e9833) (w 0x125c2274447911e 0x22d44478a2f0d46 0x57419a8896892f 0x15ce2b98a689837)))) (q (q (q (w 0x8fa4fac21313e9 0x2d8c3c94a69829e 0x1324262867c96c7 0x111e0688446983b) (w 0xbe260fc0d1145d 0x29643dc860f03d6 0x308606882d3116a 0xc3c0ab82850501)) (q (w 0x2843e74c2383ea 0x32c33a4c259036 0x30a61aa8338984f 0x241c489839b093d) (w 0x2ca224fc4b713a2 0x74051805902ea 0x30ae0da85789653 0x1f72616ca1d0ac9))) (q (q (w 0x3443e34c2f93ca 0x30ce01d80f49863 0x216a61ac0890169 0xa5c013496192c2) (w 0xa5e1a7854a804f 0x3082326c64d03ed 0x145c5974c2185ea 0x17fc31080d2965f)) (q (w 0x49c097871281a7 0x150619a85408c43 0x30de17282e11645 0x28ea61cc5831029) (w 0xbcc46948dd91ba 0x122404580b891a7 0x8d420685bc9877 0x20ca61fc517187b))))) (q (q (q (q (w 0x3d2620c85d0972 0xf4a621c2eb03be 0x12cc2574c458082 0x5b60b6854c895f) (w 0x122a623c4090ce9 0xe04250448b8976 0x7440aa44bb819e 0x312e0ae8b0e9893)) (q (w 0x1e4a626c013016d 0x1df2627c7f305f2 0x18b2628c7e100a2 0x14bc5c04c5386e6) (w 0x66c2c088b098ab 0x315e4f287ce9163 0x3166090812d0e6d 0x125e2368097092d))) (q (q (w 0x1fc262dc3e51121 0x55262ec83501a2 0x11438e4c5f905e 0x318e265877298c3) (w 0x20a63aa846d1051 0x1cda631cc6310bd 0x1c42095c11f0256 0x4ae09587150236)) (q (w 0x1792632cc391031 0x20da61cc8191872 0x34441b4c4f989e 0x1c3c2314c678fe6) (w 0x31a602c8a848e1f 0x2a22249c3250925 0x259c3874a8980a2 0x2dac1eb470f8692)))) (q (q (q (w 0x31b6009834698d7 0x2dfa387c5330e1d 0xd242314b7f8296 0x31c606287e498df) (w 0x27da639c38f1209 0x160c3804c758482 0x5ac0c8854898ef 0x31ee3b6815498f3)) (q (w 0xc941c68a350b95 0x31f61f98712946b 0x1f8a63fcb751049 0x1d923f1c73f08da) (w 0x2f7a640c73508da 0x166e2cd85990766 0xee2252c3ab0949 0x4f45e941e383c6))) (q (q (w 0xad617782b48773 0xae215bc2ef056d 0xbbc15842b985de 0xace17782b28563) (w 0x2bfa462c2ef1189 0x13cc5a14aff89ee 0x12ee27a84ba89e7 0x14d2088c2fd0221)) (q (w 0xbcc4a244e989d2 0x866178821889eb 0x1b2a29ac2ef141d 0x4fc52246cb8a4a) (w 0x283e09f8b9a928b 0x304229bc5270a6d 0xbec47a4a458ff2 0x27a617789e891eb)))))))) (q (q (q (q (q (q (q (w 0x1552277c4ef0cb1 0x5044aa4145828a 0x196627d8b088aab 0x306a3dcc2ef0f71) (w 0x13ec31844f789ee 0x18c617f8a8089f7 0x25724aac2fd1795 0xbcc459495d85de)) (q (w 0x21b617e886c9167 0x19623e6c2f50f99 0xbec27b465985fe 0xe1e276838689ef) (w 0xe4a276c3e70791 0x252c20c8433064a 0x75e0eb81548727 0x1e32540c583107d))) (q (q (w 0x25c4d94b09964a 0x2d0e5fd87f6964b 0xd1a0f0c1e11711 0xc3294b9b82e2) (w 0x28e61968a388ca7 0xf525e5c19b056d 0x52c5214bd383f2 0x1c3c0c58c6c9487)) (q (w 0xad20c5caa31252 0xb5616a870f8186 0x256a551c64f1189 0x47c4d44bdf82ae) (w 0x30460d8815497f7 0xcaa60dc21303e1 0x1d5a636c33d11d6 0x1e02641c1270242)))) (q (q (q (w 0x137c2554c858242 0x3226090878c990f 0x1dca317c5530c5d 0x50c2de4c8b89be) (w 0x10345f14c8d8282 0x323e25984a897c7 0x1e02648c5191719 0x1e143c7892b171a)) (q (w 0x3256090878a9927 0x1472623c411188d 0xe3c4b18905069a 0x233e0ba88ce920b) (w 0x295264bcaf31249 0x213c4cc4c998be6 0x32760b785909937 0x248a64fc1190e85))) (q (q (w 0x634608492395e6 0x902579c203040a 0x52c0a4827f15ce 0x174629685610ba2) (w 0x2b9e295815118a9 0x270a113c2270951 0x10dc05b4c118a32 0xc941d685ca98ab)) (q (w 0x172e10985a8875b 0x2dfa650c41511e1 0xe244cc49ff93fe 0xf424ccc371109e) (w 0x17d44cc84a908aa 0x248c557892306e2 0x11542fa892488ab 0x11f464d445586e2))))) (q (q (q (q (w 0x23c264dc3711333 0x17d41138415109e 0x248c22a83f51936 0xdc42fa892506e2) (w 0x89e1b885f51242 0x248c1b8850f155d 0x14441134455844e 0x89e64b845506e2)) (q (w 0x1c403b81db007d 0x2f412d808e86e3 0xecc2bb4455816e 0x222e113888a8a1f) (w 0x2486008800d08c5 0x248e08e81130e25 0x249611380d10939 0x1e1a64bc0470e65))) (q (q (w 0x45e0958749022e 0x20fa095cc851019 0xbbc39d4c858242 0x326e09087848e77) (w 0x1d9a642cc850f1d 0x1cd23b3c7850226 0x5743264ca38232 0x326c415464d844e)) (q (w 0x19a431482589937 0x2e4614d8b9084b3 0x202a651c1131945 0xdec4e14ca587ca) (w 0x32a61a288be994f 0x320c3b481130f0d 0x32b61f287809957 0xad2657c2130611)))) (q (q (q (w 0x303c1874cb1818e 0x1cdc09187569967 0x44c3ba41239946 0x2c161798b049947) (w 0x6ea56ec17315b9 0xd3c4644cb58072 0x59e0b38c08996f 0x30261a781730a99)) (q (w 0x2c62540ca811085 0x8744934cb9840e 0x1c52493c227008e 0xc3a65dc757024a) (w 0x4843c84cb99972 0x4843bd4cbd9082 0x89c4da4cbf8fa2 0x248e4918cba936b))) (q (q (w 0xa0c142822b0c25 0x41a309c17110fa 0x89c0854107844e 0x1136113844c8217) (w 0x1422286c2270a19 0x89c0844509844e 0x436113810c8213 0x127245ec2271179)) (q (w 0x89c24d449d844e 0x142e113850a8937 0x1142283c2270a0d 0x89c2294451844e) (w 0x113e113844e88a7 0xf22250c2270941 0x89c1e543c9844e 0xf1e11383c68797)))))) (q (q (q (q (q (w 0x24da1e6c2270799 0x89c48d4937844e 0x223e113888e9237 0x26a2484c2271211) (w 0x89c4d949a9844e 0x19ce11386729367 0x1c2231cc2270c71 0x89c4e84709844e)) (q (w 0x22d611388b493a3 0x29b22f7c2270bdd 0x89c5334a6d844e 0x27a611389e894cf) (w 0x2992517c227145d 0x89c5f74a65844e 0x216113808497df 0x2962538c22714e1))) (q (q (w 0x89c4484a59844e 0x2c461138b109123 0x225a452c2271149 0x89c5294897844e) (w 0x288e1138a2294a7 0x442483c227120d 0x89c3804111844e 0x284e1138a128e03)) (q (w 0x1eda5e4c2271791 0x89c4bf47b7844e 0x1bd611386f492ff 0x1c0a525c2271495) (w 0x89c5f54703844e 0x2596113896497d7 0x23d2223c227088d 0x89c5fe48f5844e)))) (q (q (q (w 0x127e113849e97fb 0x302a3dcc2270f71 0x89c6104c0b844e 0x125e11384969843) (w 0x243260bc227182d 0x89c63b490d844e 0x13b611384ec98ef 0x2782592c2271649)) (q (w 0x89c5a149e1844e 0x316e1138c5a9687 0x304a60fc227183d 0x89c5fd4c13844e) (w 0x9dc0068204844f 0x32ee0068b3a97f7 0x212660c6ab1169 0x1a8c2284cc38402))) (q (q (w 0x2eb600b8bac998b 0x212663c40508a5 0xcd42294cc98406 0x1c8e5f087229997) (w 0x1b2a5f0c0470215 0x33362d685ab039e 0x18d2667c38911d1 0x28e41e54635801a)) (q (w 0x11bc238867c9473 0x212238cabf08df 0xc2c142820717fe 0x16aa668c30d160a) (w 0x1acc36c850b074e 0x2a44ed4cd387d6 0x335602883ca93b7 0x335e1ee84b70a15))))) (q (q (q (q (w 0x9f422f82571731 0x12cc4c342578be2 0x336606c8ba69733 0x1432521c18d1485) (w 0xf9466dc6290d66 0x20c33a4cdd9826 0x5ec0f846758846 0xcc0bd886083e3)) (q (w 0x4240fa81f300f6 0x924454864f0216 0x1ec019860490c3 0x192c609810903e6) (w 0x1b2a609c0510c52 0x7c40b04cdf830a 0xc3c430830c82c3 0x193c61141f18ce2))) (q (q (w 0x95c2e948618ce2 0xd9c4c7828084af 0x121414d846304ae 0xa1c166830884af) (w 0x6740d18603028e 0x193c0fa81f302b2 0x3f2184c2f10ce2 0x22a431c436780d2)) (q (w 0x2742611c10d131f 0x17c44bd4ce191fe 0x17c42e3497b8bd6 0xbcc60b45c78bd6) (w 0x338e35784cc982f 0x902672c1a513d1 0x24441e54ce784aa 0x2c12488c3e50a1a)))) (q (q (q (w 0xd944d54ce985be 0x2f6424b436586d2 0x26ae0b788aa86d3 0xf62675c16f0d21) (w 0xaf41c946d38da6 0x2e661658b9899db 0x1282677c40d1369 0x146442d4cf1881a)) (q (w 0x1aa635484a099e7 0x1a5e34b88a90211 0x7441ca8bd30375 0xa7c14e815497a7) (w 0x33de0208be899eb 0x2e267cc2e70589 0x71c15b40b98272 0x10342294cfb839e))) (q (q (w 0x33fe11a82b899fb 0x21234bc6970791 0x222c53d41bd837a 0x3406022810894f7) (w 0xada681c40d0939 0x1b9c3844d0591c6 0x16b444586d89a0f 0x342e0db8cb89a13)) (q (w 0x16aa538c40d14e1 0x4644d84d0d843a 0x343e0508a2e9363 0x2742688c21314f5) (w 0x344e20686098c12 0x12f425084bb184d 0x26dc1978913097e 0x12fe1bd86b113a2))))))) (q (q (q (q (q (q (w 0x26de294852314a5 0x309e09f81430add 0x1ac44db8313097d 0x27443678c27081a) (w 0x14408644bf86f6 0x4341e28452936f 0x2e845d44d158942 0x28c651886389743)) (q (w 0x17ba68bcce1130d 0x138c61949a19342 0x8c05188d689c7 0x235e25c85088047) (w 0x88a619c1f10c71 0x17ba68cc14b029e 0x222c3834d1b8da2 0xfcc28547078b06))) (q (q (w 0x347e1f2850c9a3b 0x286a690c1730d21 0x1a5445a4a1b843a 0xae01580d69a47) (w 0x2682520c4d91481 0x12e448349a186f6 0xb9417081549a4b 0x34a61bd84a09a4f)) (q (w 0x1f2c3ec8d2b881a 0x34ac3c74d2d8f9e 0x1792695c7810f0a 0xe6c1c14ce199c2) (w 0xbc0d089568737 0x22d43078109056e 0xade17789d10cc2 0x255e234846b0cf9)))) (q (q (q (w 0x19f235ccd230d71 0x241a1f1c3e307be 0x331445a4d2f8996 0x3382698c335198b) (w 0xfc447d4ce185a6 0x44c35e43ed87da 0x2f5c4e846bd97ae 0x246e089891a9a67)) (q (w 0x15ba69ac6a31169 0x121c28a4d1b9a36 0x114461287849a6f 0x2f5c53d4d3989e2) (w 0x34f61428a7a9a77 0x1641fe8aeb07ad 0xfa575c487075e 0x1c41a081db15aa))) (q (q (w 0xff402c801d07ae 0xff457585150756 0xeac1fe89ec8757 0x2bae08987728757) (w 0x17e24f9c9f30c71 0x8d44f44d3f8062 0x350e47182d49a83 0x195e4ae86570e75)) (q (w 0xc5418c85691005 0xb3c54e81089a8b 0x1c0c45482870512 0x18026a3c63914f6) (w 0x41455482b5059a 0x19cc3ce8c029a93 0x18442aa8d49145e 0xa240268d498c72))))) (q (q (q (q (w 0xc341878d47059e 0xc426a3c88b0cd2 0xea45374d4b85fa 0x35361c7886894df) (w 0x2d7c4bd84350bd5 0xd9a6a7c2e909be 0x1441e6436780da 0xa4c11e827c9aa3)) (q (w 0x81c1098cc89aa7 0x35561f286f49993 0x20544098be31011 0x4643c34d579016) (w 0x20f26accc590e92 0x20c227492d925a 0x28bc02586a101ae 0x11b44f08709126e))) (q (q (w 0x1d1c3c2881b1056 0x1964406481b97b2 0x2a5c3c94d5b8f0e 0x1e026aec78f0f02) (w 0x11b462d889112a2 0x113a4a8cbd90e6e 0x1c24350888f123e 0x357e109898a923f)) (q (w 0xe3c3a88d6187b6 0x20a423683d907ae 0x30449d891f16e6 0x254451786590bde) (w 0x2442f8824518b2 0x2a405182750bda 0xf5a5b9cbd9002a 0x20fc2f7893b1ac2)))) (q (q (q (w 0x2444218d5b12c6 0x2f6400a82750bda 0x28c3a487870232 0x2dd25b9c5f116e6) (w 0x316448f88291316 0x24ec1ed85ab1502 0xaf467685ef170e 0x17c41228cbb040e)) (q (w 0x2f5c04288ab0e8a 0x17b413b809116e6 0x262e05480a304ea 0x16ac62085831051) (w 0x31641f28a3b1122 0x22d446d85ef1276 0x12fc4e24b7397ae 0x2dcc3c3882b107e))) (q (q (w 0x153438486e71aae 0x1b4c3a2851f040e 0x2dce1228bd71156 0xb7416c828f17e9) (w 0x305c1098a7b145e 0x1d2441589c50232 0x20e43fd87a10f0e 0x18144ab4b7597ae)) (q (w 0x32c46b874b0e72 0x1e7c40d436986d2 0x22341f583689037 0x22d446d8a2f1036) (w 0x2d0c62c89370096 0xda65eb87090d42 0xda441b88290f5d 0x25445eb87090d42)))))) (q (q (q (q (q (w 0x2dcc0428b7518b2 0xa9c11585f1048a 0x9d42f682770122 0x262c00a80a90146) (w 0xcd467e427597ae 0xda61d7803e84ef 0x20ca13ac5f504e9 0xbcc45a481b95ee)) (q (w 0x161e2c3894492a3 0x1e1a4c5cb1f1a65 0x17242e94af796c6 0x2c7e028878c8b93) (w 0x2e0a5b9cc951075 0x2bdc48347218e42 0x1e34495898a96eb 0x2e0e0db85789317))) (q (q (w 0xbe25ecc4370831 0xbbc60f4bf5931e 0x2c944718cb0983f 0x20743b487871056) (w 0x16b240ec7e70e92 0x12e422348e38426 0x31661ad8cde964b 0x169a64ac3db1121)) (q (w 0x308a658c35306ae 0xea41eb4c239a96 0x350c4d94cbb87b2 0x281600b8a049367) (w 0x178a676c0450e61 0x284a2f1c9250b66 0xa0245cca2f1172 0x327c3c0492584ea)))) (q (q (q (w 0x136e26d8ab6993f 0x2cc215dc2bb1631 0x1676555859d029e 0xf62534ca690375) (w 0x2ade02e834b0712 0x18403d80e30055 0xae50c804717c2 0x2c0a030c92504f5)) (q (w 0x182071c321082a 0x4da492c1690532 0x4de03a8073003a 0x2120ebc52f03ad) (w 0xba45134b039166 0x22b617d88ac944f 0x138a4d8c2f51361 0xedc1d644e38266))) (q (q (w 0x2cc618f8ca8875b 0x306a1d5c1350755 0xca40714c1b85e6 0x164e2c98a3481c7) (w 0x246a51ac13f14fd 0xbbc670491b85ea 0x2fee15e8bfa94ff 0x111a2ccc59d0b31)) (q (w 0x46c24b444785de 0x167618b8674892f 0x311a33ac4431a71 0xbbc3094c47862e) (w 0x7c617a81f08c27 0x2cc2179c2f310c1 0xbec32642f58646 0x218608e89268c9b))))) (q (q (q (q (w 0x95a493c2ff19b9 0xbfc60940a7814e 0xbfe1b685d084af 0x5921b6c3410655) (w 0x1c0cc416580ba 0xb9c17186d48333 0x64402e8c6a85c7 0x6461a688c916a6)) (q (w 0x332a2e8c5e90585 0x4e405e45e98142 0x21a43ca83d48273 0x23265dc8c708f2b) (w 0x3202598cc970f25 0x2d4e44888291a5e 0x2842609c4050939 0x2543e74a118b3e))) (q (q (w 0x310c07b4c6b8e8e 0x31c660680849887 0x1e0440580d10fc1 0x32a60688d28992f) (w 0x8124fdc18713f5 0x10457d80850362 0x2dd631e8b749997 0x28ba5b8cb71106d)) (q (w 0x1446384cdd812a 0x332e0208ccb18e3 0x203441f8a811341 0x2f5c3814ce19056) (w 0x43c07c8caa99fb 0x34e614387c29a53 0x4226a1c21d0e29 0x2dd43c34cdb99b6)))) (q (q (q (w 0x352e10e870296eb 0x20625eacbd50f0d 0xb7c3f94d5b8972 0x202a48cc9190ebe) (w 0xcd42264d5b9ab6 0x1f0c147830e9ac3 0x2f1433d867d028e 0x16a41f28c648cf7)) (q (w 0x75c2bf4d638b5a 0x8ac47b41d78aee 0x359628b851d0b7a 0x1e3220bc941082d) (w 0x1c9a6b3c7d70142 0x4963108769024a 0x1592310c8630e05 0x35a6284850d07c2))) (q (q (w 0x179456881cd0c01 0x736186830b02fe 0x28846b5c35d0ac9 0xf9412b8a3b1a3e) (w 0x19bc46d86690426 0x28d212bc2d3160a 0xad415980330382 0x39e1ac80e69adb)) (q (w 0x35be10f82211645 0x35646b8c5f50f21 0x35d66b88caa9ae7 0x22dc5c78ba11641) (w 0x1e1a45bc2a703ce 0x123437a89870a06 0x9b43c883070606 0x182c46380b50122)))))))))) (q (q (q (q (q (q (w 0x2744384801d11fe 0x8ac11e82510ef6 0x12360448311021e 0x15ac4958a030f19) (w 0x27444d086cf0f02 0x1e143c783110a3e 0xb04161819b01b2 0x1e3c3c98b51091a)) (q (w 0x35d45ac8c37116e 0x15c2cd448d9ae6 0x2c8c0d8803903ca 0x22dc087848d1ade) (w 0x2c046ba8b59186e 0x13c40578452891b 0x161442d40af881a 0x154c2a887a9100a))) (q (q (w 0x16162d685ab0a4a 0x1c0c30d860f0055 0x2da015c5ef116a 0x1d7a12dc0bd04b6) (w 0x2ee43f280c5018e 0x186e0208c70818f 0x101a45bc1a51029 0xa2c3a34407809a)) (q (w 0x2d6608e8724918f 0x16aa5d0cc310f9d 0x1c41124bb98426 0x252429d4c3183b6) (w 0x2f9614d8be49293 0x30de40b8c5b1081 0x142c442846b1839 0x35be2f9884098e3)))) (q (q (q (w 0xa241048bb10c01 0x27c1194209850e 0x6140bd853c8467 0xd7c03185ac8a7b) (w 0x1fb2031cccd06ba 0x1f621afc7ef0a32 0x5c3694b4b9696 0x33360d288ac9763)) (q (w 0xd9655383650655 0x6ba1e6c6950799 0x2e5c1414aa78c8e 0x92414480629ae7) (w 0x188453d88910db2 0x15fa031c12f1116 0x792458c5771162 0x3bc38585710aea))) (q (q (w 0x14542a680f109aa 0x2dc00c805f07a2 0x17e15180a302ea 0x3132078c29b17e5) (w 0x97407c470b803a 0x97606884a081f3 0x341c2de4bf3881a 0x26ae02e89aa989b)) (q (w 0x29ea4c7c98f0211 0x2bcc4a980d91246 0x35d61018207050a 0xf6415e801504f1) (w 0x5bc348805d13e2 0x216c5f588569aef 0x1b7c348819b17ae 0x5bc03089ab0a3e))))) (q (q (q (q (w 0x2f5c6ba8d7706e6 0x35da6bac05d02de 0x4741b98a7b050a 0x211c425878b17d6) (w 0x1a440cd8bd70e56 0x1740b78203040e 0x35d44d5851f0dbe 0x73c1fb83829aeb)) (q (w 0x1dba1fbc527073e 0x148c28c816105b6 0x4f40bd83f70ad6 0x193c0f989650062) (w 0x2f5c2f786d10c72 0xe840324d778492 0x60c1cd83830e5a 0x18144ac868f0a7a))) (q (q (w 0x16e42de85290822 0x159c0d382c10456 0x1b146bb813f0336 0x9244e886e50bde) (w 0x2f5c38182cb14f6 0x1140f84065862a 0x19649180648307 0x25641608411159d)) (q (w 0x14645f5853d0336 0x274437285ef0d8a 0xe6c0c1878c8737 0xb2c53d82490c72) (w 0x17bc3688c270e06 0xe84680877e8743 0x1c7c1cd872c8743 0x29ec12482450742)))) (q (q (q (w 0x19447987030596 0x30406c82451246 0x2f5c2f786d1092a 0xc641cd816080cb) (w 0x346c0df87230a4e 0x66c0dd81f30ada 0x1c0c12482cb058a 0x193c042826114f6)) (q (w 0x17bc3688c270c72 0x12ac5ec8aec82c3 0x43c363892309aa 0x27c41b9838902c2) (w 0x183c30e826100ca 0x21428f86df12a2 0x1961de8bd71aea 0x1920b0c04b13f1))) (q (q (w 0x2f5c6ba80850426 0x60e108818280cb 0x1e9c397878f023a 0x18e403288031092) (w 0x1965eb8d75010a 0x1cb416b815b150d 0x188410982db0c8e 0x1c5c3898603069a)) (q (w 0x12c4b187290e3e 0x42404e8041008a 0x28bc307864f048a 0x21415389510c72) (w 0x248c060856317ae 0x6ee1c789f101b2 0x342f68b671449 0xd3437d89bd12c6)))))) (q (q (q (q (w 0xb5e1c789ed02ea 0x1046a68c990805 0x6ec38a82111162 0xf6c16b851d0b26) (w 0x214032838f13da 0x15fa032cbd71aea 0x147400b801515ea 0xe3c16b896313e2)) (q (w 0x2bcc58141bb80b2 0xa0c140823d050a 0x2e8c00b80151956 0x2f5c31c867107b2) (w 0x8f4152421189ae 0xa0c140801d0326 0x22444e241938032 0xb5e5eb8d5916da))) (q (q (w 0x17ac1cdc5811771 0x5540b782e7010a 0x28c4f18d530326 0xf6c02c824505ae) (w 0x2f5c44586d907fa 0x210216bc5f10baa 0x5bc58143a19122 0x7405d8019050a)) (q (w 0x32ac1d08b6f0146 0x25f421d844116be 0xff41ed805905ae 0x229c5eb86390ce2) (w 0xb5e1fd84d70be2 0x16416b83cf0421 0x2cf2108c3fd07f6 0x54c0a681510be2)))) (q (q (q (w 0x1ef2108c21105af 0x48448389c30966 0x1e2c41d88530a32 0x1b4419488471096) (w 0xa6c63143a18bde 0x2d4c051801d0176 0x241c2548ba3086e 0x22d446d850d08ce)) (q (w 0x2ec22085d28877 0x1106051801d0536 0x110463f8c111051 0x135e23389250abe) (w 0x2ee412481c70b09 0x22cc60d8213182e 0x640ab816f010a 0x135c5b780a3003a))) (q (q (w 0x1b6431c864f0ce2 0x107c2f786d11116 0x135e45a88db0a1a 0x153c42b84410e9d) (w 0x208c42c8a4d08da 0xdcc1e784d710aa 0x16428684670876 0x1b6445a88db07f6)) (w 0xff41d088a71116 0x2f5c28f86df07b6 0x79f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(17,824251651280019604),(18,7969898751338826875028),(19,65288746528717261354746001),(21,122514945973969481519701772964937370689553),(47,12455186037271655928934516655495209296122922935848128478314632),(48,1121499123901980838),(49,236860455549943263177116778597639327457294),(50,8080637788417045225616),(66,11677450286),(67,10183021592041931055122),(83,1121522765482352793),(87,12617982821816877916185),(92,554662426383214017919933644944),(99,981886983817388059),(105,163425615864568328805763137546),(107,222849156487367541195838472202),(113,1139531116678127770),(115,25942769225122153660669548427196984680334556897306),(120,136901479940249),(124,66497598520821549844570252),(131,10551816850933027127318),(132,10551816850933027127310),(133,10551816850933027094542),(134,10551816850382935736334),(136,10551785325185745502233),(139,123155504037921),(145,10470228001),(146,123155772473377),(149,123159127375905),(155,67707520536673203013140620),(156,554662426383214017919933612168),(162,1657522581810946093),(163,14905419600110310195234),(173,2089335797133173826439968242941962),(175,1324114368627277863),(176,1012661248707199588657958936591),(178,113811266068649),(179,1121523314097250473),(182,127008761233577),(190,472934040799199271),(193,1072086299601811589398001868817),(197,1117019716349255887),(199,62870562861605474578579596),(200,136354945687727),(201,614078108213526074062827298958),(204,8560118009301034123415),(213,10994520702001000833034),(214,10994736874783114616842),(215,10994736881380184383498),(221,71032472540147881059213457),(222,8633913997742928543790),(229,1013428126947156118),(230,64475265903537215234865255472750149664),(233,9298001285247925452954),(235,1058470170803470504),(238,129206173704365),(240,9298226495469085237418),(241,16913375373),(248,8782530966338077492384473463119886),(254,792729753094307879),(260,64473683330875471024555292341729280034),(264,626463856463174149728084877457),(268,1441182120080048145),(274,11879694480),(275,1585320401054195729),(281,93694961032858202682998803),(285,11289668611578937106450),(290,1753174),(293,15100985398),(297,103916131229862),(299,20771215915283922022701498247120420895),(300,97019654687312215718232095),(301,7969808679346279465096),(302,12765556771658043711519),(314,1121499123834839191),(315,12618036867212570648598),(331,127558852731046),(337,136351858475181),(344,11584825526706189451290),(345,1414163272303001642),(346,1414163272303001626),(347,1193225992035504769351963476334033625973735442),(348,1414162721943142426),(349,851283145722814619),(351,6936818044912748806298),(362,11585118260681968443421),(363,2072805),(369,1139535512979595432),(377,130872972157180921396854798),(378,14430052505),(379,1396148323769171990),(380,10551947470165694996494),(383,74961998039296180699316374),(388,71946493676244855658828510660783128590),(392,516126),(398,14499591248083033849922),(411,1468220762757857351),(412,1468229558850879559),(413,252565762575990229080561827850),(419,1117019716348870822),(431,1053968769124950074),(432,127243279833567804797796360),(433,8412701699742960402574),(434,8670996655769617293516),(435,66498631664601462463430801),(436,111611974221965),(438,1026937277166223559),(440,62871669612204502599975048),(449,12175256455500821782538),(450,12175328513094859710474),(451,4549806655356813774617112663118893514687528970),(453,1058459725644292241),(457,1053962723690922138),(461,202326044966959),(464,5111746645580290750357024050643006),(466,1058448728716075162),(469,8412728721339046895761),(470,130306826485965),(472,1135011021960126620),(476,1819518574713471015),(483,1504246261309063238),(484,1504246261309063182),(485,1504246261309030414),(486,1932087675817869326),(487,2810212435868508775925199267675730582862307360),(497,15052993570294656000066),(502,117269494288329120636485649),(507,2211005499581924213504224828604426),(511,1026944424327389329),(515,16617195862012035674647215643683971087),(521,12470404365078758055954),(523,8265123247402551746704),(528,1914089222441812010),(533,136901412487222),(535,1414163272303042586),(543,1044962120432017583),(544,75264192533155497139970193),(546,12987070831177098764368),(547,29319845736439718850330655),(550,1540279456911474758),(551,1540279456911474710),(552,1540279456911376406),(553,1540278906820018198),(554,65289816399338940839149704),(562,14430126223),(567,123314123386405014953541657),(568,16617317561419301641935026824696520729),(573,8412728729038447386839),(579,1026944424662892697),(581,104576031436796394391986205),(582,842269347316768798),(583,1121521666105114777),(585,9150593986187239162008),(587,3579078225698660540441),(589,1558296054712647754),(590,1558296054712647706),(591,3579078220201102409754),(592,1558295504352788506),(594,128657693171867),(599,986403780672307293),(600,120410617364555),(605,12765628834200420605963),(607,37782879876064335702245407),(616,1026944424931451080),(617,1013430327044595917),(620,1026942225773822109),(621,1139531116610969805),(625,8301958157414907936913),(626,1139536064882999453),(627,203424885522482),(628,12987070831177366765585),(629,12618009843415447429145),(630,12322861933837510909966),(631,240188175866973202366140203030),(632,1540281106246066246),(633,12322906976431257542726),(634,1441182670238515217),(635,3948067150369521066031),(636,67962582269071984779177599206112215050),(637,2914864804417272758289),(643,1585320401323098192),(644,1585320401323098144),(645,1585320401323032608),(646,1585320401054597152),(647,1058470171273437386),(653,194620672491619),(654,1884387),(655,1917155),(666,37782510941183409924735008),(667,307042076882487431396084695084),(670,1612345298024603689),(672,13208332681419566997542),(674,15235342503),(682,247607957310063223078939590666),(685,136355080093896),(686,136355080093864),(687,128108541313192),(688,136355079848104),(690,123315045737123898500644930),(697,130305953980587),(702,1062978719843696715),(706,7464540823129261119710281981100076),(707,2211047596191724694479830755115018),(712,1053956124741853350),(713,1058470171944599757),(714,1139539913509134509),(715,1058458625931321514),(716,1067481768238997686),(717,9298226494914899878030),(718,247616118444883924500303011850),(719,138554371571884),(733,125359158403281),(738,13726043990878331502642),(739,9335115471769600229556),(740,5111783784385452552165879436468403),(741,202317388120111),(744,1139532214310420634),(751,846779546498138282),(753,63145347823020697107979014712485896223),(756,103366957998188231465033759),(758,12349530255),(759,3473470),(764,1751936541212688394),(765,114363102060686),(766,1769950939722170378),(767,1787965338231652362),(768,14315123789751604543522),(769,1823994135250616330),(770,1842008533760098314),(771,15089887040847405711394),(772,63777177845810),(773,3449143),(774,3837283089390395326496),(775,3514655),(776,3547451),(777,571983612963129055019895357466),(780,193138595101796551330933891082),(781,56523665293498798261395471),(787,3514653),(788,3383583),(790,23879015334752606377689105),(791,614049997588599514419033374744),(792,6288294709540321106910483858055195),(793,100616454479923),(794,14631493775),(795,14794739135668052885538),(796,3539006),(797,61479310086317331555417466732972146722),(798,1491007),(799,10884029392041627942946),(801,3186987),(804,3350827),(805,3383599),(806,463901001343385614),(807,3547439),(808,3186995),(809,163425616602537183590800834570),(811,4611951761595419590678),(812,355810211233259542),(813,3547447),(815,963869287847886934),(816,3416379),(818,13208332681418425950255),(819,136355885244595),(824,3547457),(825,279253966913945622),(826,12618554831197564493894),(827,3187015),(828,2515266406971510306941989988876316),(829,29231147905032798423950149634646064928977179656224),(830,15052993570294320398402),(831,3219787),(833,3318087),(835,10551929453568162258970),(836,3187019),(837,114363102478407),(838,109417084843002236905455690),(840,113811198918822),(841,1121523315976626377),(842,3514703),(843,198094285300995596590237564942),(844,3187027),(845,1040432130981044275),(846,3383639),(847,4219253764885110406635521900691482),(848,3449175),(849,3514711),(851,2842945),(852,1292583126337929242),(853,3514715),(854,100617126535310),(856,225331384312137681361747558431),(858,37782879903088682245521440),(859,13355924648406880313355),(860,32342566113845914806902846),(862,1441184320109928477),(865,3449191),(866,3481959),(867,15033565217),(869,31738066224962816010682402),(870,8117553798412569632925),(871,3416427),(872,3481963),(873,1053962173465280654),(874,124806650757288),(875,1053945129088696474),(877,31434986174797971095552017),(878,113811735838895),(879,127008761307319),(881,8523422700980246069390),(882,3416435),(883,3449203),(884,1040432681274720431),(885,3039585),(890,563008782662615088),(891,3984857041980340174880),(892,120410483581133),(893,127558852665527),(895,14631510227),(896,563013732344234046),(897,34088887386144),(898,118211460325521),(899,563013732276879420),(900,3440702),(901,7969745628951496261777),(902,3800439155134609088574),(903,11584825526706189361181),(908,972886933268275348),(912,123159127916625),(925,1441220604195176480),(930,101167352119471),(941,118761685827751),(947,119857237147681),(956,1121523315976560841),(970,8744783628215493673102),(974,14351864159359312584731),(982,8670987640872774353070),(983,1540281106246066198),(985,1121516168412782793),(986,1121523315976298665),(987,563008783870550058),(988,32989308600346),(989,12323339328593695793231),(991,12214599734),(992,16980033590),(993,1842027226665984034),(994,12214829110),(998,53330340937759),(1009,7896044216647773003834),(1037,111834272372428192084607026),(1038,37222805977165798126282607023404498976),(1044,9298122867041077305433),(1072,355815158968401937),(1073,11678122033),(1074,1504255607157899334),(1075,1441220604195110944),(1076,113813011112078),(1077,2629919),(1078,11437373169657520209951),(1079,10551947470165694996502),(1080,10552654622728701878294),(1081,1058459725644046478),(1082,932357836364963985),(1083,1589804757080735776),(1084,1292567181674283040),(1085,102816283074587),(1086,1040432681274695830),(1087,8264979067335235330075),(1088,1026940026482163865),(1089,12215238719),(1090,1585320401054597151),(1091,8486484160886587252763),(1092,3383643),(1093,3383358),(1094,37782510941179012079419423),(1095,436899747295903776),(1096,436897547735777312),(1097,3383611),(1098,79171347423262),(1099,481941789675601958),(1100,1058466873409683663),(1101,9150625517433353994438),(1102,114363102445719),(1103,1396148323836420134),(1104,8412692695292820635790),(1105,8265118744350733107257),(1106,563008784273375294),(1107,1026937277300465809),(1108,3547423),(1109,1058448728514674830),(1110,11142297321521979711530),(1111,101167352111254),(1113,175925618925600),(1114,3506238),(1115,8634004010904221769771),(1116,455617245100933824002987909146),(1117,108205613165563492789141574),(1118,1585320401054146577),(1119,1026938926232289433),(1120,10551929453568162258958),(1121,118211795869846),(1122,11142315338119512449038),(1123,981868287690743863),(1124,8043618171432042995739),(1125,1013423728900579470),(1126,1441220604195176496),(1127,128658364293303),(1128,7490080713748104462364),(1129,2213825487468333629454),(1130,1044962122311065775),(1131,12987070831177367224352),(1132,1441184870067208224),(1133,3514721),(1134,1445708812874539040),(1135,3481935),(1136,2892123),(1137,202317119488047),(1138,8412701696994047139994),(1139,8412728729038447321295),(1140,1040449725382910154),(1141,1139531116141191322),(1142,3481903),(1143,11437814525719537303574),(1144,1026944424327389391),(1146,463901001410535438),(1147,1040432131183337622),(1148,9335079442422691348680),(1149,14315123807345938333762),(1150,3579060207452397428761),(1151,3416445),(1152,1135006073687965820),(1153,16644841596),(1154,8670956116773820547214),(1155,436899746759032864),(1156,29319845722915176140111904),(1157,16710893598),(1158,32989308706842),(1159,3383631),(1160,3579064710502268796942),(1161,3416411),(1162,968388282987126926),(1163,1040432130981970062),(1164,138550948626493),(1165,68722698215453),(1166,1135035759427665981),(1167,542264284430116438528821035030),(1168,14497276047),(1169,10470162465),(1170,136901748514985),(1171,29319698108421941600968726),(1172,1040455773166624934),(1173,128649773473822),(1174,1053968771675086944),(1175,119861197529238),(1176,116560246309013),(1177,11031603344631304355874),(1178,66196252509633430609363084),(1179,279240771163570190),(1180,8265118739953760731278),(1181,3481969),(1182,1135030266030686301),(1183,138554371612844),(1184,123159598211216),(1185,127007553347726),(1186,247605539200129040543652315146),(1187,120410080493651),(1188,59485062437019639940397353020015870024),(1189,1053962723422486682),(1190,8486484158686758821927),(1191,65289669010057027776749704),(1192,3506223),(1193,102816753819802),(1194,11437373169657520111647),(1195,123314123386405015691821122),(1196,264949393987766175309473579026),(1197,1053944579131490446),(1198,1396148323836420118),(1199,136349642858551),(1200,1117021362932006955),(1201,1058466322848465038),(1202,279249568330498086),(1203,125908511481958),(1204,96218408665131),(1205,1441182120482701337),(1206,75264635318065311360942248),(1207,1666385743700254775),(1208,102815746965565),(1209,9298217483319410770074),(1210,15503999119),(1211,103915594293390),(1212,96218677321870),(1213,9335115471769600229555),(1214,16443424979),(1215,481918149437308975),(1216,1135036313881641003),(1217,127007553347729),(1218,1058466323049865370),(1219,1711436585058926652),(1220,972895730905194646),(1221,1053968764426928158),(1222,8412728726838752960665),(1223,279240771163602958),(1224,1058469622188785869),(1225,14430126247),(1226,99517681959056),(1227,1013428127954157718),(1228,123709622509772),(1229,118211594543254),(1230,127008760971415),(1231,1026942225236975816),(1232,3984978655114472964138),(1233,96768767614991),(1234,14564376787),(1235,309514329630138465305336471574),(1236,1585320401054203921),(1237,1058459724436398255),(1238,6715263390866586460175),(1239,6715398548333900587023),(1240,1288077324264357913),(1241,37781108803955435071840278),(1242,414381199000584218),(1243,86441110967258649601458198),(1244,4612122917624525439038),(1245,247615514018881117783834509330),(1246,127007620407462),(1247,3813882063805303186184610490907454391804248095),(1248,916185040805901156987932467227),(1249,1630371791766306890),(1251,68916704768358342830153928),(1252,936845490254913676),(1253,1040449725517127830),(1254,12765709902292852490266),(1255,1013413832088191132),(1256,3407934),(1257,7969889744139572134036),(1258,32039412254177977467813903),(1259,1139539913509298381),(1260,1657384043413250121),(1261,118761685901495),(1262,1657384043480358991),(1263,2150183023526277184971203076702218),(1264,4612122915973915475997),(1265,12282306713),(1266,4612122917624927993888),(1267,9150625516330419536014),(1268,32438948806682),(1269,14497276114),(1270,13960339658),(1271,113813011087511),(1272,120410886193306),(1273,279253416822489110),(1274,1657384043010449455),(1275,12349530290),(1277,100617193595030),(1278,109413689344166),(1279,1040455771220271273),(1280,15571149026),(1281,127008761307311),(1282,13960339623),(1283,8670996659067816632520),(1284,12617969311018801094687),(1285,1504255607157899278),(1286,57128644878783260614418486),(1287,247606446115881703097323814922),(1288,76170997623369657875005612),(1289,32989308665882),(1290,12322888965331752706122),(1291,1040450275608510671),(1292,86441110967250403264249873),(1293,1657393389530521617),(1294,15089999657227509891106),(1295,16617114724944771795730637837180223498),(1296,4612154436773059362848),(1297,53330005327897),(1299,1139531114798792861),(1300,145657470096019569166547312004427082432546),(1301,12175256455500821782571),(1302,11812593815),(1303,279240771163602966),(1304,34088887451680),(1305,2028481146123219314910669719347234),(1306,262473513392659557448776220682),(1307,1135036313881903306),(1308,100953275899579284265820174),(1309,1585320401323024416),(1310,2028466291749552967052931537059858),(1311,31737512876698645807292456),(1312,71032804604059206840443037),(1313,837770147884556457),(1314,65889777844154731103141898),(1315,70730204169238078947467406),(1316,224307486441571),(1317,68723436544032),(1318,1657393389530579024),(1319,252563344724350999822212415498),(1320,120960976511003),(1321,63778251751486),(1322,9298217483321558556876),(1323,118761684885527),(1324,68723436552224),(1325,114852564986301897087787037),(1326,544757697290793403921059741836),(1327,11806353090426855424025),(1328,981903480452710598),(1329,127008090284215),(1330,1504253408134668358),(1331,1012735900393213761054998544402),(1332,1053942380376735915),(1333,1378133375638200343),(1334,827043686533867342118183862342),(1335,7564079388915934544008),(1336,846849518089044367295929499720),(1337,127008090284182),(1338,1630361895557636173),(1339,12685066419),(1340,102816552403098),(1341,34088618950688),(1342,9298167934925336166493),(1343,68726725247035),(1344,1135035763991093344),(1345,129758144053347),(1346,1026938926433222798),(1347,6126025544605040431963892701560870),(1348,29319698108436786014584863),(1349,102266863665302),(1350,127006076756118),(1351,1540278906014392339),(1352,1121521666105204940),(1353,130306826453197),(1354,1657393389530578992),(1355,13577366647034503503951),(1356,53199119357155448965939336),(1357,127007486197935),(1358,2028404386283927211470834052096027),(1359,8117553800061971488970),(1360,1121530463204868153),(1361,15975362285431414972430),(1362,927841585306673206),(1363,14905446625006609326090),(1364,117570471175457090184601610),(1365,130307833036971),(1366,113808983597131),(1367,118761685909711),(1368,262473514573395310948597170186),(1369,13726043990878331764818),(1370,1040445877025063113),(1371,986406529787338927),(1372,1121523865060548665),(1373,76473708738656327737770163),(1374,129207314809039),(1375,15089733922307694649371),(1376,13893189713),(1377,127558852329623),(1378,114363101986891),(1379,4612122917624927993887),(1380,1058460275534569670),(1381,1117015867454570701),(1382,86441553801713007995387935),(1384,114859759342597480827494432),(1385,14942272563556993196059),(1386,1026944424931295389),(1387,1441184319908610073),(1388,102816485294234),(1389,1139531114798727325),(1390,127005405601937),(1391,1058449279075868826),(1392,119861331804371),(1393,109413152407694),(1394,8670987648019868377263),(1395,129207985717422),(1396,28723388447),(1397,136349911097375),(1398,66498447071048940483936400),(1399,9187446931491174793366),(1400,8486511180284925698087),(1401,68915671633582329186009230),(1403,1135030266030170142),(1404,129207784546474),(1405,113259361722383),(1406,968388282987135121),(1407,12322888959833724805134),(1408,2072606),(1409,1441247542431383584),(1410,175925887361056),(1411,1121523865061097589),(1412,1035941169831927838),(1413,118209782366383),(1414,1135030261869445181),(1415,1612347497450889254),(1416,68723436568618),(1417,19949416053143706691321866),(1418,837768498281513018),(1419,118209849516198),(1420,11812593834),(1421,846779546699481242),(1422,102816149790893),(1423,1035883994690215951),(1424,1135036313881682090),(1425,98967590600734),(1426,309514329630169992153807454239),(1427,100617260753049),(1428,1040445325658235025),(1429,102816753819818),(1430,101716571013289),(1431,127004733890631),(1432,1134986279256711183),(1433,837765749569536142),(1434,1139539913509036205),(1435,842269349196808334),(1436,1135026963334570077),(1437,100617059385486),(1438,136351522848936),(1439,102266863739030),(1440,833266548525547670),(1441,188030850195478),(1442,833262699832221838),(1443,75263159357832243644145800),(1444,122408351372412926619615298),(1445,1053968768856514614),(1446,1139513522210095274),(1447,1058470170803527855),(1448,128651249950750),(1449,623986463087249792682428973088),(1450,127008761053359),(1451,96768768680081),(1452,981863889644036127),(1453,792729753094504593),(1454,3948013103325701980174),(1455,990912328639144093),(1456,8375664084311025746090),(1457,1135026959375114270),(1458,123324084749811355643969586),(1460,1058466322915647630),(1461,136355079921832),(1463,1117015867252736089),(1464,9298212975317508284491),(1465,15369764897),(1466,76170591758951439579480094),(1467,128104850071694),(1468,1053962173465305230),(1469,927841582420713487),(1470,8670996655768945770638),(1471,1040433780853498025),(1472,8707921672960638042284),(1473,1062978719843836079),(1474,6863017558368784269462),(1475,114363102257303),(1476,1135036313881641130),(1477,129665559276916373820473366),(1478,13355924648408021327914),(1479,129205167063215),(1480,1121514516997619865),(1481,1666395640378908759),(1482,8412728729038313152669),(1483,8412557571359201657000),(1484,1711489367120257131),(1485,9150625516330956480680),(1486,122406174417886809864421391),(1487,981888085410529436),(1488,8043618185727237677083),(1489,990912328102273181),(1490,1711436585058926621),(1491,68915671624569631903293594),(1492,1058448728514674833),(1493,8412557571909225906329),(1494,13356171447),(1495,8412557571909225906343),(1496,1053962173465026702),(1497,1139513522210095258),(1498,810742502202212376),(1499,8486430115490425069607),(1500,202317387923503),(1501,8265123242997524987979),(1502,963870386016215063),(1503,118761685925911),(1504,1008905284121591904),(1505,1035926881885814886),(1506,247614909629780805311978291224),(1507,1117019163639275559),(1508,3473467),(1509,1414224295265525786),(1510,3367548648892281095422663763606074239930875922),(1511,8412557571909225906326),(1512,777516413555760094553382961196),(1513,70730204164734479723012267),(1514,1008919572671488015),(1515,63),(1516,14363025557),(1517,101716705263788),(1518,126454038577185),(1519,1053944579131293735),(1520,86441110967250403264217105),(1521,13651072556336153288754),(1522,136904701304985),(1523,828762948696719399),(1524,936862535235256395),(1525,481941789944037418),(1526,1135036313881764015),(1527,3383355),(1528,1135043460169736285),(1529,12765556774406822780959),(1530,3357586677029776121870),(1531,127558851551271),(1532,113811266068646),(1533,6899906540717217112215),(1534,34088149114895),(1535,1040432681274704047),(1536,936862535503691847),(1537,117269494108169190139822114),(1538,123617277192007762168963106),(1539,14955417426364607916704153666395979791),(1540,127008761372847),(1541,2914864804417272725521),(1542,842269349196734606),(1543,136351656902713),(1545,1558361475721682970),(1546,824254950418817166),(1547,4026916896),(1548,1540340480075300951),(1549,166029410254886),(1550,123314123386407213708361757),(1551,409860003831472150),(1552,4612095878432226017311),(1553,247715023680618510),(1554,8043744286519219970071),(1556,1468229559589126215),(1557,1062978719843836077),(1558,2535548817784198423396314847182882),(1559,623976789503702350425024282656),(1560,62870673551084263922843784),(1561,2028404387190474015736716469723150),(1562,55617266144289887205113992),(1563,9150593980132072341536),(1564,114857251076358489888112700),(1565,75263491412736369298186390),(1566,13651032017342168522807),(1567,13651612981694099316791),(1568,9298212975316300472413),(1569,623988277582909994478114914452),(1570,936862535504150543),(1571,30226355597675110175358986),(1572,1026919682966642856),(1573,13208350699117684908079),(1574,53881573195826),(1575,86447494243346117275418638),(1576,927843781712404495),(1577,61355900210246847889096721),(1578,65289853522512868277403784),(1579,539796867865341181457382948896),(1580,31738066265497961972989986),(1581,436897547668668448),(1582,1117012566837813275),(1583,981883686357368922),(1584,6862837345655286128655),(1586,1135035762783133774),(1587,9298140900131283918875),(1588,1026938926433222801),(1589,8043600154838469697559),(1590,626466576730762747728709083290),(1591,1040450275608486038),(1592,67797767440828522424378892325744795677),(1593,8670987648569691291822),(1594,102266930913460),(1595,563013732277125182),(1596,1040455771018895529),(1597,810742502202245148),(1598,702640713217220636),(1599,8634085150470546735193),(1600,7895909108658951888924),(1601,10469777441),(1602,128657893703713),(1603,1139531116342124698),(1604,126450683093025),(1605,1139547059999432732),(1606,24830951459),(1607,120410617757789),(1608,13355924651156800397354),(1609,109416420733248411758051358),(1610,941305654340468768),(1611,981897980947316763),(1613,123159932780577),(1614,1053956124741918895),(1615,113259898847265),(1616,68917073739273562312286415),(1617,1134992876326101023),(1618,981897974974726225),(1619,13356005718149586182223),(1620,104576031409769848825667615),(1621,15033663521),(1622,113256207884318),(1623,1441185969646010415),(1624,202317387866183),(1625,96723215973969593140379680),(1626,8633859946850014077069),(1627,127558852731055),(1628,11806704430571552440352),(1629,113813212414094),(1630,16644833313),(1631,123157516566561),(1632,2842686),(1633,792727002435534894),(1634,396364600662540310),(1635,1540347076876484630),(1636,91268995072049),(1637,510087819850964747648875356175),(1638,91277847448039477437923375),(1639,8523382168583667310797),(1640,11806956639297510801440),(1641,1855536377958367264),(1642,12322785372643577421855),(1643,12986944727088460570656),(1644,68916852234211894783967389),(1645,240186966941153587736965496846),(1646,2287643980713756409881),(1647,31738066224965565326655522),(1648,623992510225402357352665432106),(1649,123313975794438577060413468),(1650,481917599077490714),(1651,12483715221),(1652,1441220603389673501),(1653,113811735830698),(1654,1116971875579453455),(1655,414381199336128538),(1656,1558295504688332826),(1657,136355146162275),(1658,1121521663957368985),(1659,936862535234707471),(1660,1139513521673158810),(1661,1414190210337841178),(1662,4026925088),(1663,1414162722278686746),(1665,1558296054712688666),(1666,1292566082363932698),(1667,3039294),(1668,57179973861424),(1669,96722736381154319212675104),(1670,202317387923473),(1671,3210012722241076453402),(1672,34088618942496),(1673,522467590393020466),(1674,471007626116393116615566973361070117437462),(1675,563008783467921468),(1676,12148154542),(1677,481939041164967978),(1678,1585320401322639377),(1679,1585320401054588960),(1680,127007485976746),(1681,2744382),(1682,4612122917624391122976),(1683,1026924631440031901),(1684,8265132240304329556001),(1685,104580717454789893985386522),(1686,856725237389638863758914142234),(1687,4612122911575868964893),(1688,3800425643785434152982),(1689,416),(1690,2809918),(1691,68917073743773313178796185),(1692,15089887043596923052066),(1693,3758489632),(1694,101708986712096),(1695,14351904695604249509903),(1696,32439284351002),(1697,9664077854),(1698,199027308986435),(1699,16616952421096962606098828193041743903),(1700,1115127104774112050517557689388554705292091402),(1701,34088887255057),(1702,1058466322848489614),(1703,9335115471218166620317),(1704,12322780866295170981919),(1706,4612167956919132602416),(1707,916146359718113035518801985586),(1708,15033630753),(1709,9298140911124588765262),(1710,111230473617514603169456158),(1711,1657393389530382383),(1712,12618036865563303231567),(1713,111230473617514603169456176),(1714,13651613032277540520018),(1715,1035927976699158551),(1716,8276094665860160089353458796740640),(1717,1010196854862999930253693624386),(1718,52174349017582079009859655311515041832),(1719,16980574304),(1720,1843230),(1721,68915671624570731414995094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501339,get4 s2501339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac042819b19d5 0x2a0441f892d1772 0x10ee28f86df17ae 0x22c26bc431016d) (w 0x32ac051801d16be 0x229c1e7810f1ab2 0x17bc368843b0742 0x147c36f888b0db2)) (q (w 0xf3e1ed83fd17ae 0x12cc26c8cab120d 0x8441d0843b079e 0x222c2f786d90da2) (w 0x2f5c1ed83fb07fa 0x8460dd851f0dbe 0x17bc1b986d11385 0x1e3c495879313e2))) (q (q (w 0x320c0908c8901b2 0x20fc496868c8743 0x14544d284aa879f 0x1b441e7443b89aa) (w 0x27c41b9843b0bde 0x147c36f8bd701b2 0xdc221dc10f0376 0x32ac09184d3003a)) (q (w 0x2f5c08783a10876 0x6ec28f86df00b2 0x2eb21b8c0650422 0x16410883d7050a) (w 0x1ab404243a180ca 0x29ec33882071166 0x1645eb83710c72 0x1a4458143718742)))) (q (q (q (w 0x81c09b803f03aa 0xe8402c8cab14f6 0x19c41b884db0422 0x353a01fcbd70c72) (w 0xfc5138adb1556 0x17cc1b884db0376 0x1941088a0506e2 0x794076897a807f)) (q (w 0xb8c1908b9f058a 0xa0c0ca8b970ac2 0x27b400685ed0aea 0x1bec29681751286) (w 0x19636f851f0be2 0x100c0ca85ed1975 0xd340ba89bd16d6 0x15c403240ed8df6))) (q (q (w 0x17cc11280ed13da 0x1b7c28f89ab0be2 0x3b62e6806080cb 0xf6c09bc2131a11) (w 0x1a9c24d41bb8a9e 0x21045f8840d09ea 0x79636388350e62 0x29ec087805f1245)) (q (w 0x79424382250426 0x6545958b97054a 0xdcc2ba8283050a 0x2b24002800d0bda) (w 0x3b40dd894313da 0x26ac042824500ca 0x1bec36f852d0a3e 0xfc5eb8175069a))))) (q (q (q (q (w 0x6542e6855c80bf 0x24942af406580be 0x2e4c40f41bb8ab6 0x7962948523105a) (w 0x2eb41eb836b0375 0x19602f80650bda 0x27dc49c89410b91 0x2eb41eb85f10bea)) (q (w 0x213c50341bb8bda 0x2e5c1cd8c2a8423 0x17dc1fc82110652 0x2141eb83db0a3a) (w 0x6ec5eb888b0db2 0xe544d589f700ca 0x2eb41ec803f1976 0x2e5a0ddc05f0bda))) (q (q (w 0x17cc2ca84030646 0x17c28e89f70376 0xfc65d839507ae 0x17e2f68bad07b2) (w 0x5340b48199179d 0x194112805f0292 0xfc65d83951356 0x17e2f68bad07b2)) (q (w 0x2bcc369823d13f9 0x19602e816f1356 0x1cc20cccb590f09 0x29ec0ddc791023a) (w 0x8a2108cbd70426 0x19410181b1029a 0x19602e816f0d22 0x29ec112c5f50d8d)))) (q (q (q (w 0x19404288630422 0xfc5eb805f050a 0x22d44488b8a80bf 0xa0c0ca8b9680cb) (w 0x1e42108c52d0502 0xfc4138835092e 0xa96420875317ae 0x2f3432985390b79)) (q (w 0xa3c057802d0196 0x22cc4d881f10492 0x1e442068213182e 0x201441a87a90ea6) (w 0xa9c1308857104e 0x19c44a886a30c1e 0x1b940f286390c9e 0x2be01f8bd713a2))) (q (q (w 0x1d4c171c1190f21 0x2f5c04280af0647 0x30c40a68222815f 0xff409a80770756) (w 0x2b2c21e836c86d7 0x61c01180270032 0x1dc6188223029a 0x16400e836b0146)) (q (w 0xc3c1428baa830f 0x2f5c31c8671040e 0x2bc02f8187021e 0x7460e88b9e86db) (w 0x744111814d06d9 0xfc10387030596 0x61c098810f17ae 0x27b20e8c0af00be)))))) (q (q (q (q (q (w 0x754162436986d2 0x744039836903be 0xfc0c3813101ba 0x2bc02f8059003a) (w 0x3424124862e80e7 0x215c1098c171166 0x61e31c867104c2 0x61c60b81cf1771)) (q (w 0xdac03983db197a 0x2b400e888b0db2 0x21402f8059015e 0x2dbc032407397ae) (w 0xfc1ed83fd1ab2 0x64c0488b2917ae 0x1cc1a6805902ea 0x164039894300be))) (q (q (w 0xc9c6b9407380be 0x1a441fe8bd3170e 0x5bc1018c151752 0xa94057c059181a) (w 0x61e039805f007e 0x31245cb829304f1 0x64c0a98b3c8327 0x80c60681870146)) (q (w 0x1cc0b78691182a 0x2402039c05f00b2 0x17c45e08467158e 0x20bc3c585f50ba6) (w 0x61e29881510a5a 0x32ec453848f0881 0x157a0c9c059140a 0x2ec09889310642)))) (q (q (q (w 0x122445041d1817a 0x249402c819303a2 0x18402f801d1652 0xa6c5d680a304fa) (w 0x2f5c0c3419380e6 0xa6c13e823d0326 0x1cc492803f0146 0x30ac36c839a830f)) (q (w 0xf641ed83951116 0x14745d78a051976 0x16401f8061175a 0x2f5c042807300be) (w 0x7465eb8d108327 0x2120eac5f51ab1 0x7545eb81df83a2 0x1cc0c98285030e))) (q (q (w 0x8f61428d108327 0x64c0ba80ed0df5 0x235c480419380e6 0x35645e085f108da) (w 0x236c0c3874d105e 0x24940a8882112a2 0x2f5c042815300e6 0x1cc2fa803f0326)) (q (w 0x81c6ac8d3c8327 0x5bc10180af00c2 0x16403981870326 0x17e5eb803f00be) (w 0x2954480853518bd 0x1b54193846d0be2 0x5545e08bb5162a 0x17c4ad8b33048a))))) (q (q (q (q (w 0x1740b78203040e 0x242440e40739ab2 0x1ca057c93d1232 0x5bc101805f1486) (w 0x1a4079407380ba 0x80c1148b8700da 0xa04129814b00ba 0x5bc14a827b04aa)) (q (w 0x2eb44b180df1666 0xa5402e816f12b6 0x1cda034c05f00e6 0x320423687e31366) (w 0x2464057881d1052 0x81c1228bd700d2 0xa040488d590406 0x2eb44b1827b0456))) (q (q (w 0x17c4ad8073052a 0x3c42f8805d02de 0x60c31c406982de 0x212c169897e80db) (w 0x27dc2bc88530456 0x14bc3f581b90be2 0x27da039c52b02a2 0x1cc24780bb19ce)) (q (w 0x32ec02f8bd7010a 0x240348017001e 0x1ce14d80a301e2 0x2be3f38a4b1085) (w 0x1640c1cbad07ad 0x224445e83db0e3a 0x1cc39f87e70fc6 0x1a4042895111b6)))) (q (q (q (w 0x2ba0c3c05f17ae 0x5840f841938be2 0x1d0439b867d145e 0x11b4669874b0e72) (w 0x222c31c846908d6 0x22441ed818282c3 0x255a129cbd70307 0x1ce43a08737157e)) (q (w 0x11b40b08cd30e96 0x17b412941619116 0x214122830102c2 0x305c0398bd700d2) (w 0x2140c381df0326 0x58602f8bd700d2 0x1a40b0828503bd 0x21ac437416197ae))) (q (q (w 0x342fd41878e76 0x77e1c486fe8327 0xe2419583f30e55 0x230c1ed89ed125e) (w 0x5844ed84810152 0x119c5eb88910bea 0x94e2fa816113b6 0x31a213cc28503a1)) (q (w 0x60a152c1610152 0x14c429685d308ce 0x94c13c805917ae 0x60e2fa8253054a) (w 0x24e400c806b07ad 0x1a44ed80a90696 0x17d402e816f0406 0x229c0ef8afc80d3))))))) (q (q (q (q (q (q (w 0x2a4405488c31336 0x2140c1883b13b6 0x1a62fa8bd700d2 0x17d44ed834b1271) (w 0x3c577406980d2 0x584054834b00d2 0x12144ed40698bea 0x17d40348d5900e6)) (q (w 0x229c5378afc80d3 0x7402c834b117e 0x28c461810f16e6 0x1ce1498c3480d7) (w 0x22c05b843906cd 0xe40ec8071114e 0xd0424841619532 0x8c01380190116))) (q (q (w 0x1cc0b0815502d2 0x740358cab16e6 0x1a408786c700b2 0x10dc26b40238146) (w 0x8e0118d58804f 0x1ae3c581130ed9 0x16400e83ab00ed 0x32ac087816187fa)) (q (w 0x1d8c03589230246 0x2141038b1c80d7 0xc2c459830f1232 0x1441098c3282d3) (w 0x1d643b5816f010a 0x1845eb87630ec2 0x1a42fa8cab0eae 0x241c2d18a7e8307)))) (q (q (q (w 0x17d465541df94b2 0x1d141038a5884a7 0x1a43b18257010a 0x60c3af8cab0eae) (w 0x1da43b087590ed6 0x2f5c2f887750bea 0x17c452c87748307 0x2c44066855484af)) (q (w 0x15c100819b0f72 0x86c10b80850e26 0x95c1038213043a 0x1d745eb87610ed6) (w 0x17c43ba82d30306 0x95e2fa8cab0eae 0x130c1f782d91465 0x223c4488a231462))) (q (q (w 0x121439a828b025a 0x1d843ac876b08ce 0x17c43ba85f50ed2 0x9e60c1875d17ae) (w 0xf9463e87050ec5 0x28b4042429387b6 0xa2c53d82070426 0x118c65580a50e6a)) (q (w 0x17d40c1875d17ae 0x52c12f896c854b 0x29ea047c437011e 0x2ec39a828b025a) (w 0xd140058cc9011e 0x2f5c1528017002a 0x9e449081830eba 0xa9212fc5f50ed2))))) (q (q (q (q (w 0x97e13c825f069e 0x1d5c3b1821d0055 0x4943898c7d092a 0x22ac5d4841d00ba) (w 0x1d7c3b487610eb2 0x260c3b1402b82e6 0x9e61ed83e518fa 0x26e42a788a511a1)) (q (w 0xa9621a83730ba6 0x260c02c88a707b2 0x10142f887750eda 0x17d43b4827917ae) (w 0x64c05c434f8ec6 0x1cd420c8941086e 0x1c4c10e8a7b0516 0x1d743b1834f024a))) (q (q (w 0x17d45eb825f0306 0x21402480628173 0x87437a87710056 0x14cc3b487590e26) (w 0x14405089368093 0x60c3ae8bd70eae 0x332437a877080c7 0x2140b9802b00ae)) (q (w 0x2e40248cab00c6 0x1dd42fa876904f2 0x95c3ae8bd70be2 0xae12f87650306) (w 0x284024cd3508a5 0xcd42028bd70eae 0x97c3b281830eba 0xf5c4b184168173)))) (q (q (q (w 0x1409c42798bea 0xa2c39a8279001a 0x87437a8a7b0ee2 0x1da4092871318fa) (w 0x2f5c2f887750bea 0x1d8c12f81830eba 0x496015876f0172 0xf641ed82a5114d)) (q (w 0x1d8c092805907ae 0x1db4015876f0172 0x17c43ba85f50ed2 0x255a015c40517ae) (w 0x1a8c144844d143a 0x22d453d870307d6 0x26e446840b98dea 0xf943b183d506e6))) (q (q (w 0x1dd42fa876907b6 0xd0404741258be2 0x1cd43b180bb069a 0x21409288fd00c6) (w 0x32ac05c87711752 0x1da43b087590ed6 0x1d742f887750bea 0x10140c182570ebe)) (q (w 0x54196825f0eca 0x4400b8cc90016 0x2ea031cbd70056 0x31f447e873517b2) (w 0xcb400a800b00c6 0x1d742fa87690056 0xae12f87650306 0x1dc41ed8abd0ec5)))))) (q (q (q (q (q (w 0x1acc05c850d1a3e 0x442268cc90d3a 0x1d643b5832d002e 0x2f5c2f887750ec2) (w 0x1da465581830eba 0x119c3b284050bea 0x18e12f802b15c2 0x31f43b180591141)) (q (w 0x17d43b4876d07ca 0x1a745048756811f 0x18c047850d0d66 0x1d9401584670862) (w 0x60c3ae840504be 0xae2fa87691956 0x11943b288c10ead 0x55c66440638082))) (q (q (w 0xa2c04c830f04de 0x122423b87350eca 0x32ac0c1875d17ae 0x316c3b1408f8bea) (w 0x196c031808f1142 0x143435d86711152 0x1d745eb876d08ce 0x17d43b48cab0306)) (q (w 0x1a1c3ab40638056 0x241c3078a7d0182 0x1d745eb85f1116a 0x17d43b48cab0306) (w 0x27ac047c7650056 0x18e01580630133 0x29f40608d0f0ead 0x60c3ae8bd70be2)))) (q (q (q (w 0x2e601585f51956 0x316a015c02b0131 0x1da4655802b08ce 0x23a015cbd70bea) (w 0x18c01587630696 0x29ec60289568057 0x5c664888f0e06 0x1d9402c83d70172)) (q (w 0x31f41f582930ec6 0x32ac01583db07ca 0x1da43b087590ed6 0x2f5c2f887750bea) (w 0x330a015c1830eba 0x1cd2031c2070426 0xa74060875d19ba 0x2f5c0158953052a))) (q (q (w 0x1d8c4308712811f 0x2540c6816516ae 0xac142875d0542 0x23740b440998e6a) (w 0xa640348c7b0ec6 0xa142fa87690be2 0x2b043b140b98056 0x19bc46d8a3b0a16)) (q (w 0x26414f8c7b02d2 0xa143b485f10172 0x32ac0478bd70056 0x29ea04cc7570bea) (w 0xac14285f51956 0x2f5c04c80850426 0x16c0f980848133 0x15ec1ea819b0082))))) (q (q (q (q (w 0x1d8c1ed8c7d0b46 0x28ec28587710b02 0x23fc46d89870bca 0x19a4335866f0c96) (w 0x1dd42fa87690616 0x24645eb802b050a 0x17d465585f10132 0x18a430d81088133)) (q (w 0x5543b181690cd2 0x1db414a829900d2 0x94c060802b050a 0x12b406d875717ae) (w 0x17d43b485f11672 0x31ea05cc0990966 0x1cd40b4829d053e 0x28bc44580950cd2))) (q (q (w 0x12b4060802b050a 0x17d43b485f11672 0x1d7412980990966 0x2665eb87570172) (w 0x264389821d14f5 0xac142825317ae 0xfc687875c8133 0x31ea01fc7650ec6)) (q (w 0x23c6068af30312 0x1c4c0208051010a 0x27ac01f862d0d2e 0x173c3b680dd094e) (w 0x2643ab83730056 0x374149803e811f 0x17d43b4808f07ca 0x1045a2403f8eae)))) (q (q (q (w 0x424103808518f6 0x22a418788b302d2 0xac14285f10ce2 0x1d5c01f89530c72) (w 0x332c505403f8056 0x1a43348763121e 0xa641398c7b02d2 0xdcc14285f50ed2)) (q (w 0x254c2f881d30132 0x2f5c129803f0182 0x74a047c7570056 0x3044a985f1047e) (w 0xac5eb8253007e 0xa14518403f811e 0xbbc2f889190056 0x17d4655803f0ebe))) (q (q (w 0xfe0a589948057 0x279a047c0131339 0xd1a04cc97502e6 0x158205cc549032a) (w 0x1dca05dc36f032e 0x7842bc402b8056 0x376452879281b7 0x2a12092c21d0e5d)) (q (w 0x32ec19541398026 0x126a0b2c34912ce 0x146c529416991c2 0x180c4dd86bf0b82) (w 0x1fc20c1c37d06f6 0x2e343d341898bea 0x2c420cbc13f0286 0x1b442c1856b0b62)))))))) (q (q (q (q (q (q (q (w 0xbbc16987071792 0x284c07f826c83a7 0x19c4143822d0e76 0xb4c17786390cb6) (w 0xb5406884cc83c3 0x19f411a842f07de 0x18e430887c30d5e 0x29fc1d182d305de)) (q (w 0xd6c514422d83c2 0x16a414483a303a6 0x2f2449d88cd0dea 0x1c1c21686390ce2) (w 0x160c53f82ef05a6 0x205c0c5824484a7 0x159c2d783c7089a 0x180a12bc6a30d2a))) (q (q (w 0x215c12b85bd0106 0x19f41ab835d0aa2 0x22d442688050f52 0x1c1c21689d10dca) (w 0x160c53f82ef05a6 0x1b2a12bc7f10352 0x95c18d8a750a32 0x29fc5e486d10b4a)) (q (w 0x51c3f885830f86 0x213410d87a9042e 0x2294116879084af 0x8d4217851f04ae) (w 0x20143d4825303a6 0x10b431c8611109a 0x29fc17782d30e0e 0x74e3f8885b0b06)))) (q (q (q (w 0x1fc40e981e10f21 0x78656b8a9c83a7 0x19f2116c4df1745 0x223c44884b507c2) (w 0x22d446d8cd708de 0x28bc03f84a084af 0x97e45a86ab0196 0x39a136c3731399)) (q (w 0x27846978a310c4e 0x22aa073c4cb116a 0x34ba139c013001a 0x27468a427987ca) (w 0x11241e54293881e 0x23da14fcc5b07ca 0x93451842a184a2 0xa963e18a1d0e0e))) (q (q (w 0xe3c1a5805d07b1 0xc2e1fa8ac885ab 0x2d8218dc1731751 0xaac339434f83b2) (w 0xb021adca2f1462 0x5c40ff86e9069e 0x12b45cc82c4869f 0x270c2b583730336)) (q (w 0x16844b243698b06 0xdae2f786c5161e 0x1d4a1b6cd2309e5 0x47452c436f8bea) (w 0x106c4f54371843a 0x11c51c8be0872b 0x1ee418289648737 0x12d425b88fa860b))))) (q (q (q (q (w 0x227c0f482b28743 0x11c40b43f5846a 0x22443c340478e62 0x103441a43118622) (w 0x24dc0618c60881f 0x2541b74417945e 0x10e61968be8886b 0x66c0db8beb10b5)) (q (w 0xf641b98bd710ae 0x1a4221dc34b00ba 0x174427843b0272 0x1744b180de8273) (w 0x17ac42f443b8696 0x16e42c085d90b7e 0x17bc37386d10ad2 0x146448682cb0e12))) (q (q (w 0x129464e87db046a 0x3045eb885710b6 0xd2c02e83d906e6 0x4e609c843b0fe2) (w 0x110c02f8d0f0fb5 0x4e44138bd70182 0x1744bc41399a42 0x2cf402e89768877)) (q (w 0x10f621d8ad9058a 0x2cf41708aeb0271 0x110658c843b03b2 0x4c00480b50645) (w 0x94412a8139021e 0xb04348843b167a 0x4e2128c43d0882 0x94410f8731023a)))) (q (q (q (w 0x4e63c8843d1632 0x94642d8b5d1069 0x1c0a21dc20703fd 0x2cec02b8731023a) (w 0x5bc21d879117ae 0xb2416282cb14ee 0x1b6a21ec1b70877 0x2f5c08e854f050a)) (q (w 0x4e440b843f10fa 0x4744c7443f8f22 0x10fc3ed82fd0e62 0x9cc5c78207036e) (w 0x2d3a17ec7310f22 0x2f5c28e811d18a6 0x443c8873105fa 0x10f4060804100ae))) (q (q (w 0xbf60db8139102e 0x2862128c3e904a1 0x237c30784ed14a2 0x241c2f788b50966) (w 0x147c60443e987ce 0xb7c0e6443d85fa 0x12b406b85f90966 0x17cc1b9837f10be)) (q (w 0x10ec28c819b1a36 0x30403d843d10ae 0x1bf430788411432 0x22d460583e90cd2) (w 0x201402082a71116 0x2f5c42d87a9109a 0x125417e88170f22 0x73602b81bb0e62)))))) (q (q (q (q (q (w 0x183c50c80c10725 0x205c3c88bd7116a 0x15c0dd873105fa 0x10412841cd839a) (w 0x73417e881717ae 0x73402b8730839b 0x350c69d41cd80ba 0x15840ca80be84a3)) (q (w 0x1444c740bb8176 0x202c61087e085fb 0x1cb21f4c2fd1032 0x1a1c696443d823a) (w 0x76c0ec8a5c887f 0x1c5408c871083b7 0x4a408e87368883 0x6d42ef41298882))) (q (q (w 0x34416982b48883 0x29941cf8700889b 0xc4302868f14da 0x22d434a83c70796) (w 0x33c1be84a0873f 0xa4e065829286fb 0x35b2232ca3d0791 0x11b60bf8235050e)) (q (w 0x350411a81ef13e5 0x704186448185f6 0x99430082cf0562 0x18443388289050e) (w 0x1d6c37f89928563 0xa2c5184489802e 0x125e23385d28923 0x2f2a252c0c11a81)))) (q (q (q (w 0x303c53d44cd8c22 0x13b611a867289af 0x10862f785190841 0x13ce5eb8813102a) (w 0x1fb227ac4051951 0x1b6229ac7ef112e 0x31642d4453997de 0x312c3e345558b56)) (q (w 0x28ca2adc7ef0fda 0x12cc447455d87de 0x15c637785c48acf 0x16563f38c5b0fc1) (w 0x33922d0cc5b0f95 0x4543bd45a3846a 0x124e18f8492822b 0x27822d2ca9f0951))) (q (q (w 0x1d7423387d1022a 0x18f43e085f50fba 0x34d43d741158fb6 0x23412a82c28b5f) (w 0x10c408a80d901ee 0x9145de891e8b63 0x1f6c1d78a908b93 0x16c4170808d01ea)) (q (w 0x1f545d18b5f0862 0x17242b3811501b2 0x1f44233873d0236 0x45406c863d0496) (w 0xebc24287da875f 0x12cc4d28b5e875f 0x92c3e88467111e 0x1f4409081150c7a))))) (q (q (q (q (w 0x33c21d7c3af0496 0x33c08485678062 0x223c1a983a10bf2 0x183c2d7809d1122) (w 0x19d409088b50d56 0x1f4c12288b50d46 0x1f4423387c90f2e 0x16c63e7877b0496)) (q (w 0x172612581210fa1 0x3f402c80b300e1 0x89c3e5871b0076 0xf6c2598a0d1a3e) (w 0x236c2e48891111e 0x1f542d88881116a 0x92c3e8811508ce 0x2ce3e7877b0c7a))) (q (q (w 0x1cf408d87c1185d 0x119c1d787cf0166 0x1dec31e824b0fa2 0x3f61258cbe8167) (w 0x2b5401d80671a6d 0x30451740298052 0x1f741698a3080cf 0xe6a08dc7c701fa)) (q (w 0x18a1d7c629121e 0xb4c52c87b90336 0x17262eb89068b63 0x16e22e7c1851859) (w 0x11447a45d784c6 0x186e0af826a8bf7 0x11ba240c4811845 0x3f464a461d8c0a)))) (q (q (q (w 0x260c12587d108ce 0x1f4444883f30e36 0x2f5c07e84670496 0x15a40d483828c43) (w 0x18843eb8b4b0842 0xcac2188b5f0f8e 0x1f642c18495022a 0x1b3c25987d506ca)) (q (w 0xfbc47d868913a2 0x224444783a30986 0xef45eb846701fa 0x1f243e9824b0fa2) (w 0x108451585688707 0x1f645eb87d71696 0x1de447d86890b06 0x1f2c3e487d306a2))) (q (q (w 0xd941c1851f0fb2 0x1b3c44883a30f96 0x223c26187d513a2 0x92c3e889e50f9e) (w 0x22441f280fd08ce 0x92c3e8846701fa 0x10b452943658856 0x3f462d43838812)) (q (w 0x18f41b287da885b 0x92c1f287d086cb 0xd9437c85a08c43 0xf6c3e289e50f9e) (w 0x1f4423380fd1122 0x1f2a2d0c8830496 0xe2462b4627885a 0x17c43ee862710ea))))))) (q (q (q (q (q (q (w 0x3f423384930276 0x16841b2824b0fa2 0xfcc448413b8c7a 0x92c3e880fd08ce) (w 0x4ec098871b0c7a 0x10b2059c0b3022a 0x2afc33e411588ce 0x10426183f10212)) (q (w 0x21d41ea87dd0e36 0x4543e5838909b6 0xe643e487970fa6 0x2cc3e3877b0b42) (w 0x22d4307888f06ca 0x18f407e889107b6 0x45612587d108ce 0x27447d8d3f19e1))) (q (q (w 0x2fd425a80d106a6 0x4543e786750b5e 0x274444886a11226 0x119c122888f0e12) (w 0x3f43e487970fa6 0xd941cc824b0fa2 0x2cc3e3877b0c7a 0x16d468d87d8822b)) (q (w 0x1f2c15c84a110e6 0x13401780310e36 0x244c33080d10086 0x3f45fa804113a2) (w 0x95c1f686188087 0x24c02186050bf2 0x22445fa8c1f096a 0x1f243cb87d3111e)))) (q (q (q (w 0x92c3e8846701fa 0x18f42d081e706ca 0x1cf405987c70ef6 0x1f2a021c115090a) (w 0x16841b28ab70c42 0x224402187cf022a 0x92c3e8846701fa 0x8fa021c7db0c7a)) (q (w 0x2ce16180f704aa 0x1f4208acbd719c1 0x4ee07e87cb18b6 0x18ea12bc46b1375) (w 0x2cbc2de42b9859e 0xbce04882f286cb 0x2dfa1cccbf11081 0x9ba0b5c16b00c2))) (q (q (w 0x18221eac7cf118e 0x10344868cef0bb6 0xdcc1e343ed846a 0x10b62c1842087e3) (w 0x6ba249c5f5109d 0x13545af44db838e 0x16d61ed85148b43 0x2f5c2498b730e05)) (q (w 0x18862498b728bb7 0x24ba313c0a9167d 0x2dcc0ef462d8152 0x124c41d8bd70972) (w 0x5443f582d71202 0x1f52317c153029a 0x90413e874d0516 0x12ac2e98457090a))))) (q (q (q (q (w 0x77c39d84b3050a 0x2f5c29685310c42 0x5440a689011076 0x1fac5f7866902a6) (w 0x90624982d70bee 0x16c4142800d04f9 0x2e443a6812d14be 0x243450987d50456)) (q (w 0x2f5c2fb82410182 0x240416984931076 0x5440a9814d05ae 0x20bc3f58bef0cd2) (w 0x27642b2412d8c5e 0x1e8c2908583054a 0x124c41d8bd70ffe 0x1eec40842418436))) (q (q (w 0x9044258a5503ae 0x77c43384b9105e 0x124c41d83270a56 0x240445a86950fd6) (w 0x54c0a8814d05ae 0x4b432f8b7317ae 0x1fac5f786690db2 0x5440a684931786)) (q (w 0x84c2ed412d82a6 0x2604588427d810a 0x53416b89010fd6 0x8d4295815302a2) (w 0x14ac57388d50faa 0xc9e09687eb0a5a 0x157414284970a19 0x8d4129826b0c42)))) (q (q (q (w 0x23542a487d502ae 0x14b429085310a56 0x236c09687ff0f46 0x170c261884f116a) (w 0x345c31c865b0e0e 0x1fac16983271096 0x2404249883b17ae 0x54c0a8814d05ae)) (q (w 0x24041698bd704fa 0x5440a9814d05ae 0xa946b5412d8fd6 0x316c51d8a970436) (w 0x1ffc3d185211aaa 0x222c36c84931076 0x61450e427d97ae 0x15943818a7b0b52))) (q (q (w 0x1ffc3d185210482 0x2f5c44586d913b2 0x906249883b0b06 0xb7421483eb0cf5) (w 0x31dc447850b15a2 0x259c4ec82411a2e 0x14842c1827d1022 0x188422187ff0f46)) (q (w 0x5345918ae911b6 0x124c41d815102a6 0x222c37e86d90cd2 0x14bc2958b831096) (w 0x214a120cbd7025a 0x90642782410be2 0x223c23385d31679 0x124c41d852d0a62)))))) (q (q (q (q (q (w 0x54c0a68d11050a 0x904042862102a2 0xfbc2e7427d97ae 0x14842ee8bb90b52) (w 0x124c41d87ff0f46 0x18846888c170426 0x904042888b0db2 0x214a193c27d17ae)) (q (w 0x9f425983270bd6 0x9040428c170596 0x2f5c29785310c42 0x9f61f98d0c8483) (w 0x132c41786cd0ed9 0x12cc16b89010972 0x4b4249883b0652 0x5340a981510482))) (q (q (w 0x174c2ae8d3c825b 0x119c59e846915a2 0x223c48386690dfa 0x14b429085311116) (w 0x20ec5eb87ff0f46 0x544120865f0926 0x4b6096814d02a6 0x2dcc09682d710a5)) (q (w 0x8542fd412d8926 0x5460348790829b 0x276a0a9c1690a15 0x3d4491416988ae) (w 0x11449b40f5821e 0x21bc06886a8842b 0x33b41fe8b6e8483 0x24dc38486a1089e)))) (q (q (q (w 0x9144b18c9d010a 0x1a402f800d0326 0x544202809117ae 0x5a420e80a302d2) (w 0x15344b1851e82a3 0x344654169801a 0x5440518d590252 0x20ac12087e682a3)) (q (w 0xff409a85148483 0x54600a815085af 0x212193c3fd19d9 0xfc4a9841717f2) (w 0x2c6c0de432997ae 0xca44e7832702aa 0xa8c491802b0216 0x183c28980bf15da))) (q (q (w 0x23c42538437116a 0x32ec473898d07fa 0x2445eb819307b2 0x258c00380130156) (w 0x4b40a8800d002a 0x1cba05fc5f50f22 0x42e38d872d1896 0x2bca0decb770abd)) (q (w 0x6f42e98591053a 0x29a436b41bd825a 0x32ac45942a394f2 0xa14058829d1886) (w 0x153c47140b18ba6 0x6f404282a30162 0x18e444586710db2 0x25f419084370be2))))) (q (q (q (q (w 0x258c0098bd70832 0x129c0c983db017e 0x2ac24783d90946 0x54400a800d1976) (w 0x29e43f840ab825a 0x14640cd85bd046a 0x1f6c42d885717d6 0x2f5c05587090dce)) (q (w 0x129c1b98963080a 0x544006801507b2 0x2ae00a801302d2 0x2c6192843315d9) (w 0xf641ed837302a5 0x5600680150326 0x52055c0ab0839 0x2d8c00a40bf8972))) (q (q (w 0x2aba0a9c7870f0a 0x115c22d8a611282 0x29405541698156 0xb1c07d80c68327) (w 0x53c11f8a2f0182 0x15e45c480db03c6 0x11c43f240c78a3a 0x1fe43cf882d0e8e)) (q (w 0x224463380bf098e 0x2445eb8a2f120e 0xf5207dc0910482 0x2f5c31c865b129a) (w 0x1eac428861c837b 0x223425b8755100e 0x8bc0a3429d9122 0x2b4c318820f0416)))) (q (q (q (w 0x1fec41c8af1115a 0x126c14e87d10f42 0x196c01681bd04be 0x24dc51786ab0c9e) (w 0x9cc04288b50c72 0x3ee0488bd701f6 0x20c442c80bf1079 0x2f5c063819b01f6)) (q (w 0x298421984370122 0x5a438283db08ae 0x116c00683d906e6 0x2ac0a8819302a6) (w 0xb414e40bf880a 0x5449b8a2f04be 0x21200ac09117ae 0x541208273026e))) (q (q (w 0x561ed809117ae 0x294c36c85c90b4d 0x5441588371116 0x24a42a585170a9e) (w 0x10145eb8153017e 0x5a438283db0026 0x64c00683d906e6 0x1dea00ac0ab08b6)) (q (w 0x1fc46078c1f12ba 0x344205fc09104e6 0x196c05f8085181e 0x17c441a8bd70c72) (w 0x560a88193002a 0x5600a81931ab1 0x116c00a800d12c5 0x116c4f740158156))))))))) (q (q (q (q (q (q (q (q (w 0x2c1c39840bf8156 0x42c28c854f14a6 0x1c24361814d0e5e 0x18e432d815d11de) (w 0x20f408f8214818f 0x26bc49b40fb8e5a 0x3ec05280c7022e 0x115c2028091010a)) (q (w 0x91c0408652818f 0x294c2de89c1005a 0x1f645a58937145e 0x1b9c3cb87c901fa) (w 0x3ee4e886cf0e12 0x3472085c9690add 0x20fc06b8605183a 0x8d408588030e5e))) (q (q (w 0x16f42948141046e 0x1b9c44586b314a6 0x42e4e886cf0e12 0x47e5fc82071445) (w 0x47c3a741378ea2 0x42c49681370a32 0x45c49b8a2f005a 0x147c4948091014a)) (q (w 0x3406380fb17ae 0x1254202809117ae 0xe24195835106e6 0x2fc0098929082a) (w 0x2ac0a880150a3e 0x229c44e40c7825a 0x2ac20a845b018e 0x29e43be40c7825a)))) (q (q (q (w 0x16f42b782350336 0x274449586e70d9e 0x1dec3c7878d0e12 0x129c0098929018e) (w 0x2f5c28f80bf06e6 0x540558151080a 0x116c00686d2817f 0x5600a80ab017e)) (q (w 0x343698ca107ad 0x4b400a80ab08b6 0x81c48c8cfc817f 0x144c5fc80f50162) (w 0x8140d9803d0be6 0x10dc1fc899f07fa 0x37c09688ab11e2 0x32ec1ec89631156))) (q (q (w 0x4a4659403d87ae 0x19a41fe8bd70426 0xf404285f51116 0x2fc00683d7014a) (w 0x116c0a88bd70026 0x228200ac0150156 0xf6096845908f2 0x7d2055c01508b9)) (q (w 0x1a5432783cb176e 0x106a058c8b50c72 0xcaa05fc32509ba 0x4b445040c7825a) (w 0x3ee096888081eb 0x22fa085c12d11e1 0x4b44e34117825a 0x4de096889a823f))))) (q (q (q (q (w 0x5520a0c12d090d 0x4b45484151825a 0x55609685ba82a7 0x123a0b4c12d09b1) (w 0x4b45424193825a 0x82e09684e4837b 0xd8a107c12d0dc5 0x4b447c4215825a)) (q (w 0xa7609683fe8483 0x2e5a151c12d11cd 0x4b45d34327825a 0xcae0968bae8653) (w 0x31b21b1c12d11c9 0x4b426843d5825a 0x105e0968b9487ff 0x33d220ec12d15a9))) (q (q (w 0x4b466c4429825a 0x11660968d268867 0xeaa22dc12d1481 0x4b462443ab825a) (w 0x11e609688a688e3 0x2df2243c12d0f29 0x4b40b0448f825a 0xa6096802882c3)) (q (w 0xf2a096c12d08f5 0x350c46c446588ca 0x124e24686c688f7 0x53c14a832b00c1) (w 0x128e1338a7a892f 0x12de3fb80a11685 0x134650b801518dd 0xc644b744d982a6)))) (q (q (q (w 0x348c6a844dd862e 0xc5c18a825c89cb 0xc5418984e484bb 0x1992289c7f509cb) (w 0x222a290c3190626 0x35644b5452b85f6 0x1344242847d0e82 0x1fd425b85211002)) (q (w 0x1c2427286a10d86 0xbec3bf852b0cd2 0x277a17dc8050f62 0x341c26e447d8386) (w 0x137602e81bc896f 0x346a290c5f117d9 0x14844018d450b0e 0x16f44028553045e))) (q (q (w 0x1b0c37386d10a76 0xc4c15387090bde 0x43fe8319062a 0x2f5c17d81e7062e) (w 0x425b87de8003 0x64008bd70a3a 0xbbe3ef82ef096d 0x348225bc2f11169)) (q (w 0x66c690452b836e 0xc5429588031a36 0xbec00082f10632 0xc2c4cc400185de) (w 0xbc62fa880485df 0x43fa88650ff6 0x12dc34a83150626 0xc5c18c8c4c8003)))))) (q (q (q (q (q (w 0x1c3a185c22b05f7 0x2a43fb431585a2 0xc5e18b83130092 0x24400087c917ae) (w 0x8ac36188ba896f 0x200425b82fb0e12 0x1f245eb83190626 0x330412e43138002)) (q (w 0x9fa12ec77f17ae 0x1044b18545047a 0x1fec3bf812117ae 0x334211ec0010f92) (w 0x19c411e81090556 0xbec31c860f0456 0x1dfc0908bd715d2 0xc4c3fd80010f92))) (q (q (w 0x261211ec25d0ff2 0x8f4048801500ce 0x1fec3bf812117ae 0x1fe4639825d0ff2) (w 0x19e3ef81e704ba 0x47e1c6811f0955 0x1dfc5eb80670a25 0x1dfc5eb84e480cf)) (q (w 0x13440aa88e8847b 0x5d417f86fa82ab 0x1fd4034805f14c6 0xc4c00087c9047a) (w 0x1f22033c4b700ce 0x147c18980010dbe 0x2f5c3bf851300ce 0x2f5c18588f680cf)))) (q (q (q (w 0x1f2418980670f62 0x24418b40678002 0x43e48bd700ce 0x24940a8400185e2) (w 0x33c0844067892e 0xd419d423d809a 0x244466d807b06ae 0xf940288a89124e)) (q (w 0x764111425d8002 0x36431a427f9392 0x52c0a482eb031e 0x4cc01d81e704fe) (w 0x34644e441498be6 0x79c099814914ba 0x2d6a099c03b064a 0x47453d4149843e))) (q (q (w 0x1014230418f843a 0x9fe29d85bd065a 0x25c2175c8790211 0x9ec140830d17f6) (w 0xbac31482850cd2 0x7fc02082070212 0x9ee0b881b71156 0x2af2175c4d50a29)) (q (w 0xbc652a838f0a1e 0x145217dc1b50655 0x2c7c5db42ff853a 0xc4e68281068617) (w 0x1f4218bc59d089d 0x21dc68e4319985e 0x4643c9432b825e 0x128c3e981f08677))))) (q (q (q (q (w 0x196402881f5027a 0x42f788ed0c72 0x118640b82130f22 0x12de000804f0bf1) (w 0x914272c091041d 0xb40658a4e8a1f 0x24dc517804908d6 0x144e000840d0b5e)) (q (w 0x4f40a185410f49 0x14b65eb88b48a57 0x2242297cbd70c71 0xd541b6453197ae) (w 0x45eb84ff0742 0x13fe0008a1e86db 0x15060a883271699 0x151626884850315))) (q (q (w 0x157e66a869512a1 0x2242220c2e50881 0xf0e5eb8cc50786 0x21b413886030771) (w 0xee65eb80010142 0xa2c04a81190cad 0x12465eb84908adf 0xf7419a8a65120d)) (q (w 0x1814320895702be 0x24dc06683c30c06 0x22d434a8659145e 0x222a2c3c00117ae) (w 0x1a54232459197ae 0x223a2d3cbd7116a 0x2f5c67745b197ae 0x139e20284e68b77)))) (q (q (q (w 0x1d22d3c3db0b4d 0xff41d580770052 0x1d65eb81f48053 0x7da0f9cbd703e5) (w 0x2f5c18741f597ae 0xc365eb830c83ef 0x422083cbd7020d 0x2f5c086410997ae)) (q (w 0x9be5eb826e821b 0x9c2135cbd704d5 0x2f5c49b427197ae 0xeae0008958861f) (w 0x27922e4cbd71371 0x2f5c33945cf97ae 0x17ee5eb86b08bb7 0x17ba30ecbd70e11))) (q (q (w 0x42ff45ef97ae 0xe00080028bff 0x1812301c0010c05 0x427c46058002) (w 0x433c44f997ae 0x18be00088fa8c43 0xc72318c0010cf9 0x42fc431d8002)) (q (w 0x17f600085fc8bf3 0x28ba31cc00114cd 0x2f5c50c463d97ae 0x195e00089be8ca7) (w 0x21232fcbd70e19 0x4569408597ae 0x19e60008abe8ce7 0x56a33dc0011625))))))) (q (q (q (q (q (q (w 0x2f5c452415b8002 0x1a265eb88968cfb 0x241a346cbd714a5 0x2f5c277469797ae) (w 0x1a765eb8a8689df 0x1c02353c0011691 0x45e646a997ae 0x42b246ad97ae)) (q (w 0x1ac65eb86f48acb 0x2e721c3c001070d 0x455446bf8002 0x1b36000879c8d97) (w 0x2faa27dcbd709f5 0x429b46d797ae 0x1b6e5eb89648a6f 0x35a371c0011839))) (q (q (w 0x2f5c5fe40d78002 0x127e5eb849e8ddf 0x34a37ac001180d 0x2f5c63b40d38002) (w 0x18365eb860c8df3 0x32e237fcbd718b5 0x2f5c4da470197ae 0x7c600081f08e07)) (q (w 0x11ba384cbd719a1 0x4184446f8002 0xade00082b68613 0x1c365eb80011a91) (w 0x351a387cbd71a61 0x2f12389c00117ae 0x2f5c25f47178002 0x1c1e5eb8706897f)))) (q (q (q (w 0xf8a38fc00112ad 0x2f5c68d43e38002 0x1ca65eb89a08e47 0x34ba395cbd71a15) (w 0x2f5c35c473597ae 0x1cde5eb891e8d73 0x2c9239ccbd71989 0x430c473d97ae)) (q (w 0x1d065eb88b88c33 0x18223a5cbd716a5 0x2f5c61b460997ae 0x1d3e5eb8d4a8e9b) (w 0x15723a9cbd71461 0x2f5c37b455d8002 0x8ce5eb82328def 0x35a23accbd717e9))) (q (q (w 0x4638475b8002 0x8265eb82088ec3 0x1b65eb800100d9 0x94a0efcbd703bd) (w 0x2f5c68442538002 0x18e5eb80628ec7 0x78206ecbd701b9 0x2f5c0c141e18002)) (q (w 0x2f5c07341838002 0x2f5c03240e78002 0x97e5eb825e80cb 0xfa213ccbd704f1) (w 0x2f5c6aa43e997ae 0xc165eb83048ecb 0xbf21b5cbd706d5 0x2f5c15842fd97ae))))) (q (q (q (q (w 0xa965eb82a48563 0xe823b5c0011859 0x2f5c1ad43a18002 0x45eb839e86b7) (w 0xa7e5eb829e8003 0xa4a1cdcbd70735 0x2f5c657429397ae 0x135e5eb84d6873f)) (q (w 0xeba058cbd70161 0x2f5c21643af97ae 0x1265eb8048885b 0x16ba276cbd709d9) (w 0x2f5c2ca45af97ae 0x1db65eb8d248b2b 0x345a3bacbd7136d 0x2f5c210477f97ae))) (q (q (w 0x14d65eb85348843 0x4ea30dcbd70c35 0x2f5c1f6413b97ae 0x46e5eb811a87db) (w 0x128a1c1cbd70705 0x2f5c11e44a397ae 0x9765eb825c847b 0x9ea0c7cbd7031d)) (q (w 0x2f5c189427b97ae 0xc665eb83188627 0x1182195cbd70655 0x2f5c689446197ae) (w 0x144e5eb85128f17 0x1d4a314c6290211 0x384464479590f6 0x76e0a781da8f3b)))) (q (q (q (w 0x2120a7c14f0881 0x6545c24441967e 0x7ca0a5cb6b0296 0x4240cac30d055a) (w 0x14bc30786710c9e 0x30c3dc47a392a2 0x1e4c67487568f63 0x1d5c39a87928f77)) (q (w 0x1b9469947578f0e 0x11ac23486208f7b 0x237c34b888514ca 0x1f0e2c886b30bde) (w 0x47420e82ff0e65 0xcec3aa847f1946 0xc9418f8793021e 0xbfc090884285ff))) (q (q (w 0xd1406342ff8f26 0x210c0e589d30116 0x1e4c0878ca30242 0xbfc19d875501f6) (w 0x15a40e3867a85ff 0x17ba192c37b171a 0x1c7a19dcb0f0d8a 0xe8c2ce473394ca)) (q (w 0x28c546459d86a6 0x1f2620680488f8b 0x7742b0831f0721 0x152c4fd82110bea) (w 0x2b940db81ff0a3a 0x174006801102de 0x2cfa0eec00d167e 0x9ec128400d801a)))))) (q (q (q (q (q (w 0x2fb4162851d0182 0x10cc2f981d91246 0xfc1428b2d02a2 0x6dc0ff805703ba) (w 0x362f6816f001a 0x80c5c2818d02a1 0x7745a088ae83bb 0x5bc00688ab1666)) (q (w 0x41c14781e083bb 0x1e4c3aa88510f56 0x1bd2108ca59059e 0x9ee13b8335151e) (w 0x33f469d82110311 0x164429786691152 0x28c0488203040e 0x5bc00688ab03ba))) (q (q (w 0x23343198b108423 0x19a408c873f0eaa 0x8442fa87910b22 0x80c10382050336) (w 0x3445581dd0146 0x6f2006c5f302de 0xdfc35b41dd8152 0xacc01982b48423)) (q (w 0x284c132863c863f 0xb3c0178a348ac3 0x8d45098d410eb2 0x1802319c2870512) (w 0x4843be46b78bf2 0x1f7e09087928fab 0x18444ae83030565 0x8d430e852f0c16)))) (q (q (q (w 0x1fd625985ba8fd7 0x16ea1b5c36b0841 0x39c67e47f78a02 0xf3429640e785be) (w 0xd7466f42df866a 0x7dc68f8249079b 0x1fe633486b3061a 0x422150c2a110f9)) (q (w 0x128c37782670f2a 0x1a5a377c52d0c1e 0x1a541ee83c9073a 0x73c3fc47958a5a) (w 0x2120e7c5ad0b56 0x24c30147fb97fe 0x1ff62fc83a08127 0x32c24c83c706aa))) (q (q (w 0xbf404243c7847a 0x20060f8852e8fff 0x96a401c21f0d8d 0x1802402c0a5003a) (w 0x68c2dc85f90a52 0x68e09f8235033a 0x117a340c5fd0d01 0x134222ac45518aa)) (q (w 0x9201ec20f007a 0x31a012c483014a 0x2bec05843438686 0x120e35381468163) (w 0x20fc3f38aa30a5d 0x1dc1da806e8d4f 0x32ac17a816880df 0x2940e540779ab2))))) (q (q (q (q (w 0x13541ff8123068a 0x4cc49a407780ee 0x15c68c8085011a 0xec23a807100f2) (w 0x11fc09181291332 0xed608780770a2a 0x3e601d80f909c5 0x2a2c07e8d410fe1)) (q (w 0x3e406080d9000e 0x88c0a882050336 0x2400289c903b6 0x4a401d83b5003e) (w 0x11fc23a89990246 0x1dc08785f50a2a 0xed62428cbc80ef 0x253a403c0771ab2))) (q (q (w 0xe40638151068a 0x248403840398076 0x2f40458039068b 0x744038805016e) (w 0x356465586c7014a 0xd1203bc10f00ee 0x1072403c10f003a 0x201c363851505ea)) (q (w 0x841a24807821e 0x35640948515083a 0xe52010c10f100e 0x43c6ac851509c2) (w 0x3bc012434580ee 0xe2012c515083a 0x201405e80b70116 0x29401286c7003a)))) (q (q (q (w 0x860878021068a 0x248c052801d08a9 0x8608780210246 0x1f9a012cc891079) (w 0x1dc31a40398faa 0xec087801d00e2 0x11fc3638cab01f6 0x23427140ef8042)) (q (w 0x15c0428d190266 0x105c23a807100f2 0x844cc81290076 0x3bc091810f1ab2) (w 0xe5c2cd83ba80e3 0x54407c80df1156 0x144e481db0446 0x1c14038801f0012))) (q (q (w 0x11d44cc84170076 0x356409181290be6 0x43c03b802101de 0x4a40e586c6803f) (w 0xa72010c0070016 0x8400e8d59132e 0x1e00f800b000e 0x861b785f505c5)) (q (w 0x2a2c04288630161 0x14745d1857712b6 0x634238403b8836 0xea038c203040a) (w 0x5c06383a90766 0xbd44f58921065a 0x42c1ed85110396 0x2dc045829d14e6)))))))) (q (q (q (q (q (q (w 0x1c087847f014a 0x11fc22a8021003e 0x1c0878021014a 0x171c35882fe8043) (w 0x11c40ec8597190a 0x1c4103818d17b6 0x29bc00b83b300de 0x248423180c7017e)) (q (w 0x2dc04582f513d6 0xf6c0878805017a 0x1b1c6558007003e 0xed40108d59014a) (w 0x210a003c0211ab2 0x74c42f40178fbe 0x243418184ec803f 0xee089802a8043))) (q (q (w 0x3ca037c05b0109 0x200203bc08905c2 0xd3452340798426 0x98c159408d9306) (w 0x12dc3008209033a 0xa2414383030612 0x3212052c64f060e 0x295c38140b189fa)) (q (w 0x2f7c13840df8c7a 0x14bc187865b0082 0x3ce0678ab081df 0x3e601980350e45) (w 0x42e04e84490c71 0x1d4a091c1b10109 0x2cdc0424133850a 0x59e0b38084831b)))) (q (q (q (w 0xc3a0d8c7af1069 0xb3c46c41d38786 0x26604c808483b7 0x205a111c7010109) (w 0x216c3c8885f097e 0xe8c18b42e3906a 0x16c43518353005a 0x14b439c863d061e)) (q (w 0x1e7c41680651056 0x1e6c2ce40658b5e 0x74c2d88531101e 0x113c31e830f005a) (w 0x1ce417ac52d0d46 0x203417a845085ff 0xbd6296870f0d46 0xbd440981d31079))) (q (q (w 0xc26395808485eb 0xe8218bc76b0921 0x13c41a98a710cee 0x14b42d885310d46) (w 0x1e0432f8784868b 0x18ba1b7c7830f1a 0x2c2439c43958d32 0x12ec2fc42f585ea)) (q (w 0x42401a82de872f 0xf846b08c47009a 0x22a435088df14ca 0x18742f785b10a62) (w 0x1d521d4c3350a5e 0x180c32043b38b9e 0x10343f2415f82be 0x21fc41543b5846a))))) (q (q (q (q (w 0x33c44ea81088777 0x14b4355860f093e 0xf86180846c8787 0x2e6a0d8c6a10361) (w 0x28417b441793fe 0xcd4532865685ef 0x347220dca3b07ca 0x11462fc86190742)) (q (w 0x127c38f809d0c09 0x1f2a1a2c3450a26 0x1f4c05087970752 0x359c289446d8142) (w 0x11c63c687a51062 0xcd40248a65188d 0x205c3d4884d1476 0x14b434a85910d66))) (q (q (w 0xc3c31e802d08d6 0x124637f881288eb 0x112408587331475 0x205c3d4884d07ca) (w 0x1a542c886b308ea 0x2741cb44498a5a 0x1ea420684470742 0x20d4438879110b6)) (q (w 0xe5e122846b0fe2 0x18ba1d0c46d05e9 0x146429d85f90a4a 0x106c5328a8f06fe) (w 0x14ac51d8335142a 0x11d66698c4686ff 0xbd617a846d0921 0x19a452c83e10e75)))) (q (q (q (w 0x11b669986610b22 0x12de3ec84bf0f9d 0x145225dca4b08d9 0x12423380ff0fea) (w 0x14b4351810f09e2 0x4f40fa44e1881a 0x107428a44e3827e 0xd142b38758883b)) (q (w 0x1aac3e887c71742 0x34cc3728c8d0a5a 0x144c1dd44fd881a 0x323427e80a10d0e) (w 0x34cc30786e503ca 0x13f6122840d0a5a 0x1dfa288c07110f9 0x144e00b8af705a6))) (q (q (w 0x159e3c98af703bd 0x215c42d83e50d71 0x1d5a2cbc817106a 0x18fc30d459b995a) (w 0x42e085871e8b3b 0x1d2100c2010109 0xa8428845c78426 0x424048804102e2)) (q (w 0xa86296860f0c7a 0x10c3ec84f508bd 0xe6e233839a89eb 0x1f6c42f82d3085d) (w 0x186e04886128a23 0x19840c3869b0899 0xb4c30d886f0c56 0x104272418781a2)))))) (q (q (q (q (q (w 0xf42272cc1f0eb2 0x1a7c1eb461b9832 0x30840c380848c57 0x104287463f90be) (w 0x183c17c886f159a 0x3443ed85110cc6 0x1ffc06882a08a1f 0xa84042451181a2)) (q (w 0x144628888168c83 0x190232bc0d105f9 0x144441a464185fa 0x1b2c30045118fe2) (w 0xb34017821b0cc7 0x1c4c3ac8c1f059e 0x19de11a8a1313d2 0x34442687a90fb6))) (q (q (w 0x14443f88699902e 0x13410d870c8a23 0x144628888348d37 0x1c2416985f3106d) (w 0x83c1a282448d3f 0x21404880410096 0x1a862ba8916868b 0x1d6460f82a10689)) (q (w 0x210406883bd0a66 0x1fc4288884d0f52 0x17cc31f42a1906a 0x1a7a1a2c7f10542) (w 0xa841a2852f0ce2 0x13943f842a18fe2 0x14441de853309fa 0x143a1a2c8350542)))) (q (q (q (w 0xbba272c7f10be6 0xd12177c4d10692 0x20d428882a109ca 0x1d40488be68543) (w 0x1ba40428bd50eea 0xc0c1838a130456 0x22a43278121050a 0x13fc02443458a5e)) (q (w 0x145c6b283830122 0xe0e0038245082e 0xaa43028a490b79 0x2f54109839f03e6) (w 0x14cc1a28383010a 0x19c409088390f42 0x821a2c52f0c9e 0xdd41a280fd0142))) (q (q (w 0xa4c2508ca906fa 0x22a435186ab0dca 0x14bc2968d330b76 0xe464d83bb081a) (w 0x1c09082450256 0xf6c27043458542 0x13fc042855f06eb 0x17cc42f84bd0706)) (q (w 0x22a440b829306fa 0x14b435586a30a5e 0x103469986e5191a 0x7941ce8007048a) (w 0x16ec35586e50942 0x344206852d1a66 0x1c12283450fe2 0x821a2c8350542))))) (q (q (q (w 0x91405087f101a2 0xd1407e8835000e 0x32f415043458542 0x1c74594873e8707) (w 0xff434584e089cb 0x1aac25083730e62 0x1c122840d0a5a 0xd141c184e501a2)) (q (w 0x1396150811d0232 0x143e38e81610e7d 0xf5c233833f0839 0x1cc41fe805b0c56) (w 0x143c0688481010a 0x139407e80a100d6 0x474122810f081a 0xa8400381190226))) (w 0x16e1c18345077a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2535588434585428005269529453412370),(1,220454363217930),(3,1761313),(6,129207717257391),(10,14161666199),(11,138553498501153),(15,1135043461244207159),(16,265742616799428630),(17,123159195344929),(18,126458870415393),(19,7859263322892843270280),(20,68009715026031669142495374),(21,1277980),(28,123157785034785),(29,10469253151),(30,1040449725315358862),(31,12148154512),(33,14564114486),(35,1117005966949474319),(36,47834259308566),(45,9150625511933110607903),(47,117661637238967),(48,1121499123901980838),(49,11409670193),(50,554663031952622188590629380118),(51,136901748514988),(52,16711803063),(54,3689560502618242146321),(55,113809185431598),(56,833264898855452814),(57,55315034689386229911437448),(58,1360113478899384334),(59,56523960509000859153277068),(60,3689560502618242146318),(66,1425454),(67,10183021592041931055122),(70,8634116677870652891278),(71,15503999127),(73,14942015839136175546378),(76,136354945843246),(82,589421233734336549391709442841101262397458),(83,1121522765482352793),(85,972895730905170071),(87,9298167921727169224736),(88,128649974784033),(89,66497856896849516015362202),(92,1117019716349010086),(93,74961997971732838896312468),(95,121510196519069),(99,14228750536),(105,17530678898132519078739978),(107,27202970916779489044348938),(109,1135036313881780394),(110,1134965936949428254),(111,65289926773522866186215450),(113,1139531116678127770),(115,37782621648639761320222746),(118,1121524412870746278),(119,579412159892778200177200848918),(120,136901479940249),(121,17614299410440977953203345825040949275),(122,977397681265098894),(124,58830448975883),(125,119311441690777),(126,12214255649),(131,1288047087694594070),(132,1288047087694594062),(133,454633859523935209813773013425043617865751),(134,1288046537603203086),(136,10551785325185745502233),(138,76170960720874311200276522),(139,118211191816345),(141,1135009372893020214),(143,581898317464849825275187888282),(145,102815948431406),(146,128652524994609),(148,10201727009),(149,123159127375905),(150,1013431426891849943),(153,12415631392),(155,1117019716349132998),(156,1117006519592149162),(157,1008919578443186230),(160,123709622419609),(162,1657522581810946093),(163,14905419600110310195234),(164,788225053955506321),(165,74961997940199946466934934),(166,463901001343295505),(167,1058448728984494237),(168,12081004712),(169,136903762043084),(170,1040453024387555530),(173,255045873156951779398740230154),(175,30829305680793253087166474),(176,1013423726350508177),(178,69823399137573463825432678),(179,1121523314097201198),(180,121510733349021),(181,1121523313157791913),(182,127008761233577),(190,472934040799199271),(193,20771256487534396929599369425507860498),(195,571983612963016482071641325599),(196,15101018170),(197,1117019716349255887),(198,842268248410013742),(199,3758350353),(200,136354945687727),(201,136903761952921),(202,792372901218956279758641651726),(203,1630431714076123171),(204,119856431841313),(209,7504734207432503206771273614295058),(213,10994520702001000833034),(214,10994736874783114616842),(215,10994736881380184383498),(216,15533275522623704064022),(221,16644177953),(222,118211392749710),(229,1013428126947156118),(230,136351992635535),(231,68462705962226398686440176732235644960),(232,3758481440),(233,29319698144468330805977110),(234,16711352353),(235,1058470170803470504),(237,1441184319573172256),(238,118211393020046),(239,563003285909757984),(240,53171148218447224378777976373722177561),(241,16913375373),(242,203424282624101),(248,1072086298937728802744458010638),(249,1360113478899417102),(250,1360112928808026126),(251,175925618933792),(254,792729753094307879),(256,96768432914478),(260,7870322672225898957079418149060642),(261,139103053611165),(263,1040449725315334286),(264,13355924648407215857675),(266,986402131404865678),(268,1441182120080048145),(273,1441245343005392928),(274,16711286817),(275,1585320401054195729),(278,1139531115805499549),(281,11437373171306787553299),(285,11289668611578937106450),(286,10551947481160811274251),(288,1139531116342493384),(290,1753174),(293,15100985398),(296,79168595558430),(297,309517352276634317415189446690),(299,16617317566374991582866161297560715282),(300,97019654687312215718232095),(301,7969808679346279465096),(302,17448186490643560464836796347494694943),(303,409868250168680467),(309,1396146674501828646),(310,12766061198457352970266),(311,1396146674501730326),(312,1396146124410372118),(313,129205167054999),(314,1121499123834839191),(315,12618036867212570648598),(316,563003285037121565),(317,465523393523054796384341419085523652362255),(318,202317388062737),(319,7505377983709173423876106913333298),(329,856757880895007686586643243027),(331,127558852731046),(334,123709286916241),(335,100948884998028436179181582),(336,9150625511933110124575),(337,1013431426891784399),(338,1012672735015357640706493792288),(344,71952335094390630085134960507564015639),(345,1414163272303001642),(346,1414163272303001626),(347,145657469609199642671983077534381105168402),(348,503638508227111580102311969406629961859106),(349,851283145722814619),(351,6936818044912748806298),(362,1058466323385409711),(363,8302025743848468324497),(367,463918595677175822),(369,9298276034514693767255),(373,8302021240248908120221),(375,1058472921126330575),(376,1135036313882026191),(377,130872971697813208642543630),(378,4665508868243878809764803582885919),(379,11437373171306787553311),(380,10551947470165694996494),(381,8670811988941159620775),(382,355810211233259546),(383,62263258774868300262531094),(386,2176927492972508094490),(388,11806974655894640771104),(389,69520835506110756309753871),(390,175925887369248),(391,17594266599438),(392,1008854700411584542),(393,18136064199188913963876374),(394,1414162721943052317),(395,20771215915288153484413060086946332697),(396,76170591596771825752129568),(397,1058472918575866001),(398,1769969634775760968),(399,1414163272303001611),(401,16644243489),(402,7342497225312352008643822783447050),(403,842273747646120104),(404,6899906535768945041562),(405,436899745148305425),(411,1468220762757857351),(412,1468229558850879559),(413,58830852251686),(417,1040449725651321031),(418,9150625511934453563423),(419,1117019716348870822),(423,69823841746828046554751146),(429,2176968032515577339926),(431,1053968769124950074),(432,127243279833567804797796360),(433,986399382491603098),(434,13651631037323959394354),(435,66498631664601462463430801),(436,940943845724080294949532033122),(437,481941788131934246),(438,960673812940915499691307376719),(439,8486484176286729830430),(440,68723436412945),(442,68005435052602008715665439),(446,12765556771658379026443),(447,267919560966108545567600234346757594150721568272285727),(449,9150625515233793753119),(450,12175328513094859710474),(451,555396320233986056471815510634630555992074),(453,1058459725644292241),(457,1053962723690922138),(458,1526775254897754184),(459,470998320750045147714119804080893828210720),(460,1135043460573380701),(461,6775032974305175844178465715904529),(463,175925887434799),(464,38219848648653855430994732785609211935),(466,1058448728716075162),(468,2089335806503677274189877647507487),(469,32342455257719094366240786),(470,130306826485965),(471,1022603762376443580140264611857),(472,1135011021960126620),(473,76167934882819243250024472),(474,8043618133502381711411),(476,51509958094007308731010578846201298954),(477,8265123232001669980187),(481,17614238563213073692367610128567058450),(483,30512035821975053840924863109280808301809214152731),(484,1504246261309063182),(485,1504246261309030414),(486,31738066301526758991953954),(487,109417084888105861599985738),(490,76472638732920062094139546),(496,777458384895053158769477689390),(497,1837523629186359375),(500,623987673857896909578877263898),(502,4612095893826194300954),(504,1504313881341321286),(506,777520038636113978410867761199),(507,2211005499581924213504224828604426),(511,123709890977992),(515,16617195862012035674647215643683971087),(519,136354072289363),(521,12470404365078758055954),(523,9150625516331157872815),(525,3925396716716756531211496947967742714304528415),(528,59380809392170),(532,136901614207129),(533,136901412487222),(534,68726658228266),(535,1414163272303042586),(537,8080516178031825715357),(538,1013393482733314071),(540,936862531476611143),(541,1116995523670524058),(542,1035907085977788447),(543,57494912166266088324436131545224568858),(544,102266863534126),(546,12987070831177098764368),(547,29319845736439718850330655),(548,614080522965724947034591723551),(550,11585118278274758623263),(551,1540279456911474710),(552,3925067284006893389602117517322305109514903562),(553,1540278906820018198),(554,65289927079803383096459400),(556,103916399558813),(557,8670956116774760177821),(560,1117005969499742240),(562,55497297290311987246705503494408912910),(566,37782843023093190155943968),(567,15052993577442018426905),(568,569518311243518187068040265760),(570,68457270264070197442012651644063580170),(572,116562259992721),(573,11806564758509762904094),(574,2150183024433192946639856491315210),(576,2176963524517836308502),(577,2535548817784198423388617124937762),(579,1067469673812541582),(580,14631493799),(581,104576031436796394391986205),(582,842269347316768798),(583,1058466322848104590),(584,8486430071511235362848),(585,1008909132612509726),(587,136901748514997),(589,1558296054712647754),(590,1558296054712647706),(591,436899196801646618),(592,1558295504352788506),(593,247724370401951767),(594,85216111026218),(599,986403780672307293),(600,120410617364555),(603,579421831557904806560567574559),(605,4612163454967430438944),(607,4612167953621134729247),(614,1950152650922614810),(616,127008090284239),(617,1013430327044595917),(619,1116992773346951200),(620,1121523315238363340),(621,10994750418568285085706),(622,118211392954518),(624,68009751608732953795108895),(625,166029410197518),(627,203424886579250),(628,12987070831177366765585),(629,12618009843415447429145),(630,32439351566358),(631,29319845686869884500394006),(632,1540281106246066246),(633,8634112167667311427626),(634,57493857433914094545907935961623740447),(635,3948067150369521066031),(636,1012721393541430119660534218762),(637,355801964828901393),(638,37222805977165799085288116127361400863),(639,2028456387322359838346022978994186),(643,1585320401323098192),(644,1585320401323098144),(645,1585320401323032608),(646,1585320401054597152),(649,76170591758910206484160542),(653,194620672491619),(654,1884387),(655,1917155),(656,1121525514999652527),(661,1612415116274950179),(662,428),(663,432),(664,53332220182560),(666,8634112156669644849190),(667,37480722275694266527842348),(668,3022907),(670,1612345298024603689),(672,9334894775044209459368),(674,1040455773166624921),(682,911156513674562002119505051682),(685,886435798775119776134115835951),(686,30226724537062931430776866),(688,18136064266755552825303066),(690,15053106169082507141192),(691,76170591758904708926013470),(695,562982392705572889),(696,14759061659006066393138),(697,130305953980587),(702,1062978719843696715),(706,7464540823129261119710281981100076),(707,1115169303941853391809273635642691675551350802),(712,413),(713,1058470171944599757),(714,8265069188805604884512),(715,74962034928281279789801559),(716,1067481768238997686),(717,76170591704893951540723742),(718,421967084667289578646179748031015021772834),(719,138554371571884),(720,1013430326775996573),(721,481917599413035034),(722,990912329109127370),(723,4239271222677328702707396220436494),(727,50033685356566),(728,53332488683552),(730,1013430876934242385),(733,50583642497050),(738,13726043990878331502642),(739,166029410222094),(740,563003285842837578),(741,202317388120111),(743,563003285842886688),(744,1139532214310420634),(747,13651113085981738590247),(749,30790016974870),(751,846779546498138282),(753,63145347823020697107979014712485896223),(756,103366957998188231465033759),(758,12349530255),(759,424),(764,213857293451274),(765,27506272499040244306853919),(766,216056316706826),(767,218255339962378),(768,14315123789751604543522),(769,222653386473482),(770,224852409729034),(771,15089887040847405711394),(772,7785300018),(773,3449143),(774,468418345470132256),(775,3514655),(776,3547451),(777,571983612963129055019895357466),(780,23575750736072334194630666),(781,103370832354941637258575959),(782,420),(784,307039356319764441765379637276),(787,118209983733935),(788,1860004240370647054),(790,119861197529271),(791,1747451636638908488),(792,1837523629186318408),(793,17614299410433421391972911759120130074),(794,14631493775),(795,14794739135668052885538),(796,123624987840968476691021842),(797,61479310086317331555417466732972146722),(798,17594266632214),(800,8523219964218478682138),(801,3186987),(804,3350827),(805,3383599),(806,463901001343385614),(807,3547439),(808,3186995),(809,10551893412126692425745),(811,3357663238224448061471),(812,355810211233259542),(813,3547447),(815,463920795304517711),(816,3416379),(817,2028377149487147582856308617043978),(818,13208332681418425950255),(819,136355885244595),(824,3547457),(825,1824007879146070043),(826,12618554831197564493894),(827,2028466289330778882511054047535130),(828,1842004685469507611),(829,2140029502325308669962),(830,68726658236496),(831,3219787),(832,179772432990218),(833,3318087),(835,10551929453568162258970),(836,58830784872486),(838,7785431122),(840,113811198918822),(841,1121523315976626377),(842,3514703),(843,53332488618016),(844,74961001694370541087227935),(845,16616952403763686066934749976590540815),(846,747805852612901954708832616486),(848,71032915320550245952512142),(849,3514711),(851,70730425426523139070091278),(852,68727262249052),(853,3514715),(854,50180385232885341968731617219062284306),(856,68726658039856),(858,37782879903088682245521440),(859,30225064149929771279728650),(860,3948067152569081397327),(862,1441184320109928477),(863,14942074387581001416719),(865,3449191),(866,3481959),(867,15033565217),(869,14351814606019314769930),(870,1751932692922097691),(871,3416427),(872,3481963),(873,1053962173465280654),(874,124806650757288),(875,58830784905258),(877,26391433527334),(878,113811735838895),(879,127008761307319),(881,15052993577442286829597),(882,3416435),(883,3449203),(885,3039585),(887,56523849355593576647745559),(890,1825612476385536330874805383479311),(891,486432744248049696),(892,68727262240860),(893,127558852665527),(895,53332220174368),(897,50583642456090),(899,68727262240828),(900,1441278886632980512),(901,7969745628951496261777),(902,16616546745664767841152858179516882954),(903,463919145969901590),(905,247611886318976968973818789919),(907,30226429398166602210934808),(908,972886933268275348),(911,15052993577442018517068),(912,123159127916625),(913,58830449360938),(916,486447589735653418),(922,563003285104230429),(923,66194370657973198062354454),(925,1441220604195176480),(926,37782510941182860168790047),(928,55617339480852335115362330),(930,101167352119471),(933,76170222544830296958304288),(934,1117015866715340832),(935,4026794001),(937,4026990624),(940,409860003831472142),(941,1010265462141132823407404638240),(944,8276094658304262991257186722897949),(945,6979977264),(946,563008783803605040),(947,119857237147681),(949,309515236545922659105659748386),(950,563003285842821152),(954,10551893420373029634070),(956,1121523315976560841),(959,68726658138172),(965,63777782030386),(970,436892599731879950),(974,981886975428763675),(977,2176931999320511864846),(982,8670987640872774353070),(983,1540281106246066198),(984,270248416054075421),(985,1121516168412782793),(986,1121523315976298665),(987,563008783870550058),(988,32989308600346),(989,11807051200045271744542),(990,371),(991,12214599734),(992,16980033590),(993,168796671310349376384616913939609449390108),(994,127006076756121),(996,50033618108438),(998,53330340937759),(1009,7896044216647773003834),(1013,265742617403465750),(1019,3579078226799849906202),(1020,8356612754943925568858101748351008),(1021,1040432681274703918),(1022,247617327739705974598079234058),(1025,1008903635055517729),(1037,111834272372428192084607026),(1074,1504255607157899334),(1076,113813011112078),(1078,11437373169657520209951),(1080,10552654622728701878294),(1081,1058459725644046478),(1090,1585320401054597151),(1091,8486484160886587252763),(1092,3383643),(1097,3383611),(1098,79171347423262),(1100,1058466873409683663),(1103,1396148323836420134),(1105,8265118744350733107257),(1108,3547423),(1109,1058448728514674830),(1110,11142297321521979711530),(1111,101167352111254),(1113,175925618925600),(1115,8634004010904221769771),(1120,10551929453568162258958),(1122,11142315338119512449038),(1126,1441220604195176496),(1127,128658364293303),(1129,2213825487468333629454),(1130,1044962122311065775),(1131,12987070831177367224352),(1133,3514721),(1135,3481935),(1140,1040449725382910154),(1141,1139531116141191322),(1142,3481903),(1146,463901001410535438),(1151,3416445),(1153,16644841596),(1154,8670956116773820547214),(1157,16710893598),(1158,32989308706842),(1162,968388282987126926),(1165,68722698215453),(1166,1135035759427665981),(1169,10470162465),(1170,136901748514985),(1173,128649773473822),(1174,1053968771675086944),(1175,119861197529238),(1177,11031603344631304355874),(1181,3481969),(1183,138554371612844),(1186,247605539200129040543652315146),(1187,120410080493651),(1188,59485062437019639940397353020015870024),(1189,1053962723422486682),(1192,3506223),(1194,11437373169657520111647),(1197,1053944579131490446),(1198,1396148323836420118),(1199,136349642858551),(1200,1117021362932006955),(1201,1058466322848465038),(1204,96218408665131),(1205,1441182120482701337),(1209,9298217483319410770074),(1210,15503999119),(1211,103915594293390),(1212,96218677321870),(1213,9335115471769600229555),(1215,481918149437308975),(1217,127007553347729),(1218,1058466323049865370),(1219,1711436585058926652),(1220,972895730905194646),(1221,1053968764426928158),(1224,1058469622188785869),(1228,123709622509772),(1233,96768767614991),(1234,14564376787),(1235,309514329630138465305336471574),(1236,1585320401054203921),(1238,6715263390866586460175),(1249,1630371791766306890),(1253,1040449725517127830),(1258,32039412254177977467813903),(1259,1139539913509298381),(1260,1657384043413250121),(1262,1657384043480358991),(1265,12282306713),(1269,14497276114),(1270,13960339658),(1272,120410886193306),(1274,1657384043010449455),(1279,1040455771220271273),(1280,15571149026),(1281,127008761307311),(1284,12617969311018801094687),(1285,1504255607157899278),(1287,247606446115881703097323814922),(1288,76170997623369657875005612),(1289,32989308665882),(1293,1657393389530521617),(1294,15089999657227509891106),(1296,4612154436773059362848),(1299,1139531114798792861),(1302,11812593815),(1306,262473513392659557448776220682),(1307,1135036313881903306),(1309,1585320401323024416),(1310,2028466291749552967052931537059858),(1311,31737512876698645807292456),(1314,65889777844154731103141898),(1317,68723436544032),(1318,1657393389530579024),(1324,68723436552224),(1325,114852564986301897087787037),(1329,127008090284215),(1333,1378133375638200343),(1334,827043686533867342118183862342),(1335,7564079388915934544008),(1337,127008090284182),(1338,1630361895557636173),(1340,102816552403098),(1343,68726725247035),(1344,1135035763991093344),(1345,129758144053347),(1351,1540278906014392339),(1353,130306826453197),(1354,1657393389530578992),(1357,127007486197935),(1360,1121530463204868153),(1362,927841585306673206),(1363,14905446625006609326090),(1366,113808983597131),(1368,262473514573395310948597170186),(1369,13726043990878331764818),(1370,1040445877025063113),(1371,986406529787338927),(1372,1121523865060548665),(1373,76473708738656327737770163),(1374,129207314809039),(1377,127558852329623),(1378,114363101986891),(1388,102816485294234),(1389,1139531114798727325),(1390,127005405601937),(1391,1058449279075868826),(1393,109413152407694),(1394,8670987648019868377263),(1397,136349911097375),(1400,8486511180284925698087),(1403,1135030266030170142),(1404,129207784546474),(1407,12322888959833724805134),(1408,2072606),(1410,175925887361056),(1411,1121523865061097589),(1412,1035941169831927838),(1413,118209782366383),(1414,1135030261869445181),(1415,1612347497450889254),(1416,68723436568618),(1419,118209849516198),(1420,11812593834),(1424,1135036313881682090),(1427,100617260753049),(1432,1134986279256711183),(1434,1139539913509036205),(1439,102266863739030),(1443,75263159357832243644145800),(1445,1053968768856514614),(1448,128651249950750),(1450,127008761053359),(1452,981863889644036127),(1455,990912328639144093),(1456,8375664084311025746090),(1458,123324084749811355643969586),(1460,1058466322915647630),(1463,1117015867252736089),(1464,9298212975317508284491),(1466,76170591758951439579480094),(1468,1053962173465305230),(1469,927841582420713487),(1472,8707921672960638042284),(1473,1062978719843836079),(1476,1135036313881641130),(1485,9150625516330956480680),(1488,8043618185727237677083),(1489,990912328102273181),(1490,1711436585058926621),(1496,1053962173465026702),(1497,1139513522210095258),(1499,8486430115490425069607),(1500,202317387923503),(1501,8265123242997524987979),(1503,118761685925911),(1507,1117019163639275559),(1508,3473467),(1512,777516413555760094553382961196),(1514,1008919572671488015),(1516,14363025557),(1518,126454038577185),(1521,13651072556336153288754),(1522,136904701304985),(1526,1135036313881764015),(1527,3383355),(1529,12765556774406822780959),(1531,127558851551271),(1532,113811266068646),(1533,6899906540717217112215),(1536,936862535503691847),(1537,117269494108169190139822114),(1540,127008761372847),(1543,136351656902713),(1545,1558361475721682970),(1547,4026916896),(1549,166029410254886),(1551,409860003831472150),(1553,247715023680618510),(1554,8043744286519219970071),(1556,1468229559589126215),(1564,114857251076358489888112700),(1565,75263491412736369298186390),(1566,13651032017342168522807),(1567,13651612981694099316791),(1568,9298212975316300472413),(1570,936862535504150543),(1571,30226355597675110175358986),(1573,13208350699117684908079),(1575,86447494243346117275418638),(1576,927843781712404495),(1582,1117012566837813275),(1586,1135035762783133774),(1587,9298140900131283918875),(1589,8043600154838469697559),(1593,8670987648569691291822),(1594,102266930913460),(1596,1040455771018895529),(1599,8634085150470546735193),(1602,128657893703713),(1603,1139531116342124698),(1605,1139547059999432732),(1606,24830951459),(1607,120410617757789),(1608,13355924651156800397354),(1609,109416420733248411758051358),(1611,981897980947316763),(1613,123159932780577),(1614,1053956124741918895),(1615,113259898847265),(1617,1134992876326101023),(1618,981897974974726225),(1619,13356005718149586182223),(1621,15033663521),(1622,113256207884318),(1624,202317387866183),(1626,8633859946850014077069),(1627,127558852731055),(1629,113813212414094),(1630,16644833313),(1635,1540347076876484630),(1638,91277847448039477437923375),(1639,8523382168583667310797),(1641,1855536377958367264),(1643,12986944727088460570656),(1647,31738066224965565326655522),(1649,123313975794438577060413468),(1652,1441220603389673501),(1656,1558295504688332826),(1657,136355146162275),(1659,936862535234707471),(1660,1139513521673158810),(1661,1414190210337841178),(1662,4026925088),(1663,1414162722278686746),(1665,1558296054712688666),(1678,1585320401322639377),(1679,1585320401054588960),(1680,127007485976746),(1684,8265132240304329556001),(1685,104580717454789893985386522),(1689,416),(1692,15089887043596923052066),(1693,3758489632),(1696,32439284351002),(1702,1058466322848489614),(1707,916146359718113035518801985586),(1708,15033630753),(1709,9298140911124588765262),(1710,111230473617514603169456158),(1711,1657393389530382383),(1713,111230473617514603169456176),(1715,1035927976699158551),(1719,16980574304),(1720,1843230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501339 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c0cc81610e8d 0x43c08c83450706 0x1fe42d6405b8542 0x149c2d4406b87ca) (w 0x131c28541198a4a 0x11bc3ad416187ba 0x6660b0828d0c0e 0x6b4146c6030c8d)) (q (w 0x22a434a839a8543 0xd16297852d0a62 0xd8a1c1c46d1031 0x1a8420b411f823e) (w 0xe6e0208051010a 0x2fbc20ec6d900d5 0x11be3d48533059e 0x14dc31080c319f5))) (q (q (w 0x347c1ae8427074e 0x24ec46d85ad1476 0x19a4336866f1126 0x125423787090dee) (w 0xf9442685d50ac6 0x21456e873088df 0x11bc1038213043a 0x1d4a237c7f100b6)) (q (w 0x1b941f0863b059a 0x84c10b821b0c22 0x8d4389852f1a66 0x139642687a90fb6) (w 0x1fc42b1853308de 0x217a237c8170baa 0x143e42687db0976 0x11be420846f0bed)))) (q (q (q (w 0x1acc33c81610e3d 0x74e0e985910c7a 0xc3c288c2170d35 0x76c20e45378e26) (w 0x10448241db8cd2 0x1ea4426808500f2 0x646237805b0322 0x298a237ca9b0109)) (q (w 0x18a22afc38d1332 0x1c24042866900a2 0x30422b82d30c26 0x17cc25684a910be) (w 0x1fc42af8a63025a 0x4b602d8191102e 0x2d94256839b09f1 0xb4c16682ab09aa))) (q (q (w 0x30c06687090ee6 0x19a430786e70182 0x2fbc296861d0c82 0x14cc3d488170fe2) (w 0x64409682450ac6 0x84c3d1412d80b6 0x13942ea850e8737 0x14cc09688170fe2)) (q (w 0xa8c55a412d8ac6 0x52c55e42a387fe 0x5d437d8899002a 0x12020a5c38f0546) (w 0x52c12587f10142 0x12b40608a9b010a 0xe3c17782450546 0x4b602d8191025a))))) (q (q (q (q (w 0xfec1e8414b997a 0x740134191867e 0xc8c0964027802a 0x303c27642a38f8a) (w 0x1c2c56180b6867f 0xa7404580bb003a 0x13540a085150802 0x2840dd87f1067e)) (q (w 0x91408782a301fa 0x1c4c881130056 0x22e0a5805b025a 0x1f6c3b982350629) (w 0xf9c1a240b78fe2 0x76c32581f28177 0x21044b080510426 0x2143d488170fe2))) (q (q (w 0x52e028839a825b 0x4b20ddcbd500f1 0x22c28f8533082e 0x2846048244853b) (w 0x1fc43ed812d0a6e 0x14cc42687a9102e 0x3024042412d8a3e 0x149429389dc8547)) (q (w 0x22c14e812c862b 0x147c36f812d997a 0xce4229429d8116 0x1cdc342840508d6) (w 0x1a1c0608679190e 0x1f6c05b801f0142 0x1a8c30787a91082 0x1fc429786110a5a)))) (q (q (q (w 0x14cc0c58245053a 0xef4045851f00b6 0x1af202dccbd025a 0x19a406182d10ac2) (w 0x30439b412d8b22 0x4f460d429d8c7a 0xcfe33c863c8673 0xd1619f809b0c09)) (q (w 0x205c1cdc05100f1 0xfee42687a907cf 0x1fa43cc8c5100f1 0x10062f9805a87ff) (w 0x115e0288a4b1031 0x115c08482130329 0x105c04283ff0802 0x14bc334860f0c9e))) (q (q (w 0x22c28f85910a5a 0x120662885c6832b 0x40402888b70609 0x14bc32784810b8e) (w 0x55c4ff8346860b 0x147c20b8085060a 0x22c46781950116 0x100400f824a832b)) (q (w 0x16e0ca805b0116 0x12c1a98c8d0ff9 0x1a8c3ac84f1081a 0x16c430e86e70a5a) (w 0xb443d841958a62 0x30c64584ac85a3 0x24459f43058182 0xfec43887db010a)))))) (q (q (q (q (q (w 0x20d21a3c52d0c1e 0xd1c13083538d32 0x2741e144019082 0xac445981ac8787) (w 0xb3c30185f90c8e 0x3504486809b005e 0xf0c12281dd0fb6 0x21c406887590082)) (q (w 0x14bc42687a9106a 0x14b430785910cd2 0x19fc1c242b1877a 0x186402a825f0c2e) (w 0x1b34416860080ab 0xe744ea438581a2 0xe762dd8bf3013a 0x158c20082b11081))) (q (q (w 0x13408442b18fe2 0x180436586cd0787 0x85c10d8753059a 0x1f6c389853707c2) (w 0x106c04282450c4e 0x1ea4426881707f6 0x164435987f110ae 0x14b435186950c1e)) (q (w 0x1b72200c52f0c22 0x137c120843706ce 0xb2c6a68b69090e 0x10439887730fb6) (w 0x9f41688d410f72 0xc142c0819b0212 0x31cc1c785770afe 0x14b436c860f0802)))) (q (q (q (w 0x14743f888410b22 0xcaa120c4950ac6 0x1e840dd42d1843a 0x16c12041bb9072) (w 0x9841a342418562 0xac41a987f08563 0x1fc40ca88348563 0x7941cb8065013a)) (q (w 0x32743168085048a 0x1b9c29686ab0c1e 0x65615882410c3a 0x6a430c82190e19) (w 0x26c2d18d410342 0x21c43ed80d10eb2 0x21343d4883510b6 0x14b430785910cd2))) (q (q (w 0xac41de81950fe2 0x102c31741958482 0x210210cc25f0bf2 0x189c0424195832a) (w 0x189c22482448563 0x215c3a683fb010a 0xd14357430580b6 0x4b41088a75099e)) (q (w 0x1f6c28c8a3b084e 0x215c42d88170e9a 0x1fc42c886b30f52 0x34cc36785d5060a) (w 0x65424a805b0482 0xb3429e83f68423 0x744391856b0096 0x258403c8519182e))))) (q (q (q (q (w 0x21343d4885710b6 0x1fc4042861d0d86 0x16c69986cf193a 0x912182c3bd092a) (w 0x1a1c0488041037a 0x12ac060863d0212 0x8d426f85bd080a 0x216c3ed80b70a32)) (q (w 0x1b9c296860f10ae 0x1fc429786110c3a 0x16c1208211060a 0x113205bc841032a) (w 0x224c44488ff0bc6 0x65616986690cd6 0x1002108c0a30881 0x2143ed82070dba))) (q (q (w 0x292c25d8a590972 0x1f3a120c84d03be 0x217a182c82d0976 0x2dc02d87f10482) (w 0x15aa120c8410ac6 0x2120d0c1a10b12 0x27642b2432b993a 0x261c1a3c2a50b06)) (q (w 0x21343d4885710b6 0x5fc2c886fd0db2 0x217c1698a590e76 0x16c3f885910cd2) (w 0x2de4208241016e 0x42439180310c05 0x171411c82ab0552 0xb3c30381470de6)))) (q (q (q (w 0x1b9c296860f059a 0x240c05b42398c3a 0xaa600680848483 0x158c236800d0fb5) (w 0x1fc45258085109a 0x1544658853a801b 0xa9453a85c10c62 0x160c28c877f0e0e)) (q (w 0x1b440bf800d10b6 0x29643a9893b0d8a 0x215c3f882d31792 0x16c05b884d0f52) (w 0x8c415b400d8482 0x2de31e8a1300fa 0x31a120c37307b1 0x1c4a15bc479122a))) (q (q (w 0xa143a043538a22 0xe5e26e808486cf 0x2121fbc19b00c5 0xd9c3a9440180ae) (w 0x173c23380de86cf 0x149c2f040df8972 0x20437a440b8a52 0x31a20bc5db061e)) (q (w 0x32220c0fb1312 0x9dc41a4449997a 0x3fc64b848190ae 0x1c29686a3048a) (w 0x109c08185a6890f 0x9dc149865f09c2 0x20d440b83350b76 0x183c12287a910ae))))))) (q (q (q (q (q (q (w 0x79429686ab0d46 0x1376003861d0dce 0x16c0068449090e 0xff41b989ec890f) (w 0x91441a873119e2 0x3174003852d0d56 0x1124006811d090e 0x13864818448890f)) (q (w 0x30407f8cc70955 0x2255c007048a 0x10242d983e30e0e 0x434229804d0c0a) (w 0x14b43518a8f0c1e 0xdcc2d282ea8003 0x40c57f82df07b6 0xcd42558a130002))) (q (q (w 0x2bac40b82d309aa 0x21343d488570fe2 0x121c24a8245021e 0x1c29686a30d2a) (w 0x1384224805b001a 0xb5c26981408003 0x135400383230e62 0x47422480010056)) (q (w 0x6243800d0226 0x138c0f8400d8be2 0xd4c3ac410d8c9e 0x20e4406882b0fa2) (w 0x133a08ec7e70f42 0x4140a0c6af0f2a 0x1a5c29b8345084e 0x3443cf882d0a62)))) (q (q (q (w 0xb5e3ce8ba1019a 0x1c221a2c5390629 0x20646ad82d3032a 0x32941f281958fc2) (w 0x1c2412c808487c7 0x20ac42182d3030e 0x7da0c3c7e7101a 0x65440542598436)) (q (w 0x1db416987e4832b 0x19043348c670e12 0x61c1f181950b22 0x206411a844c830f) (w 0x14bc1f286110fc2 0x1fca0cacaa5194a 0x19da1f1c7e50eda 0x20dc3d587dd18ce))) (q (q (w 0x117c4448c128813 0x142c04880430d66 0x12e44d3890d048a 0xe12224c0d10e7a) (w 0x1d4c10d8217050e 0x1e7c3e7890d0e26 0xd1420482d30892 0xb4c224440987c6)) (q (w 0xf8c204880b1032 0x340c3811d032a 0x6561f287e0830f 0xd541ae8a4d14d9) (w 0x96218ec67f063a 0x17c43f942598512 0xac2204c1950eda 0x2062224c4090cae))))) (q (q (q (q (w 0x112406f84538be2 0x17e2224c40901a2 0x183c1b6825f047a 0x14b4298869706f6) (w 0x1e643f081950fde 0x146411c44878fd2 0x112622480008473 0x13fc302871f09e1)) (q (w 0x12d4018809d073a 0x2fcc60f8759093e 0x158c20480d1088e 0x323429686ab0d46) (w 0xe76206861d0dce 0x1c7c248833309e1 0xc404e86050c62 0x307c3ac849f096a))) (q (q (w 0x121c068844717e6 0x1b9c0f28c8d073a 0x14b430e86a30d56 0x42248245081a) (w 0xd5431c439d830e 0x3240cc8473070e 0x86c10b86a5019a 0x1cec0b0831d06ce)) (q (w 0x17c441b82d314b2 0x1a5c213882d0f3e 0x158c29686950a62 0x1acc33485630836) (w 0x1a8c34a85910db2 0x20da1c3c79f0a5a 0x153c55c44098be2 0xb4c33e87070e76)))) (q (q (q (w 0x10262048000888f 0xdfe122846b06fd 0xe1c41984470811 0x1644298866908ce) (w 0x1f944188ca51016 0xe1e0008187073a 0x17c442182d306cd 0xe1c1dd87e70002)) (q (w 0x81c0cd81fc870f 0x18cc3898cff04d6 0x21443d58085046a 0x37c1f487dd1032) (w 0x182c3ac80d10082 0x7f629786110c3a 0xe760ca85f107c5 0x42b185f103f9))) (q (q (w 0xd4c16b810883fb 0x20b4652880b0f9e 0x14b430783050f3e 0x323412b87ca85af) (w 0x33c417a8469013a 0x9140f2840d0142 0xb5c60f80d103fa 0x187435586e7073a)) (q (w 0xe1c0c380010a5a 0xd141a941fd8ac6 0x14b435584f5032e 0x95e3ac8c1f0122) (w 0x205412c8239085d 0x204c407879b0f96 0x10fc12280df04ae 0x183c2c8866901a2)))))) (q (q (q (q (q (w 0x14bc308852d0d56 0x1c5c2a8827e8473 0x29d40488c250142 0x25428c8467084e) (w 0x14c434b82350a6e 0x329440587cf05ae 0x8e4418879f105a 0x1b0c37386cf073a)) (q (w 0x61c000861d1a66 0xe1c08e81fd070e 0x7f60ba8296823b 0x1aec442846714c5) (w 0x189c042821303e2 0xac20f8c7990fd2 0x7c60ca81f118a2 0x14c41ff82110fc5))) (q (q (w 0x1b820f8c19503e2 0x28842d68851021a 0xac4108c0510426 0x7c40fe854f07ca) (w 0x86c31d41fd801a 0xb3c15587ab083a 0x1c2418a82d3059a 0x7c42998563001a)) (q (w 0x1b9c2c886d90cd2 0x15b211cc6410c3a 0x188442e8377074e 0x11a423582d3055a) (w 0x1bfc3848a3b062a 0x1acc33484950be2 0x190406185910db2 0x34cc3678239048a)))) (q (q (q (w 0x7c408e800103fa 0x130c2e1855c83fb 0x1c2416984528473 0x40fe85910cd2) (w 0x4141b341f183e2 0x211442c82d303a6 0x7f630e86c30a56 0xdfa12bc71f0751)) (q (w 0x1a5435186c30c4e 0x187404284270d66 0x1a5c29885910a5a 0x12543f6819507fe) (w 0x189c0a58084852f 0x52e08e81f1052e 0x14b434a829f061d 0xa7c2f881fc853f))) (q (q (w 0xc543b087c283fb 0x164436c86b307ca 0x102c12b42ab866a 0x181415582d302c2) (w 0xcd4547829f009a 0x1a8c2c886fd0d66 0x1b0c29581fd0a5a 0xa5c0a582450c3a)) (q (w 0x7c408e84950002 0x51c049863c8297 0xa3c16682cf03c2 0x74460b87430096) (w 0x189c04280a700f2 0x19a43cd880f0002 0xd82049c7e117de 0x1c7c199855107de))))) (q (q (q (q (w 0x86c26385650036 0x206452c837103be 0x1b3433c86150be2 0x204c1878109012e) (w 0x18743cd87e1101e 0x186200dc52d0c1e 0xdc41b380cd0192 0x6c006881905a6)) (q (w 0x43f0879b03ce 0x7c40a58093048a 0x1e42f884568037 0x1f843cd801b010a) (w 0x6e000814b101e 0x1cec14282070e89 0x2142f8884314b2 0x45f786690736))) (q (q (w 0x203441c87a10fce 0x105c31e401b8036 0x311c1ee87608127 0x124026827b0c0a) (w 0x2304343846b151e 0x1f1c1d083350142 0x1fa43cc87ed0fc2 0x1a8c30785910d66)) (q (w 0x148c2e240978a5a 0x5ec14386f30b0e 0xbdc436833f0192 0x183c11a80a10d0e) (w 0x1874373860b0a5a 0x2124236885c814f 0x78658888588297 0x29c169840b03a5)))) (q (q (q (w 0x29e2c886fd0142 0x2a3c33c83c30c09 0xe8419a81610e3e 0x29c3eb87d30fba) (w 0x183c2c886b30a56 0x1874361852d0d46 0x1b640e78cfc83e3 0xebc0ed41cf8b22)) (q (w 0x19e408441fd843a 0x9ee296860f06a6 0x305c06682cf0e19 0x19a412c85a300f2) (w 0x109c0a0428f8b22 0x1bfc51d835304f6 0x4b42c886b3068a 0x31c2ab8cb68283))) (q (q (w 0x1aec06184cc852f 0xedc51d875d0af6 0x2fe3e584b3017e 0x4c02b89690625) (w 0x12b40608a730122 0x105414b838d017e 0x1c6c3ee82d313d6 0x1e5c0218aa503fa)) (q (w 0x147c29987c70f96 0x234c1ae817c80af 0x144108821304ba 0x302205fc2d30886) (w 0x2a9405f808500ae 0x1f2c3e387970fba 0x6c299800d023a 0x81c56e40578002)))))))) (q (q (q (q (q (q (q (w 0xffc38e81cf010a 0x2ec2998799032a 0x150c550835a8177 0x2fe22f845d0122) (w 0x54c284838d191d 0x16fc20280bf08ce 0x1acc11a85b90b7a 0x145c30e86e70b22)) (q (w 0x2ec3f040bf8a3e 0xffc15140bb817e 0x15c000811d0176 0x2fe3d581408177) (w 0x12542b183450976 0x504223814a8187 0xf942c886690736 0x1edc3d54141868a))) (q (q (w 0x50e09f81430f4e 0x1bfc0a184670281 0x15c24a80bb0186 0x2ee000811d001a) (w 0xa1c242855d088d 0x296439d84c30e86 0x20642b784bb03be 0x2ec40787e10f36)) (q (w 0x3402b85910cd2 0x58408540578002 0x1f7409d8aa503a6 0x1f2c3e987c70f2e) (w 0x14b434a85910d66 0x24c69c871e8177 0x65413c8161039e 0x1acc3f487990fe6)))) (q (q (q (w 0x29a049c0a10b22 0x182c04982f7027a 0x24e05082ff0c3a 0x324169874f0c31) (w 0x1e6c40c8457014f 0x1a1c01680930fc2 0x14b430780bb1182 0x12542998057048a)) (q (w 0x15e006801b023a 0xd4450980c1023d 0x1f6414884730462 0x85c32e86a50332) (w 0x5fc223875d0966 0x29640b084c3063a 0x2a94169827903be 0x10c3ee813b0236))) (q (q (w 0x1f2c3e987c70f2e 0x1b643598669092a 0x110c29686950b22 0x2544ec87168187) (w 0x3042bb863d0b02 0x1b644f5811f094e 0x42e23384430b22 0x47e21383170e2d)) (q (w 0x154433e810b0fdd 0x12cc213811f06a2 0x58412c8a3b0ebe 0x1fcc2ca819504f2) (w 0x19a43f487990fda 0x30c22185910d66 0x111c25d410b8a3a 0x2fc09dc5910cd2))))) (q (q (q (q (w 0xf941a286ff08ce 0x2fe06184950216 0x77c52c8259068d 0x1f843cd88190976) (w 0x30c05f8813101e 0x2fe2c886d90cd2 0x20645db802d014d 0xbdc46086870f36)) (q (w 0x91404b80bb03e2 0x1874307860b017e 0x400680570a5a 0x57a006c01b023a) (w 0x329202bc17b027a 0x1d2204bc50d11ae 0x119c2428c6b0766 0x118c20a8342814f))) (q (q (w 0x15c13840bb88be 0x15e11a895d0192 0x10463582f90e7d 0x914268820f090a) (w 0x30e04880a1012a 0x14cc268847702c9 0xc3c30780c28217 0x2c435341418a5a)) (q (w 0x68c25240b1918a 0x1014208824d130a 0xbdc2de85b902b2 0x18742ed860b0dce) (w 0x2f20afc0a1046a 0x240078c3b01ea 0x12ba009c54d0026 0xdcc2de8987080a)))) (q (q (q (w 0x10b44e182af055a 0x3d606087d71696 0x1ada0b2cae307b1 0x9fc03f824f0aa6) (w 0x1b0c15a85bd0b72 0x14bc308861d0dce 0x131c1ca417d8122 0x10941dc89870826)) (q (w 0x206c2de81a1055a 0x1bf411a8519085a 0x1b3c30e86e70c16 0x1e7c06480cd1a66) (w 0x160c4ec80d1105a 0x21620bfc5910db2 0x16c20ccc83101be 0x5f423380a70732))) (q (q (w 0x70c0d485b90a52 0x243411a8d410a32 0x18f404a861d0dce 0xbc0e182a0812b) (w 0x24346a0809b027e 0x9c20bec109014f 0x1874305830f1346 0x34741ab86e28347)) (q (w 0x181406b8535161e 0x256c11b81570c32 0x1e643f4849501de 0x187436185910d66) (w 0x1041af80f903ce 0xef43f687ef061e 0x26c340833681df 0x8bc1d540f98142)))))) (q (q (q (q (q (w 0x18743058271046e 0x8bc1d5836a8353 0x156c1388553046e 0x1f1c3f687e902ba) (w 0x1874361860b0fde 0x7043018aa683a7 0x41432688f50066 0xd450541f18136)) (q (w 0x1102026c04d0212 0x31c19e80fb0156 0x14c2fe86168157 0x3ee02c896280a7) (w 0x1fca0fec40d0b91 0x8463f2871d09d2 0x1e1438a84e90f25 0x6560ca83e28463))) (q (q (w 0x9366568af70d2d 0x42a12ec76d0f9d 0x146c2de427f8f66 0xa5e65683108523) (w 0x16f420284b10e45 0x15f214fc61d0dce 0x58c04242a18b02 0x6ce0d9808482c7)) (q (w 0x2120dbc1b70109 0x174042416f82de 0x5ce0b9808480bb 0x2120ffc1ff0109) (w 0x79c0dc42038406 0x81610280848373 0x2120b8c1710109 0x7e404241fb83f6)))) (q (q (q (w 0x886110808483f3 0x21210fc21f0109 0x25e404242ab92ee 0xabe0f387ac855b) (w 0x212158c38b0109 0x2b9404242b59632 0xbd6593808485af 0x21217cc8ab0109)) (q (w 0x28b404242ff9616 0xc4646a8084860b 0x2e02189cb610109 0x1a44042431783ce) (w 0xcce5cd8084863b 0x21219bc1e718e5 0x79c65a433d8f6a 0xcfe457808483cf))) (q (q (w 0x2121a1cadf0109 0x2e0c0424345874a 0xd4659a8084868f 0x2121a9cbfb0109) (w 0xaec04243619a42 0xd9e55b80848577 0x2121b8c48d0109 0x2fb4042437f96aa)) (q (w 0xe2e5fc8084870f 0x212139c2730109 0xd3c042431b8636 0xe5621d8084869f) (w 0x2120e6c1cd0109 0x280c04241398272 0xe7624980848733 0x2121d0c5210109))))) (q (q (q (q (w 0x1c404241498292 0xe96401808480e3 0x212077c0ef0109 0x59404241a38346) (w 0x21616a808482cb 0x226216ac0070489 0x5a21d3c33709ce 0xea61d3838f0322)) (q (w 0x8121d7c0010f21 0x8cc2fc43b382ae 0xf0e2f883ae876f 0x1f9423580cb08a1) (w 0xb4020848f00ca 0x1a1c46080a10182 0x1e643f4877d0fce 0x14bc45485910d66))) (q (q (w 0x9f21eec245077a 0x1941c2871f0b1e 0x19e430c83bb03ca 0x324020813d091e) (w 0x28417b80c1005a 0x9141de86871182 0x8cc09f86ac8193 0x11f21c2c15d115a)) (q (w 0x1fb447a88ad005e 0x1e9431d43bb8f32 0xeec11a82cf070a 0x305c12c81d10492) (w 0x193c2c886690426 0x1874373852f0cb6 0x14a429185b8870b 0x6bc03e828c87d3)))) (q (q (q (w 0x9bc017813f0386 0x23d4456889f04d6 0x56431d43ff82ba 0x8d4167889f059a) (w 0xe7c1ff87ed0f4a 0xffc1cf44098426 0xa1c1dd43ff8426 0x7441098c1704b2)) (q (w 0x193c2c886690fd2 0x5741db43bb8a5e 0x4fc0ce863b0c02 0xa24143831f0566) (w 0xfa416a84090606 0x107c2ae419d846a 0xac403783e3056e 0x63c16c871d010a))) (q (q (w 0x1fa43cc87cd1a76 0xfac02a40858fe6 0x123c1f187e507e6 0x18f402080c1005a) (w 0x1e642b18267061e 0x153c5834055877a 0xcb4202853f0c12 0x9c4048846308be)) (q (w 0x1874361852f0cb6 0x173c20f8716831f 0xfbc1f582b1056e 0x123c1f182110fca) (w 0xc3c31e80410182 0x121402a818f04ca 0x214142828b0e7e 0x1df400683dd0886))))))) (q (q (q (q (q (q (w 0x14b446d87e70fd2 0x1fb41d783c30fe6 0x1804366817c80ab 0x34ec1ad81c9059a) (w 0xfa429788a90f9a 0x21611a861d0dce 0x180413386cd0c79 0x33f424282cf031e)) (q (w 0xa1c1f087550192 0x96404282850516 0x1eac4218859001a 0x1b9c1f4846d0f26) (w 0x1b64454865b0c22 0x1644297861d0cd2 0x8d41e183af0ac6 0x12c386405580aa))) (q (q (w 0xb3c3c987ab189e 0x19a45828a4b04b2 0x21629788a90b22 0x34064ca4b0f25) (w 0x914242818e82fb 0xe143aa815d031f 0x292c4b5828510b2 0xfa42c8866903a2)) (q (w 0x72611a861d0dce 0xebc2b180550776 0x66c15040558786 0x2bdc58885c914fe) (w 0x10341f680d10f0e 0x8d400b82d51936 0x29fc2598d2881a3 0x15e406d858103c6)))) (q (q (q (w 0x2c44486819b0182 0xe411a801705a6 0x15602a851d0786 0x193c2c886690339) (w 0x1b9c29786110cb6 0x1044148419d8c3a 0x18042fc81e38d82 0x17d402a42658c0e)) (q (w 0x29c31e4055875e 0x11b43c98c4f18ce 0x187445486e707d2 0x17e2053c2350a5e) (w 0x8261048233063e 0x47608e824d0f0d 0x2ac208bc34b022d 0xfa41c1423388d6))) (q (q (w 0xa4611a861d0dce 0x27c06a80030c45 0x18442ed8a13063e 0xe3c23740038a5e) (w 0x154045879081ab 0x5e409e859c8117 0x34ec44f82cf059a 0xfa4297865b0ea6)) (q (w 0x5e611a861d0dce 0x2332150c38f13e1 0x19c432d861107ea 0x14bc3c982b785a6) (w 0x504020827e86b7 0x22c02a8261030e 0x16e41da868c8283 0x22a0c3c61d0dce))))) (q (q (q (q (w 0x24c3f0427f8be2 0x154299877d0fce 0xa2431d438384fe 0x11b416781790f56) (w 0xe0c11a83e90566 0x9fc02a85330ac6 0x1874373852f0c22 0x90c0cd82f1092a)) (q (w 0x1545c4833d02a2 0xed6045824504fe 0xe400b82351621 0xc5c151819b076a) (w 0x15413f8b890b3e 0x164c15782a2862f 0xabe02a8317071a 0x35042de80c1128d))) (q (q (w 0xc5e30e86e7046a 0xed63f3800d0ef9 0x10142e9854308b9 0x16e42de82850b7e) (w 0x196c28b823512ba 0xede30e86e70a5e 0x136400382af076a 0x22c0a980bb0122)) (q (w 0x84c0e740bb80aa 0xf7606a80548777 0x210a1c1c0390705 0xa4423687930126) (w 0x9fc02a85330ac6 0x1b9c1c1823507d2 0x15d418b40938c3a 0x9c218bc5170336)))) (q (q (q (w 0x282c22580410766 0xc7c02b43b390ca 0x1e1c16980a1121a 0xc5c2bd83730766) (w 0x16f404980170256 0x1542998383046a 0x184432d849504fe 0x1b9c29686950a5e)) (q (w 0x24e28b83dd0c3a 0xe3c0dcc1b90af5 0x5f60be80ae8767 0x2ee43bb858b188d) (w 0xf94028804f065e 0xada1f6ca0b10ca 0x4ac1f687a1014a 0x10441b9817d002e))) (q (q (w 0xc5c2de83e90af6 0x125413f8383046a 0x18442c886d90a2e 0x1b9c29686950a5e) (w 0xabc04983b30c3a 0x167c05d8093848a 0xe41da40bb84fe 0x2ec1c6846e82fb)) (q (w 0xc5c1da438380aa 0x15ec1c18093000e 0x24e05d838d055e 0x1b9c2de82350769) (w 0x1c66784050c3a 0x24c1d6893f1526 0xabc28b827f00aa 0xe340dc40938176)))))) (q (q (q (q (q (w 0x1f820dcc0930176 0x1b9c2de823513ea 0x2bc2c8861d0db2 0x2a4c0038ccf080a) (w 0x6e42c083ad127e 0x145c13f80550126 0x1f92049c0bb055e 0x2ee3f387f303fa)) (q (w 0x29e13f8563014d 0xe640dccc3f1935 0x18743738055014e 0xf64037840283fb) (w 0x174c2ab854307a2 0x64c21481870b7e 0x13ac2bb873f0a2e 0x1f9405d840d06e6))) (q (q (w 0x14b435181fd0fce 0x91413f859f0126 0x2ee045805509b2 0xeda0c3c1950fcd) (w 0x16f42028153177e 0x187437382350a2e 0x103423688368327 0x145c2de8193048a)) (q (w 0xfa413f80550ac6 0x22c11a861d0dce 0x24c0c3827f1422 0x3420c9c0bb04fe) (w 0x187437382d50372 0x5f413f809301a3 0x13ba05dc0bb0326 0x51c3be80c30ce6)))) (q (q (q (w 0x19c4454830d05ba 0x87435d82870512 0x12e410883f305a2 0x1f9c3f987e50e3a) (w 0x15413087990fd2 0xac405380c38116 0x1b1c13f80930176 0x210a05dc0bb0562)) (q (w 0x11b41f087ab03b6 0x5e430886e707d2 0x1644297861d0522 0x158c0c38193846a) (w 0x65613f80550a66 0x6e60be827f01a1 0x2ee04980bb032a 0x1f943be814109f9))) (q (q (w 0x50602a853304c2 0x187437383e90109 0xef40a0823504fe 0x96414382b8810b) (w 0xfa43d581d1182e 0xe20a0ca4b046a 0x214068c27f01a2 0x158c0a08186810b)) (q (w 0x19a413f80550a66 0x21430e86e70b22 0x24e04980bb01a2 0xac426c84fd0ef9) (w 0x14cc13087e50186 0xef413f808b00aa 0xf7405340bb87ba 0x17642eb40a78176))))) (q (q (q (q (w 0x1b9c32185550d3a 0x187430086d90c9e 0xa1c14485910a5e 0x1fcc0e88213182e) (w 0x14cc2b187990fd2 0x143205dc27f00aa 0x119c1ed83a70dd6 0xe3c26888e902aa)) (q (w 0x30c0af82448187 0xcdc28b80bb046a 0x9fc0578093037e 0x32402a80a7010a) (w 0x21419b85170176 0x24c0df827f014e 0x18c41aa8a6c814f 0xeec0c940bb8d1e))) (q (q (w 0x30e3d5881907ca 0x292c29985630325 0x14cc1da85630186 0x30e02a827f014e) (w 0x30c41c84bb1085 0x29c13f8563076a 0x32ac3de83a8814f 0x35401c82350d8e)) (q (w 0x28d2061c055014e 0xc01982870512 0x1e241698b111426 0xb542b180170eee) (w 0x3460908127092a 0xfa4159813f04c9 0xc0c1438289063e 0x18741ad86110dce)))) (q (q (q (w 0x158c09080d10a5e 0x300a068c23505aa 0x190c17b886d02f6 0xb542b181ad0f0e) (w 0x50641c87a1046a 0xa24052860703c5 0x1b9c0a0839f050e 0xcc334865b0c22)) (q (w 0x1644297861d1426 0x210c40682d31622 0x8d406887a11072 0x9fc29985630072) (w 0x29c16a8093037e 0x80202ac0c300aa 0x6cc36383a500de 0x15404280a70126))) (q (q (w 0x1540dc80a6810b 0x15604585f5010a 0x1df405080ef0d0d 0x15429788a90fce) (w 0x54c22e4085848a 0xe5c1a58367002a 0x214049c3af0117 0x6844ec8482810b)) (q (w 0x1e4c5a881df0b86 0x1e343c3892b1316 0x14640d085c4814b 0x15c14386ed0e1a) (w 0x1a1c43686cd019a 0x196c45480a11182 0xfa469986cf0a5e 0x29430e86e7046a))))))))) (q (q (q (q (q (q (q (q (w 0x1b64334814304b2 0xfa469986cf0b22 0x52c30e86e7046a 0x91404283c3014b) (w 0x338a042c0550126 0x9ec2de83770846 0x203449683cf14fe 0x4b43d08a811086)) (q (w 0x34cc3678261017e 0x1b9c11a83e9092a 0x47a049c0550c3a 0x1bfc12c81610aa2) (w 0x1e043c98d5d03be 0x24c3c687870eee 0x1b6435986690886 0xfa41e183af0b22))) (q (q (w 0x5f430e86e7046a 0x14dc406409380aa 0xfa400680a10f42 0x29e30e86e7046a) (w 0x1e4c37f84670275 0x29c3c38781195a 0xf0c0a58093048a 0x2140be823507d2)) (q (w 0xebc02a861d0dce 0x270c0378aac810b 0x17c43f9821107c6 0x1acc1af87ef0fce) (w 0x15469986cf0b22 0x319a049c085075e 0x50c130809502fe 0x221c0cc409580aa)))) (q (q (q (w 0x11344154095812a 0x29412240a79086 0x18440a580a7012a 0x8d404280550a5e) (w 0x1e1a04ac3c30126 0x24c1e180950ace 0xf0c08e4093810a 0x82042c0850126)) (q (w 0xbdc09e83b9019a 0xb54297865b0142 0xc1c0014021846a 0x843bb82d304a6) (w 0x34cc36781a10b86 0x10441f485b9187a 0x187437385190b7a 0x32f2010c2d5046a))) (q (q (w 0x38401080170be2 0x321401280391956 0x7a010c055010a 0x85c1e6401f80aa) (w 0x24e2f98020810b 0x11ea04ac2d9141d 0x7a052c79305a6 0x7e04980210bea)) (q (w 0xeac31b82370ae1 0xa1c60d81c30043 0x7440ae8553160a 0x1fb41af855b0fde) (w 0x19a413087990fd2 0x1b0c297864f0b22 0x7c02a861d0dce 0x574142818e8127))))) (q (q (q (q (w 0x21542048751070a 0xfa432d85910cd2 0x7c04986e7046a 0x154297864f0c3a) (w 0x1644334896b10b6 0x227a053c055003e 0x25fc0ae8ccd0602 0x17c442b40bf846a)) (q (w 0x24c05380bf0187 0x7c297865b0c9e 0x91c34640938baa 0x306c22583ab0b7a) (w 0x5743328553013e 0xd7c2ad87ef03a6 0x193c13087e90fda 0x187437386c30a5e))) (q (q (w 0x7a053c01f00aa 0xb5405385d5033a 0x359c3f540d18126 0x29c06881a5017e) (w 0x193c130809305aa 0x24e00f852f0cb6 0xf6c02083d30fc1 0x171c1968373078a)) (q (w 0x57433289c31abe 0x1fb41af87ef0fe6 0x14bc32785910db2 0x34cc367861d0d86) (w 0x29e049801f00aa 0x7c02a81c910b5 0x782068c0a70126 0x2fe11a81a5017e)))) (q (q (q (w 0xb4c0ae820905a9 0x217442a80d1056e 0x8d41f480bf0f4e 0x1b9c00f8093014e) (w 0x1874327865b0c22 0x15a00fc0550a5e 0x15e0508687019a 0x1c4202dc05b0f21)) (q (w 0x119c451806f1352 0x1a4c26885450216 0x7c2f8805a8127 0x147c1cc817c814f) (w 0x42fa801f00aa 0xd742b240018efa 0x85c18f8662817f 0x203412982d30a6e))) (q (q (w 0x184400687a11086 0x1b9c11a83e90a5e 0x21468f40cd8c3a 0x1ddc3c08a591aba) (w 0x14cc06687930f0e 0x164436c86b3003e 0x216144828700aa 0x2964588806f07ed)) (q (w 0x91402b8793014a 0x147c13080850126 0x22a42c886b30cd2 0x52c11a852f0cb6) (w 0x5e414580a700aa 0x7c000805b0a66 0x600f805b0bea 0x144a02bc1890071)))))) (q (q (q (q (q (w 0xc1c4368003092a 0xb5438385c304a6 0x1b9c1f4852f0cb6 0xb4c65580e10c3a) (w 0x8d400b8b11027e 0x15c0538055190a 0x16c00f40018002 0x600080038bea)) (q (w 0xa1c16e83ef19bd 0x22cc60b8d5f0b96 0x1e643f787f30b06 0x164436c86690a66) (w 0x29c0578055003e 0xa3c42e401f8002 0x8d41f481431496 0x7c064861d0dce))) (q (q (w 0x7e02a8001014e 0x7a02bc13f0671 0xb742aa401f8006 0x2f6407b405b8b06) (w 0x1ada042c4df190e 0xb34167809f02b2 0x25fc01687eb1836 0x321405881a50b46)) (q (w 0x187437383e90c9e 0xb5402a852f046a 0xe400f40558426 0x15400f40398312) (w 0x4297864f00ae 0x1362000c0030072 0x1552001c3491976 0x164414382dd0db2)))) (q (q (q (w 0x7e10981d1182e 0x1f743e784b903bd 0xe600087c70fa2 0xe202ac5f105e1) (w 0x14741d780550be2 0x24e03483ae80ab 0x14f405b405580aa 0xe408d82d301ea)) (q (w 0x1e5c3bd83c30fba 0x1bf45a587d90fa6 0x43e387d717de 0x1b3c30e86e70d86) (w 0xe604980551a66 0x77c22382390e0d 0x17c43ee82d314b2 0x3543ec85910cd2))) (q (q (w 0x10c3e887d30f2e 0x15427e87ce80ab 0x1f1c021877b09a2 0x14cc1d783bd0002) (w 0xe61d780690072 0x401c802301f9 0x156000824b0073 0xe602a82a90071)) (q (w 0xe601c832b00a9 0xf5a02ac3db0871 0x10aa052c13707f2 0x3f43e383af1496) (w 0xe604980390002 0x1f4202dc24900b5 0xe4000877b001a 0x181c3248bd0801b))))) (q (q (q (q (w 0x131c10d82170176 0x1db446f8661084e 0x34cc298869714b2 0x1e4c16983e51792) (w 0x1ddc3c487810f0e 0x158c01c83b50036 0xf2a049c00d0786 0x2c02053c07517ee)) (q (w 0x32400680390036 0x24c0be800d0036 0xa9405f40938072 0x1e243bb86ff01ba) (w 0x1bdc10d879307ca 0x1e4c5a882d30d6a 0xf943c783b50786 0x24c00d87870f02))) (q (q (w 0x1f72006c00d0072 0x1ea40e7401b84ba 0xeba01cc3e50426 0xcfa006c00d0bea) (w 0x1cc63a40938146 0x3f408780a3003a 0x356414d8cab0002 0xebc006800101fa)) (q (w 0xeba000c3af0bea 0x3562006c00d044a 0x4006407397ca 0x1c5a006c2a70003) (w 0x16ac1ab8181147e 0x2b418a84c9098a 0x277443286ff1476 0x303c420877307ca)))) (q (q (q (w 0x1b6446f8309102e 0x16442f786690d66 0xdcc1c78cab0002 0xe1c2bf858115b6) (w 0x40db851d068e 0x81c6558cfc815f 0xb2416582bb01b2 0x2c600081b70582)) (q (w 0xc9c2d582210e41 0x81c2c880b10db2 0x16040ff838f0002 0x5bc1c3857f06a2) (w 0x2bc0db851d068e 0x14741d040af8002 0x17aa057c001015e 0x321c47586670b32))) (q (q (w 0x3641748a2709be 0x5423140b18002 0x12cc2d8846708ba 0x1d4c16582c312f6) (w 0x38c1ea80ab181e 0x216a055c00111d6 0x215c4f883730dae 0x66c47585990156)) (q (w 0x81c26b40ab8002 0x6f41b38117060a 0x1a1c3ed40b780ba 0x30405b82450f22) (w 0x2bc29788a90156 0x15cc55d40ab9082 0x8b451384df190e 0x2de00080d905d2))))))) (q (q (q (q (q (q (w 0xdcc11585d10959 0x2ee0008723053e 0x2ec05fc51910ad 0xf1437786888177) (w 0x1e443ed81090c7a 0x429788a9102e 0xaf442b85190e46 0x40cd80bb0182)) (q (w 0x2ae05780ab10b6 0x2ac65580b1016d 0x4e400040ab815e 0xb6c2c288568163) (w 0x1f6c031828719fa 0x28ec1f28427039a 0x88c42088170dfe 0x2b6c65580b10056))) (q (q (w 0x1b6435986690156 0x2ae00080af0b22 0x2de42b842d10bd 0x2ee41e8a810841) (w 0x852055c0ab0bed 0x1a1c46080c10082 0x1b5c21683730fba 0x9e43b740c9848a)) (q (w 0x1bb2066c42d1026 0x101431e8ab30d96 0xdcc25684a90182 0x146425984270e46) (w 0x216437f8a3b009a 0x1acc3ee87ab1032 0x237c29788a90b22 0x34630e86e70bde)))) (q (q (q (w 0x29e400040cd819a 0x3761b9821481ab 0xf5a070c5f10155 0x38e19084790682) (w 0x33f468e85dd04f9 0x1b6435981250e5e 0x5461d40ef8b22 0x38c0b480c716be)) (q (w 0x85421483890262 0x230414e804118fe 0x36404582450142 0x1f64091852f1152) (w 0x1cd200ac0010f1e 0x24743b88cfd14b6 0x1bf442e80ef002a 0x3742b640158b22))) (q (q (w 0x216446085830082 0x14bc45480c90fae 0x37612285ef0da2 0x1e34071c42d0f25) (w 0x3046b3863c81df 0x22c12280dd0192 0x3bc0cd852f1152 0x66c05580af002a)) (q (w 0x2ec41f401581c2 0x9421680168177 0x38405d8015190a 0x200ac19b015e) (w 0x6d400040c985c2 0x3d60db800081bb 0x206cc0d90001 0xb04000410b857a))))) (q (q (q (q (w 0x47616280008237 0x2092c2c70001 0xba4000412d8586 0x4e616480008263) (w 0x8ea09dc00d035d 0x340d5413d801a 0x48e09180008283 0x20a1c2e70001)) (q (w 0x25cc000414b85ca 0x566006867a82ab 0x20afc2bf0001 0x34535417985ae) (w 0x5f617c800082f7 0x20bfc18d0001 0xc9c000418196be 0x6261948000830f))) (q (q (w 0x1a720c6c00d1289 0x2ecc000418f801a 0x65618980008327 0x35a0cec00d1489) (w 0x3406940d7801a 0x6865d1800081a7 0x20d2c5df0001 0xd1400041ab8686)) (q (w 0x6be2198000835b 0x20d9c4590001 0xd1c00041b588b6 0x6e61a98000836f) (w 0x20dec9250001 0x9d4000406180c2 0x7261b88000837f 0x20e9c3870001)))) (q (q (q (w 0x17c00040ed81da 0x76e139800080bf 0x20efc31b0001 0xd3c00041e186d2) (w 0x7f61ca800083c7 0x2100cad90001 0x2cc00041cd839a 0x82600684da8167)) (q (w 0x2108c5a10001 0x125c0004215873a 0x19e0338000842f 0x210dc2fb0001) (w 0x33e4000421d845a 0x8962a080008447 0xc920a7c14f0001 0x1dc000422d801a))) (q (q (w 0x6377800080ef 0x2520f8c00d03e1 0xcc41f8400d801a 0x5843b8811f0342) (w 0x12cc2f8885d0e6a 0x106c37f8a3b07ca 0x205442a884904b2 0x1f6441f87a70f1e)) (q (w 0x16443598669092a 0x14b435185ef11be 0x25600a80ab015e 0x28ec1b984b30341) (w 0x3442c184f30ada 0x1b442c886b3019a 0x2ec07780cd8bde 0x66c057809501c2)))))) (q (q (q (q (q (w 0x87400b4015802a 0x9436b842d06e6 0x66c00a8c851956 0xab40a84015815e) (w 0x7040e18cfc812b 0x1fc5a585bc81a3 0x56203ec09b00fa 0x352068c02f01a2)) (q (w 0x5fc04a40e181b2 0x230406080410402 0x132c5d240958d0e 0x1f443ee87d90eba) (w 0x3840458245012a 0x14bc45485910dfa 0x2bc05580150be2 0x1bc1b981648117))) (q (q (w 0x286c28c87151386 0x1e343c387930f1e 0x1b442c886d90116 0x2ac00a85f10bde) (w 0x9e440a408b815e 0x33204ac85d0ee2 0x246a04ac09501a2 0x254421876900c6)) (q (w 0x42402080d90be2 0x18f403e852f1152 0x187437380d50182 0x18c2cd878680c7) (w 0x17c404580d501b2 0x5605780ab002a 0x5c06c851903c1 0x546428cab004a)))) (q (q (q (w 0x1bf436880ab0be2 0x5605785910bde 0x1f4c3ee80e70eb9 0x1740ee40178f2e) (w 0x2fc2de406380be 0x252c17f84050456 0x22e30e86e70726 0x28c31e8b6f052d)) (q (w 0x42c17f82830122 0x5bc42d808b0182 0x5405780631082 0x2560a182248117) (w 0xb2c05481330501 0x942051c11d0726 0x22a402084010212 0x2ae10280a98a5e))) (q (q (w 0x2ac14285ed0409 0x18c0b780a30182 0x22e05780150116 0x28e14c816300c1) (w 0x54045812300cd 0x524390874a817f 0x5bc17f82f5012a 0x6bc08d80a300ce)) (q (w 0x22c05f80690146 0xa1419f4095802a 0x6fc08e82cb0ea6 0x5bc14280aa819b) (w 0x2fc06680c1067e 0x540458095037e 0x2ae0b78148812b 0x30427d872700ce))))) (q (q (q (q (w 0x78442140cd8272 0x2ac39340d18446 0x61c06880c109f6 0x17bc37e86d1019a) (w 0x203441f892d0b22 0x28c05780950f0e 0x5404580bf00d2 0x24a045ccbd00d3)) (q (w 0x1a46ac808b0536 0x17a440b4015802a 0x9143ed879110ae 0x1e24073879280d3) (w 0x22e343802b0eee 0x215a049c0a10345 0x19c4186409599e6 0x22a404580168157))) (q (q (w 0x14bc0558b0d0a5e 0x6ac2f381b6802f 0x2ec41c5408b8a3a 0x5404580ab80ba) (w 0x19d42338718815f 0xd2c11f824504aa 0x33f414282cb025a 0x1a8c33884d703ee)) (q (w 0xcb4103852f0a5a 0x22c05781f90da6 0x82c05940bf802a 0x2fc0878cab0262) (w 0x22c05781f916f2 0x20d2045c0b1002a 0x1e443b988170916 0x14b435581311082)))) (q (q (q (w 0x24c3c840af90b6 0x80a049c2450fb6 0x8ac04986350912 0x14740bc80af025a) (w 0x1c5a049c0150116 0x1d8c213835d0b2e 0x334c1f286ff1476 0x135c0568841102e)) (q (w 0x8ac1f48093040e 0x164435980af025a 0x22c0bc861d0dce 0x326a049c0150a3a) (w 0x321409580251922 0x17bc368819b0126 0x5428e808b02f2 0x1f72045c5f701aa))) (q (q (w 0x216a049c7d7085a 0xb2c08e40ad816e 0x2de18a880e815f 0x45200dcaa50035) (w 0x1a2205fc19b01ea 0x18f43698001065a 0x73442b87db10b6 0x42c06080150f22)) (q (w 0x20d2000c0f50116 0x1b4c19686750fee 0x1a8c060801500ba 0x416a80f50a5a) (w 0x812000c0b10116 0x42412280410912 0x1aac29788a9087e 0x1f4116405d8a5a)))))))) (q (q (q (q (q (w 0x25441a863d009a 0x30442d8791102e 0x14b434a852f1152 0x187437385ef0da2) (w 0x22c000851d02f2 0x103c034408b802a 0x1c16a852d0d46 0x600a80010116)) (q (w 0x2102034c51d02f1 0x33c461240018002 0x914296863d0d56 0x10343cf84748117) (w 0x2ac19682070092 0x104016846b0da6 0x164405088c100ca 0x1b9c0f2852f1152))) (q (q (w 0x1c7c113402d8c3a 0x1e5c30c8605093e 0x4240188c25013a 0x91404581070d0e) (w 0x1644359852f1152 0xc630e86e703ca 0x1bfc51d8197078d 0x1acc29788a907ca)) (q (w 0x1b4429686950b22 0x164436c80b70bde 0x22e2f8800080cb 0x1ec1f987350339) (w 0x1bc084830f0e4a 0xdc1b981650082 0x146421689c30336 0x22a44188833106e)))) (q (q (q (w 0x74c2f786d10a5e 0x2441cb40378a3a 0xd2c369407b861e 0x14740e9807b0082) (w 0xde4328862e80f7 0x11ac2348247027a 0xc645f189c30b6e 0x32c3ec8b4b0fba)) (q (w 0xc4238840d005a 0xdc03d824503ca 0x1b9c2f786d1077a 0xb628e81d30c3a) (w 0xf6c2b4806f1589 0x1e3c5a882311256 0x1acc3c6879316ea 0x74c2f786d10b22))) (q (q (w 0x22c00a802d0a3a 0xc612f822c805b 0x2dc428c8037809a 0x20dc42c885d1032) (w 0x14bc454851d03a6 0x17bc368852d0d2a 0x18bc321814080f7 0x1d9426189d90382)) (q (w 0x28ec026842d0b06 0x20b4418883302c2 0x1acc29788a91016 0x14b434a85910db2) (w 0x2ae63284f2809b 0x154c4a440cd87ca 0x70c12785c1031a 0x205461c86a90a32))))) (q (q (q (q (w 0x1941f5881318ca 0x1b6428e81d3016e 0x17bc36285910dfa 0x34606784b90eda) (w 0x1862070c44301be 0x32c067849b0782 0x91421f840d1182 0xd64066813f01c2)) (q (w 0x1343b684b907e6 0x1acc355807b012e 0x1644296801b1152 0x147412681d30a5e) (w 0x6e00a808b005a 0x6e00d81210429 0x42f8851d03a5 0x261c24c8108805b))) (q (q (w 0xe040b2800d0082 0x2ec1e7819b06e6 0x17c4421883f1072 0x22a441587870002) (w 0x17bc36885910dfa 0xb4297867104b2 0x600d87d1002a 0x8f412f892d0459)) (q (w 0x1b44000880d1776 0x20fc29785ef1152 0x6c4158787005a 0xcb43e44001802a) (w 0x3616a806f0da6 0x17ec1ac83df080d 0xcd435c870f05be 0x1b1c006880d1776)))) (q (q (w 0xb54050802d107e 0x20e43d0882b0002 0x6c3e88787107a 0x14640184001802a) (w 0x1b4442c885d16e2 0x14bc454823d0bde 0x60318000801b 0x6e00a851d02f2)) (w 0x205c04a837b006d 0x14b434a852f1152 0x1e4441a85ef0da2 0x2d90b6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126458871275566),(1,1121523315238363278),(3,1761313),(6,41875428520590413590995451079106494495),(9,5050891987919362433336825118695577),(10,126458871373870),(11,623989486361047529987066036250),(13,129208053137454),(15,37782916819074484688666656),(16,4125806659562610993898473030003359263819628578),(17,123159195344929),(18,126458870415393),(19,7859263348731836309649),(20,68009715026031669142495374),(21,1277980),(22,614088990132480244038054035488),(28,9150044481053545324576),(29,10469253151),(30,1040449725315358862),(31,12148154512),(33,14564114486),(35,1117005966949474319),(36,47834259308566),(38,38884584370721750586892734711864754207),(41,23575307996200166655909898),(42,932323193627697223),(43,20267261987),(45,911161651793965471962231078946),(46,4746623651378014395636973161406490),(47,14362992823),(48,136901547188390),(49,13893034030),(50,579418201644346343353888268315),(51,16711606444),(52,1058472370900680750),(53,8357263911404589678882698687692832),(54,3689560502618242146321),(56,833264898251276334),(57,1121523315842146337),(58,1360113478899384334),(59,6678442016945235763340),(60,3689560502618242146318),(62,111834272426507666664382483),(66,76472638728403265172775066),(67,10183021592041931055122),(70,8634116677870652891278),(71,15503999127),(73,9298194941126648447018),(76,136354945843246),(81,136901479964718),(82,74961924229806287381643406),(83,6775072593529606585026371066912782),(84,644045536126828570),(85,9298212981920080969770),(86,1135043461244567594),(87,11409768509),(88,136353334771758),(89,8117414169228445196442),(91,202323964764257),(92,1117019716349010086),(95,76170591758964639826444334),(97,16980426854),(99,14228750536),(100,12685058205),(104,23021215654072993481275808563141241013528965668891),(105,1254513720396045500426),(106,12215206042),(107,3320567071050024763402),(108,14698127515),(109,1135036313881780394),(110,15772000427),(111,64984374927203939310100506),(113,1134965936882008094),(118,136904835522726),(120,136901479940249),(121,17614299410440977953203345825040949275),(122,15771983918),(124,193140409412957761349448032266),(125,1058466322848465041),(126,12214255649),(132,1288047087694594062),(134,130869909538296972857040910),(136,10551785325185745502233),(139,118211393192089),(140,24696889392),(142,12617859226),(145,11611234350),(146,103366039781530),(148,10201727009),(149,123159127375905),(150,12617924762),(152,16980091037),(155,1117019716349132998),(156,11946770586),(157,1342130966025822218),(162,1657522581810946093),(163,14905419600110310195234),(165,12684992669),(166,463901001343295505),(167,129204831494301),(168,12081004712),(169,136903762043084),(170,1135036313881624730),(172,207189775000682506),(173,255045873156951779398740230154),(175,846776797584769178),(179,1121523314097201198),(180,121510733349021),(181,1121523313157791913),(182,127008761233577),(183,12282290222),(184,127005875298350),(185,15503515694),(188,1058470171877425198),(189,168229104672791),(190,129203757498414),(192,120960977617053),(193,20771256487534396929599369425507860498),(195,100617327837352),(196,824252201572737178),(197,1117019716349255887),(199,91284894117780385517895718),(200,1040445326933696657),(201,139100369076378),(202,1022418831782789166),(203,1630431714076123171),(204,5111736738432681950130636503375898),(208,120960977551517),(210,103366308298922),(212,264949393581915285490501992470),(213,129205233991726),(214,129204562903086),(215,986388935117963421),(216,15533275522623704064022),(217,12684951709),(218,1058466322848481437),(220,824257148502597678),(221,8265069139324829958175),(222,16711606441),(228,79717680291870),(229,1013428126947156118),(231,30831187428854747728461856),(232,3758481440),(233,138554237534254),(234,16711352353),(235,1058470170803470504),(237,15771820078),(238,118211393020046),(239,129208119599150),(241,8523418179786486661166),(242,203424282624101),(243,8633846428353745231919),(248,262474420197709230964178378775),(249,1360113478899417102),(250,1360112928808026126),(253,94019452526638),(254,136350851612718),(255,96768433111086),(256,12148097178),(258,93469629595694),(260,1342132619454013450),(263,1040449725315334286),(264,123709756686493),(266,123148389589022),(267,16711606453),(268,16617195852106399555694371816975097866),(269,1058447079784145063),(271,97318390079534),(272,97318121644078),(278,896300930824261719804348612618),(281,17614299425297769913979851183625953290),(286,10551947481160811274251),(288,113812742193227),(290,1753174),(293,15100985398),(294,76170591758964634859864094),(299,67792717120837213158438831358239571999),(300,175925551767584),(301,7969808679346279465096),(303,409868250168680467),(309,1396146674501828646),(310,12766061198457352970266),(311,1396146674501730326),(312,1396146124410372118),(315,12618036867212570648598),(326,164379270201354),(329,856757880895007686586643243027),(336,1058466323318300826),(337,127008761372718),(340,129207717257262),(341,103915459821614),(346,11812552750),(362,704545),(367,463918595677175822),(369,9298276034514693767255),(373,8302021240248908120221),(375,1058472921126330575),(376,1135036313882026191),(377,130872971697813208642543630),(382,355810211233259546),(389,69520835506110756309753871),(391,17594266599438),(392,1044962122311065646),(398,113810863341614),(401,16644243489),(409,9150625516330956423214),(413,58830852251686),(414,1121523315976249390),(432,127007485935662),(433,986399382491603098),(434,13651631037323959394354),(437,481941788131934246),(438,960673812940915499691307376719),(439,8486484176286729830430),(442,68005435052602008715665439),(446,12765556771658379026443),(447,127008761053230),(457,1053962723690922138),(460,127008761307182),(461,3689704624953277808671),(469,32342455257719094366240786),(472,1135011021960126620),(484,1504246261309063182),(499,74961001325051180709314591),(509,1117005960439922719),(511,792375328035974368406157058095),(512,9731956782),(532,136901614207129),(534,68726658228266),(538,1013393482733314071),(542,1035907085977788447),(546,12987070831177098764368),(551,1540279456911474710),(554,65289927079803383096459400),(560,1117005969499742240),(562,55497297290311987246705503494408912910),(576,103372308198059121276739606),(583,1058466322848104590),(589,1558296054712647754),(590,1558296054712647706),(592,1558295504352788506),(593,247724370401951767),(603,579421831557904806560567574559),(607,4612167953621134729247),(616,127008090284239),(619,1116992773346951200),(622,614087781022193188667488722970),(635,3948067150369521066031),(639,2028456387322359838346022978994186),(643,1585320401323098192),(654,1884387),(655,1917155),(662,428),(663,432),(664,53332220182560),(670,1612345298024603689),(712,413),(727,50033685356566),(730,1013430876934242385),(733,50583642497050),(738,13726043990878331502642),(739,166029410222094),(740,563003285842837578),(741,202317388120111),(743,563003285842886688),(758,12349530255),(759,424),(764,213857293451274),(765,27506272499040244306853919),(767,218255339962378),(768,14315123789751604543522),(769,222653386473482),(772,7785300018),(773,3449143),(774,468418345470132256),(775,3514655),(781,103370832354941637258575959),(782,420),(792,1837523629186318408),(796,123624987840968476691021842),(798,17594266632214),(801,3186987),(807,3547439),(809,10551893412126692425745),(812,355810211233259542),(813,3547447),(815,463920795304517711),(824,3547457),(825,1824007879146070043),(833,3318087),(835,10551929453568162258970),(836,58830784872486),(842,3514703),(843,53332488618016),(849,3514711),(853,3514715),(854,50180385232885341968731617219062284306),(856,68726658039856),(863,14942074387581001416719),(865,3449191),(866,3481959),(867,15033565217),(871,3416427),(872,3481963),(874,124806650757288),(877,26391433527334),(883,3449203),(892,68727262240860),(895,53332220174368),(897,50583642456090),(912,123159127916625),(916,486447589735653418),(945,6979977264),(946,563008783803605040),(947,119857237147681),(949,309515236545922659105659748386),(950,563003285842821152),(954,10551893420373029634070),(956,1121523315976560841),(965,63777782030386),(983,1540281106246066198),(989,11807051200045271744542),(991,12214599734),(992,16980033590),(1019,3579078226799849906202),(1021,1040432681274703918),(1074,1504255607157899334),(1076,113813011112078),(1081,1058459725644046478),(1098,79171347423262),(1108,3547423),(1110,11142297321521979711530),(1113,175925618925600),(1133,3514721),(1142,3481903),(1146,463901001410535438),(1151,3416445),(1157,16710893598),(1169,10470162465),(1173,128649773473822),(1175,119861197529238),(1177,11031603344631304355874),(1192,3506223),(1194,11437373169657520111647),(1199,136349642858551),(1210,15503999119),(1217,127007553347729),(1234,14564376787),(1238,6715263390866586460175),(1249,1630371791766306890),(1253,1040449725517127830),(1259,1139539913509298381),(1260,1657384043413250121),(1265,12282306713),(1269,14497276114),(1272,120410886193306),(1274,1657384043010449455),(1280,15571149026),(1284,12617969311018801094687),(1294,15089999657227509891106),(1307,1135036313881903306),(1309,1585320401323024416),(1310,2028466291749552967052931537059858),(1311,31737512876698645807292456),(1335,7564079388915934544008),(1345,129758144053347),(1351,1540278906014392339),(1354,1657393389530578992),(1400,8486511180284925698087),(1403,1135030266030170142),(1404,129207784546474),(1408,2072606),(1410,175925887361056),(1412,1035941169831927838),(1419,118209849516198),(1424,1135036313881682090),(1432,1134986279256711183),(1443,75263159357832243644145800),(1445,1053968768856514614),(1448,128651249950750),(1452,981863889644036127),(1469,927841582420713487),(1500,202317387923503),(1501,8265123242997524987979),(1507,1117019163639275559),(1514,1008919572671488015),(1518,126454038577185),(1536,936862535503691847),(1543,136351656902713),(1547,4026916896),(1549,166029410254886),(1553,247715023680618510),(1556,1468229559589126215),(1564,114857251076358489888112700),(1568,9298212975316300472413),(1570,936862535504150543),(1573,13208350699117684908079),(1586,1135035762783133774),(1596,1040455771018895529),(1602,128657893703713),(1608,13355924651156800397354),(1609,109416420733248411758051358),(1613,123159932780577),(1615,113259898847265),(1617,1134992876326101023),(1619,13356005718149586182223),(1621,15033663521),(1622,113256207884318),(1630,16644833313),(1641,1855536377958367264),(1643,12986944727088460570656),(1652,1441220603389673501),(1659,936862535234707471),(1665,1558296054712688666),(1685,104580717454789893985386522),(1689,416),(1693,3758489632),(1707,916146359718113035518801985586),(1708,15033630753),(1709,9298140911124588765262),(1711,1657393389530382383),(1713,111230473617514603169456176),(1719,16980574304),(1720,1843230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501339 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc640a8c411475 0x6c00a8cbd0059 0x74a00dc8410002 0x304092402d8be2) (w 0x18201bc19b0596 0x48c0fd8151052a 0xa4c31c406f8146 0xf9466b833504ae)) (q (w 0x21544198815104a 0x1acc29788a90f4e 0x14b435586a30d2a 0x1ee2c886d9016e) (w 0x342026c04d106d 0x319405580df13b2 0x164436c84431032 0x22c653800c8117))) (q (q (w 0x1342f786d10a32 0x362c886b30062 0x3440980650331 0x340a006c24d009a) (w 0x2ac1158c39006e 0xc64048d571ab6 0xdb412f81970bf1 0x1bfc1bd823d1476)) (q (w 0x1b4437380b70062 0x1acc36c86fd0d56 0x3403d804d1152 0x164429685ef0c3a) (w 0x542f8824d0a5e 0x6c28e802d0002 0xc628c822c801b 0xcd4206837b0bf5)))) (q (q (q (w 0x9464d812b042a 0xc201bc2d5190a 0x17bc30786d1047a 0x2eec406852d04be) (w 0x1e1c41e882b107e 0xb40008037001a 0x600d80150a3a 0x3628e85f303a5)) (q (w 0x1e3a00ac5f30001 0x20ca00dc78d01c6 0xb64188837085a 0x66c000800d0159) (w 0x324c3c64031802a 0x13601881fc806f 0x1e043c28b510e51 0x1f62032c78f0f26))) (q (q (w 0x10b4396407b8126 0x1152045cb310e5e 0x11fc045801d026a 0x18f43298091086a) (w 0x914296860f0212 0x1ec055801b0d0e 0x6e296860f0be6 0x147415a80151641)) (q (w 0x24e01880b08117 0xbb40e5800b04b5 0x91423f8047026a 0x2440848687086a) (w 0x42402087db0556 0x39408880868017 0x70c0e287db01d2 0xbc2fc81590c3e))))) (q (q (q (q (w 0x694121801b027e 0x42431e807d0016 0x164431280c10002 0x1874373852d0c1e) (w 0xac018808b0126 0x1e4402680d9002a 0x3600680008017 0x134060806900b9)) (q (w 0x1e4400580930062 0x14004817c8017 0x2d41108128800b 0x3ac0a581950daa) (w 0xe4a00ac10f0192 0x34049800b000e 0x324425f88588037 0x17cc42d80ab005a))) (q (q (w 0x2c16a8001006e 0x3404985ef0da2 0x66c0fe401b8036 0x44c0e4401b8036) (w 0xb606c802b1246 0x30401684dd1a55 0x429686ab0036 0x34049800b05aa)) (q (w 0x2005c0010bea 0x18c005400d8bea 0xde07f84dc8037 0x11e110821f030d) (w 0x13600085f50099 0x183c08480410409 0xc4060816f0a5a 0x2e0058791009a)))) (q (q (q (w 0x1e44005802d09b9 0x13406080010036 0x147c04c8001801a 0x354006c0f50017) (w 0x415183928037 0x1f2a016c0f50a3e 0x62018c7dd096e 0x183c04881090082)) (q (w 0x200cc52d0c7a 0x1e42026c00d06c2 0x1410280110032 0x6c060800102e6) (w 0x692005c00b001a 0x76c002803f002a 0x3640bc82b503be 0x77c49140058002))) (q (q (w 0x3400d8001000a 0x262002c04d0016 0x1600080050a3e 0xccc05c8c790ff5) (w 0x6542f6400b82e2 0x3d40ff811d03b2 0x5c4005851f02fa 0x1832006c001000a)) (q (w 0x1b1c390854b0a9e 0xa041548011050a 0x11c18e800d0372 0x5f40ff81e3040e) (w 0x2c0b8851f01ea 0x358a002c001000a 0x81c2c880bf0db2 0x2a5441b400b81ea)))))) (q (q (q (q (q (w 0x284024840d1066 0x164403286d90062 0x914103854f065a 0xdfc2a4854d005a) (w 0x17c40b983990546 0x147c0cd8001000a 0x81c00b400d81ea 0x364151837f048a)) (q (w 0x30407a851f0be2 0x14000800d0bea 0x15242a7800a801b 0x17c40b9839906fe) (w 0x17d400680f50a3e 0x2d2005c0050002 0x10a400e8089011e 0x43c6558d590d8e))) (q (q (w 0xcf40a885f50016 0x407a81230a3e 0x7640d2400b800a 0x440b38229007e) (w 0x5cc10281ff0802 0x2e00080050016 0x6b40d581890761 0x147c0768310801b)) (q (w 0x17c405181ff001a 0x18414a807100de 0x2c000800502e2 0xa140ea80a8801b) (w 0x1c400680c10536 0x5c40028061052a 0x1cc2000c0010016 0x163c88857029a)))) (q (q (q (w 0x17bc4768bc71835 0x7cc456830a8017 0x2006c2131836 0x460cd800b8016) (w 0x5618781f10211 0x4400080af182d 0x660908d6e802f 0xb600b801b8f22)) (q (w 0xc628e80db02bd 0x10419180290009 0x215c087800111ea 0x48400088410426) (w 0x215c27b8816800b 0xc4015885b000a 0xb5407e87910226 0x4008802d002e))) (q (q (w 0x460cd815e800b 0x70c00bc933031d 0x71c4998208805b 0xfe2f880048063) (w 0xb744188673028d 0x128c42c82f10c7a 0x305c36d88ad001a 0x744143866904b2)) (q (w 0x164436c82130232 0x362f788ed00ae 0x147460b82cb0022 0xdcc10c849a808f) (w 0x1db425c83ef07d6 0x21cc3e887cf146e 0x12c5bd824b05e2 0x1b403c871b0082))))) (q (q (q (q (w 0x11c3cb87d30fba 0x11e4a886ab0a3a 0xbc026c6430275 0x1d416e82d90c02) (w 0x84c60b82591836 0x1e343bd879302ba 0x23b402387770f12 0x158c2c885ef0cd2)) (q (w 0x215402d8858808f 0x17400888ac80bb 0x305c0e880570596 0x23b42c886d90426) (w 0x1545bd40118bde 0x270c0f786890082 0x1ec3ec80791abe 0x1f4c3eb87dd1696))) (q (q (w 0x34cc36780110f2e 0x1e02008c5910db2 0x1d41b98055988a 0x270c19683db077e) (w 0x24ac3448d5f0426 0x1dec3c7879302ba 0x1b6447680110f1a 0x34cc2c885ef0d9e)) (q (w 0xa1c1354011808e 0xfc0084047845e 0x66c09c40118002 0x42fa8af0807f) (w 0x306c115803e80c7 0x284090806304e2 0x17bc47680fd05aa 0xfe000861d0c16)))) (q (q (q (w 0x2ee42f285031215 0xc0c144802f0062 0x84c0238c1b00ea 0x1e343c9815d07fe) (w 0x158c01f87770f12 0x19a469988ff01fa 0x17bc47685910db2 0xfe000861d0c16)) (q (w 0xeac032c5f51909 0x306c1388289046e 0x4640318955008e 0x405082130242) (w 0x164436c80fd05aa 0x187430585ef11da 0x2c241ed8cf680c7 0x84c4e18075065a))) (q (q (w 0x24ac0ae86891abe 0x18c3c6878f0f26 0x1b6447685f1007e 0x34cc2c885ef0d9e) (w 0x4407e82d50002 0x4c40424005800a 0xcec29283aa8023 0x23d400a807d041a)) (q (w 0x1b9c296860f061e 0x4fc30e860b008e 0x7bc0f4810c802b 0x1a60cd820080c7) (w 0x9ac4eb8117181d 0x14740c9822b08c2 0x57430e860b000a 0x2134356406d8002))))))) (q (q (q (q (q (q (w 0x305c109806f80ae 0x1a1c12c82710102 0x57403682450142 0x14b430780050486) (w 0x17bc47685910cd2 0x215c000861d0c16 0x1474006406d8be2 0x1403682010336)) (q (w 0x134300406d8002 0xa240168c1a809b 0xb61098c171166 0x1ddc3c4878d02ba) (w 0x19a4002824300da 0x42f788ed0b22 0x97c0ad406d8ac6 0xb740cd83731836))) (q (q (w 0x1f043ee8201146e 0x26b424788730f9e 0x1e4020804b16f6 0x1f4c3eb877b182e) (w 0x90c28e806d0f2e 0x42f788ed000a 0xe6c07c81a880db 0x14940d3813f0aa6)) (q (w 0x17bc3628c4b06ae 0x132038c15d0d12 0x4640e180710096 0x15c1448c1b002a) (w 0x19a41098c171166 0x17bc47685910db2 0x136121801582ba 0x305c45980c300b9)))) (q (q (q (w 0x19a402687a50426 0x16f2026c5910db2 0xeac11b827100fe 0x57462585531836) (w 0x1e243c6878f1256 0x1b144768243009a 0x1874373860b0bde 0xdcc6008688809b)) (q (w 0x357c4e1806307b6 0x1f6c2f887dd00f6 0x1f6403c804116f6 0x1f4c3eb877b1696) (w 0x1b44036804d0f2e 0x16442f7852f0db2 0x1b6a026c0050002 0x23b40f9405d82ba))) (q (q (w 0xa3409d40638bde 0x1a402e406d8066 0x1042478b7a80d3 0xfc00540718002) (w 0x13400282010336 0x17c4026801b007f 0x79c06a401b807e 0x44c5ee802b00ee)) (q (w 0x43c00d878d087a 0x6e0008005009a 0x14026806901f9 0x4109801b0002) (w 0x96416c8030800b 0x216460b801f001a 0x19a42b187a5108a 0xbc4497400d8b22))))) (q (q (q (q (w 0x1a1c122863d0122 0x406089510c1e 0x84c12c86ac8037 0x203c3cd8047160a) (w 0x12c006815d0036 0xbf431e81090136 0x183c00280c10a3a 0x23b42c8866912a2)) (q (w 0x430e860b0bde 0x96416e8016801b 0x5740238b050426 0x1ddc3c4878d0f26) (w 0x16443348563001a 0x187430585ef11da 0x9b451b400d8002 0xbc443987d10f9e))) (q (q (w 0x1045bd89ad0496 0x1f4c3bd87dd00f2 0x2544355800d0f2e 0x14060851d0002) (w 0xa1c13386ac801b 0x22cc582821304b2 0x6e3d28845002f 0x11c109825900dd)) (q (w 0x6c0ae85f1182e 0x17bc47685910cd2 0x18f404d861d0c16 0x140608001001a) (w 0xfe023802c8063 0x187433488ed0c16 0x1ddc2b185910bde 0xc43c6815d0f12)))) (q (q (q (w 0x1f0400640318002 0x154407c400d8062 0x6a018cc4b0d12 0x17bc47685910cd2) (w 0x136060863d0002 0x1340ae80470029 0x14060863d00fa 0x3430e86e70c16)) (q (w 0xf6c02a40158002 0x357c47a8373078a 0x1a2419682131386 0x1e3c495879302ba) (w 0x164436c80150f1a 0x400685ef0da2 0x6e00d8000802b 0xfa018c15d0061))) (q (q (w 0x57402b80311092 0x42403e804b0036 0x19a4060863d05fa 0x196c454864f0b22) (w 0x187437386c30a5e 0x614010401b8002 0x312c37381eb1a76 0xdac0cf861d0d86)) (q (w 0x14bc32d815d008e 0x574297864f0b8e 0x1ddc3c4878f1256 0x542ea801b0f1a) (w 0x560068001000a 0x305c0bd82490b89 0x1b9c2c886691166 0x1bc432a8b4b0c3a)))))) (q (q (q (q (q (w 0x1b9c31e807d0d7e 0x1406081090c3a 0x34000852f1152 0x175400a877b0f2e) (w 0x14f412486ac8037 0x22cc60b821303de 0x193c2c8866900f6 0x2d2c30e86c30a5e)) (q (w 0x6c3eb87d30f2e 0x1dec31e810900fa 0x187445486e7002a 0x1400680c10a5e) (w 0x203c00b400d8002 0x24404d8245041e 0x144020863d0d0e 0x15c45485910cd2))) (q (q (w 0x62a00ac52f0c9e 0x5140a340178006 0x14440b401b8d92 0xc60f6826e8043) (w 0x171a00bc975002d 0xfe000852f0c9e 0x19a401f82671165 0x401fc30f0b22)) (q (w 0x1f4c3cb8078808f 0x11c580404d8002 0x4580802100ab 0x30a450440698be2) (w 0x1a0c35f8411151e 0x1b6402b81190036 0xa2414386a30c9e 0x305c296852f0b22)))) (q (q (q (w 0x74200dc21303a2 0xfc020803d12be 0x1a4580800d0002 0x284187403f8be2) (w 0x6c02a406f848a 0x2c0400685330002 0xfc1228069077a 0x135c32d8030807f)) (q (w 0x132018c95f0a5e 0x1363bd800116f6 0x16e201fc03f0f81 0x1d4131819b1506) (w 0x305c2c085d900c6 0x193c00f821303a2 0x15630e86e70a5e 0x402387770f26))) (q (q (w 0x1a6006803f0a66 0x1d40fa81c100d9 0x98c041860880db 0x17640a3802d0d7e) (w 0x193c2c68289050e 0x7c0e88c170ce2 0x203c299852f002a 0x158c00680510f36)) (q (w 0x1a400080511032 0x1ac5ea4077807e 0x2c1410985f505ba 0x1e043c987770a66) (w 0x19c43c886d90002 0x3401f85910a5e 0x7a034c06900ee 0x1443cd881918ca))))) (q (q (q (q (w 0xfc0068533008e 0x7a023c0690002 0x34035c53316a2 0x1e4c03487770002) (w 0x1b2023c047007e 0x145c20285bd04d2 0x15c12280171396 0x24404d80a10212)) (q (w 0xc3c307864f0dce 0x4296852f0c3a 0x5c03740698ac6 0xc200bc0690a3e) (w 0x11c0008003007a 0x6a001c041001a 0xc1228001077a 0x14cc0008015020a))) (q (q (w 0xe0068047002e 0x14c43c280fb1129 0x13443c384670b9e 0x21a200ac2ef0692) (w 0x1eec02a81b50082 0x14bc33887770a66 0x3401f87930002 0x5e023838f0006)) (q (w 0x176401682630f15 0x7c58281d105b2 0x1e14297864f0ce2 0x400a8783002e) (w 0x1e243bb80470a66 0xc006803f0f26 0x1ddc03540158ac6 0xc3c98015001a)))) (q (q (q (w 0x134001c001007e 0x1c406c875c802b 0x1e5c3bd807919d2 0x429786710fa6) (w 0x11a4079849a802f 0x10341ac83eb0b76 0x1f3c3b684b90b9e 0xef43e9877b002e)) (q (w 0x1344122852d0d56 0x1f74021800d002a 0x1efc2b1803f0006 0x16c60b40158006) (w 0x14bc33882131166 0x1e5c29985910db2 0x400a87d90fba 0xe001800d007e))) (q (q (w 0x40dd8039102d 0x182006c5f10a66 0x40e8828502ea 0x3600685f70006) (w 0x196200ac29902d5 0x5e028852f05e6 0x6e0008213102e 0x7e001800d0bea)) (q (w 0x73a016c213002d 0x1e1c65687770a66 0x7c6b882130f02 0x129c4f5401f8002) (w 0x55457c81530722 0x85c03381d701ba 0x7c28e85f1037a 0x6c00140318006)))))))) (q (q (q (q (q (q (w 0x18f2018c0310037 0x191406085ff013a 0x66c0e1813b023a 0x1e40ab804b0db6) (w 0x5c08c80611012 0x305c10982850596 0x164436c856303a2 0x4297864f00ae)) (q (w 0x5e00d80310006 0xd743b5401b9602 0x1bfc3b186970aa6 0x32b400d8793182e) (w 0x1e343c087890eee 0x400b8213003e 0x6c6b887868037 0x15c1f34017802e))) (q (q (w 0x6ec32786d9016e 0x42f8852f0b22 0x1be42e086308037 0xfbc29e876b143a) (w 0x1ac428c8cd30d86 0x164430e81d1182e 0x1e6c40c880d102a 0x84c0168813101e)) (q (w 0x5c0008003001a 0x41fd85f50036 0x1e4c3b2890a801b 0x1e4400082130be2) (w 0x5c00687810f1e 0x149429385ca801b 0x7740078b16802f 0x40e8828500be)))) (q (q (q (w 0x210a001c003001a 0xd94547400d8bea 0x55c06b82370822 0x1dd403180750066) (w 0x183c050812b17aa 0x14bc327852d0d46 0x17d416a861d0dce 0x1254297864f00ae)) (q (w 0xc10981130242 0x8242d4400f8002 0x180c2a586470a9e 0x33c0248157065a) (w 0x1034149806300ea 0x4ac64d8bd50eea 0x1aac351860f0142 0x1b64297864f0a5a))) (q (q (w 0x15c2fa82d50b22 0x84c007852f0c9e 0x400180fd0242 0x364008400f8ac6) (w 0x1c08785f31956 0x5b40a840118006 0xcb411f81390aea 0x2cc024814f0192)) (q (w 0x84426a84050342 0x4401580d90bee 0xb5407e80a1021e 0x6e0018113001e) (w 0x126c1e484b30b69 0xa4c02483550306 0x43c0288835081a 0x1aac35186950c1e))))) (q (q (q (q (w 0x14bc32780570a5a 0x42c886d9002e 0x28430e81b108ce 0x217c65e881705aa) (w 0x3f4007801b0032 0xe4a007c5330006 0x3c003802b01b2 0x326a00bc0030226)) (q (w 0x342fa812b097e 0x48416a80650be2 0x17cc171400d8006 0x3c00b800d197a) (w 0x126a006c00305aa 0x13fc51e84650746 0x5e2fa8816801f 0x484611805117aa))) (q (q (w 0xc16a80fd0142 0x3400280c10002 0x6bc00a85f6801b 0x2f5410980630336) (w 0xf2200ac1211956 0xf6c40b801980a2 0x43c227846705d6 0x6841b98211080a)) (q (w 0x14b4351869509aa 0x269428a401b85aa 0x1c08783c907b6 0x6c081881706e6) (w 0x13540d0852d0d2a 0x5401585f50422 0x3400180110226 0x3c465e40158002)))) (q (q (q (w 0x2f54109807502ae 0x484297864f1ab2 0xc00685f50037 0xec001401f8002) (w 0x60c213849a805b 0x16bc0248355001e 0x103429686ab0d2a 0xcbc1ba8464801f)) (q (w 0x12843818183097a 0xa4c1be800f01fe 0x14cc42f8835081a 0x1aac35186950c1e) (w 0x14bc32780570a5a 0xb5430e86e703ca 0x6c00f85f3000e 0xc0068001002a))) (q (q (w 0x7c010801f102e 0xdcc4f8400f8002 0x4ac06c805105be 0xb5400380251956) (w 0x278c00c8c9e802b 0xbac07b83db0366 0x10641b98431086e 0x36410884d513e2)) (q (w 0x542968695005a 0x340018007021e 0x2f200ac001001e 0x119c14d80f10012) (w 0x9dc32f8cbd0122 0x940958d591936 0xb5429686a3021e 0x1a8c01b84808013)))))) (q (q (q (q (q (w 0x242fa82d50a5a 0xc006800f002a 0xc00a8009002e 0xd8a004c00f001a) (w 0x602006c0d90322 0x43c0b480c7004e 0x3e6ac8cab0d8e 0x147c00787790bed)) (q (w 0x24006838f0712 0xc65580110d8e 0x540118004802b 0x240018cab01b2) (w 0xc841a68136802b 0x6841c7851f0832 0xb42fa821109aa 0x540048003000e))) (q (q (w 0x36402f8004802b 0xc0038015005a 0x1c15040158012 0x49200bc0d90006) (w 0x1b5200cc0dd0296 0x10a406485d30ab2 0x16f42df822b025a 0x151a00dc5170b6e)) (q (w 0x53c00d80130b9a 0xcb430e86e7021e 0x4e16a840d0092 0x308c25080410481) (w 0x23200dc52d0d56 0x304009801f80b2 0x124233832d0036 0x2407e80a11412)))) (q (q (q (w 0x10346ac8cab0d8e 0xb5429686a31936 0x2401180150006 0x4e0018cbd0006) (w 0x103406284c10e05 0xb543b38ca30056 0x8600185f3002a 0x965ac83fd1305)) (q (w 0x4e40cd821300c5 0x1b9c28b85bd0456 0x25d405240278c3a 0x6c0608101004e) (w 0x942068049065a 0xb5407e80a10002 0xc00485f5002a 0x17c00440138026))) (q (q (w 0x4e0098003000e 0x304024832d0035 0x2407e80050142 0x5464d840d0026) (w 0x24011800305aa 0xa439840158006 0x1140f7895512be 0x2840608c230082)) (q (w 0x43c07e80050016 0x4009852f0cb6 0xc00485f505aa 0x1c02f80150042) (w 0x542004c0030012 0x8fc51f801902ee 0xdcc5378b4710ca 0x29c02089f1003a))))) (q (q (q (q (w 0xc16a8007021e 0x1e442a780d90002 0x1b6422289f50b16 0x1e3c34a88db0c9e) (w 0x14b429785910ec6 0xb5400887930eca 0x356465586c70f0e 0x400482130006)) (q (w 0x34c57b85ba8017 0x145c2de82370be2 0x1e1420687771402 0xb5430e86e70012) (w 0x13c07e81270006 0x1a54297864f014e 0x2c3b1854f0a5a 0x84c3c38cad0006))) (q (q (w 0x1e4400080090f02 0x1cc3c8400b8012 0x2e00480030016 0x3643c287f706dd) (w 0x1e16a80070182 0x86c08e813102a9 0x3c40ab86890f1e 0x243c6851d0536)) (q (w 0x1de40074011800a 0x3400b83890a3e 0x360018cab0d8e 0x1114283858b0465) (w 0x141430d400f8b56 0xdcc01a800f07b6 0x1e4c57b85c9093a 0x1e1c3c485630be2)))) (q (q (q (w 0x236c35586a30426 0x42c886d90a5a 0x343c2840d077a 0x7c00182d50012) (w 0x36001800d0d8e 0x2c00680090f21 0x1c0088cbc8017 0x32ac3c382d51612)) (q (w 0x2c00480031ab2 0x140404f87ae800f 0xbc3c28d0300a6 0x23d402e80c101b2) (w 0x32ac3bb80fd000a 0x1a8c1098787025e 0xb54000852d0d56 0x24005878d0006))) (q (w 0x1c0118007077a 0x48d710006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h60 h61 h67 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501339 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1179 u95 95) u119 119),Z2055,Z3323⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2257,Z3644⟩,⟨Z726,(R u32 Z1617 32),Z2448,Z3875⟩,⟨(R u18 Z983 18),Z1872,Z2753,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4117,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1214,(R u34 Z2119 34),Z3445⟩,⟨Z531,(R Z1441 u96 96),(R Z2302 u61 61),Z3719⟩,⟨(R u32 Z787 32),(R u98 Z1736 98),Z2541,Z3906⟩,⟨Z1032,(R u34 Z1912 34),(R u56 Z2872 56),Z3999⟩⟩,⟨⟨⟨Z300,(R Z4139 u60 60),Z300,Z300⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),(R u98 Z2163 98),Z3505⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2339,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1779 67),(R (R Z2620 u55 55) u59 59),Z3926⟩,⟨(R u18 Z1077 18),Z1962,(R u57 Z2971 57),Z4029⟩⟩,⟨⟨Z377,Z1341,(R Z2220 u123 123),Z3591⟩,⟨Z671,Z1532,Z2368,Z3832⟩,⟨(R Z941 u3 3),Z1824,(R Z2699 u120 120),Z3947⟩,⟨(R u82 Z1120 82),Z2016,(R (R Z3199 u61 61) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4103,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u32 Z1184 32),(R u57 Z2067 57),Z3331⟩,⟨Z497,(R u32 Z1399 32),Z2265,Z3661⟩,⟨Z748,(R (R u32 Z1628 32) u64 64),(R Z2458 u64 64),Z3883⟩,⟨(R u82 Z998 82),Z1880,Z2762,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2131 34),Z3460⟩,⟨(R u67 Z558 67),Z1452,(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨(R u32 Z794 32),(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z1043,(R u98 Z1932 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z4013 u60 60)⟩⟩,⟨⟨⟨Z310,Z4143,Z310,Z310⟩,(R u18 Z1299 18),Z2179,Z3525⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),Z2344,Z3799⟩,⟨(R u82 Z906 82),Z1789,(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R u18 Z1087 18),(R Z1982 u55 55),(R Z3016 u121 121),Z4036⟩⟩,⟨⟨Z395,Z1355,Z2224,Z3614⟩,⟨Z695,Z1536,(R u63 Z2385 63),Z3839⟩,⟨(R u67 Z951 67),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3952⟩,⟨Z1130,(R u56 Z2021 56),(R u128 Z3219 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4107,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u32 Z1190 32),(R u57 Z2080 57),Z3339⟩,⟨Z512,(R Z1418 u60 60),Z2270,Z3680⟩,⟨Z778,(R (R u32 Z1632 32) u64 64),(R u128 Z2475 128),Z3895⟩,⟨(R u82 Z1009 82),(R (R Z1900 u69 69) u97 97),Z2778,(R (R Z3979 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u57 Z1242 57),(R u98 Z2145 98),Z3467⟩,⟨Z597,Z1468,(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨Z814,Z1752,(R u98 (R u82 Z2587 82) 98),(R Z3916 u60 60)⟩,⟨Z1051,(R u98 Z1942 98),(R u57 Z2921 57),Z4020⟩⟩,⟨⟨⟨Z320,Z4151,Z320,Z320⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3553⟩,⟨Z634,(R u32 Z1503 32),Z2356,Z3806⟩,⟨(R u82 Z912 82),Z1799,(R u56 Z2653 56),Z3935⟩,⟨(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),Z3117,Z4041⟩⟩,⟨⟨Z401,(R Z1367 u59 59),Z2241,Z3619⟩,⟨Z716,(R u63 (R u32 Z1560 32) 63),(R u63 Z2394 63),Z3848⟩,⟨Z961,Z1850,Z2732,Z3956⟩,⟨(R Z1151 u55 55),Z2029,(R u128 (R u127 Z3291 127) 128),(R Z4063 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4113,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u32 Z1199 32),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3385⟩,⟨Z522,Z1429,Z2285,Z3697⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1669 1) 34),(R u57 Z2499 57),Z3900⟩,⟨Z1021,Z1905,(R Z2800 u120 120),Z3985⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,(R u57 Z1254 57),(R u98 Z2154 98),Z3493⟩,⟨Z614,(R Z1473 u61 61),Z2332,Z3763⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1769 u3 3),Z2610,Z3920⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1950 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4025⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4157,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u82 Z1325 82),Z2205,Z3575⟩,⟨Z654,(R u32 Z1513 32),Z2362,Z3826⟩,⟨Z922,(R u34 Z1810 34),Z2682,Z3941⟩,⟨(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),Z3195,Z4045⟩⟩,⟨⟨Z405,(R Z1388 u95 95),Z2253,Z3635⟩,⟨Z721,(R u63 Z1569 63),(R u63 Z2401 63),Z3866⟩,⟨(R u18 Z971 18),Z1860,(R (R Z2748 u119 119) u125 125),(R Z3963 u79 79)⟩,⟨Z1158,Z2042,Z3317,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4093,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1180 u95 95) u119 119),(R Z2063 u120 120),Z3325⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2258,Z3649⟩,⟨Z729,(R u32 Z1618 32),Z2450,Z3880⟩,⟨(R u18 Z984 18),Z1874,(R u56 Z2755 56),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4118,(R u67 Z175 67),(R u67 Z175 67)⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2122 34),Z3446⟩,⟨(R u67 Z546 67),(R Z1442 u96 96),Z2307,Z3722⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3907⟩,⟨Z1037,(R u34 Z1916 34),(R u56 Z2875 56),Z4002⟩⟩,⟨⟨⟨Z302,Z4140,Z302,Z302⟩,Z1288,Z2170,Z3517⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),Z2341,Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2623,Z3928⟩,⟨(R u18 Z1081 18),Z1965,(R u57 Z2972 57),(R Z4032 u60 60)⟩⟩,⟨⟨Z378,Z1343,(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨Z679,Z1533,Z2370,Z3833⟩,⟨Z948,(R u98 Z1826 98),Z2700,Z3949⟩,⟨(R u82 Z1121 82),(R u56 Z2017 56),(R (R Z3200 u61 61) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4104,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u56 Z1186 56),(R u57 Z2070 57),Z3333⟩,⟨Z498,(R u32 Z1400 32),Z2267,Z3663⟩,⟨Z749,(R (R u32 Z1629 32) u64 64),(R Z2459 u64 64),Z3884⟩,⟨(R u82 Z1000 82),Z1881,(R u56 Z2767 56),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4124,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1235,(R u34 Z2132 34),Z3462⟩,⟨(R (R Z561 u73 73) u79 79),Z1453,(R (R Z2325 u111 111) u125 125),Z3739⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z1044,(R u98 Z1936 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4015⟩⟩,⟨⟨⟨Z314,Z4144,Z314,Z314⟩,(R u18 Z1302 18),Z2185,Z3536⟩,⟨Z631,Z1500,Z2345,Z3800⟩,⟨(R u82 Z907 82),(R u67 Z1790 67),(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨(R u18 Z1088 18),(R Z1983 u55 55),(R u128 Z3114 128),Z4038⟩⟩,⟨⟨Z398,(R Z1363 u59 59),Z2228,Z3615⟩,⟨Z703,(R Z1548 u96 96),(R u63 Z2388 63),Z3840⟩,⟨Z952,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3953⟩,⟨Z1132,(R u56 Z2025 56),(R Z3228 u125 125),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4108,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u56 (R u32 Z1191 32) 56),Z2086,Z3341⟩,⟨Z513,Z1423,Z2275,Z3684⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1663 1) 34),(R u128 Z2481 128),Z3896⟩,⟨(R u82 Z1010 82),(R (R Z1901 u69 69) u97 97),Z2787,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,(R u98 Z2148 98),Z3488⟩,⟨Z606,(R Z1469 u61 61),Z2329,Z3758⟩,⟨Z818,Z1754,Z2594,Z3917⟩,⟨Z1053,(R u98 Z1943 98),(R u57 Z2922 57),Z4022⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4152,(R Z322 u3 3),(R Z322 u3 3)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3559⟩,⟨Z639,(R u32 Z1504 32),Z2357,Z3809⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R u56 Z2654 56),(R Z3938 u60 60)⟩,⟨(R u82 Z1107 82),(R Z2006 u111 111),(R Z3121 u123 123),Z4042⟩⟩,⟨⟨Z402,Z1369,(R Z2247 u60 60),Z3620⟩,⟨Z718,(R u63 (R u32 Z1562 32) 63),(R u63 Z2396 63),Z3849⟩,⟨(R u67 Z962 67),Z1852,Z2736,(R Z3959 u60 60)⟩,⟨(R Z1153 u55 55),(R u56 Z2031 56),(R u128 (R u127 Z3293 127) 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4114,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u56 (R u32 Z1200 32) 56),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3395⟩,⟨Z524,Z1430,(R Z2297 u61 61),Z3706⟩,⟨Z784,(R u34 Z1719 34),Z2511,Z3901⟩,⟨Z1023,(R u34 Z1906 34),(R Z2801 u120 120),Z3993⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,Z1256,(R u98 Z2157 98),Z3495⟩,⟨Z615,Z1481,Z2333,Z3764⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1770 u3 3),(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨(R (R Z1072 u69 69) u81 81),Z1955,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4026⟩⟩,⟨⟨⟨Z336,(R Z4160 u60 60),Z336,Z336⟩,(R u82 Z1328 82),Z2211,Z3579⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u32 Z1514 32),Z2363,Z3829⟩,⟨Z924,(R u34 Z1811 34),(R Z2694 u120 120),Z3943⟩,⟨(R u82 Z1114 82),Z2011,Z3196,(R Z4048 u60 60)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2254,Z3639⟩,⟨Z722,(R u63 Z1571 63),(R u63 Z2402 63),Z3868⟩,⟨(R u18 Z972 18),Z1866,(R (R Z2750 u119 119) u125 125),(R Z3964 u79 79)⟩,⟨Z1167,Z2044,Z3318,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z4099 u60 60),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1181 u95 95) u119 119),Z2064,Z3327⟩,⟨(R u1 Z426 1),Z1394,Z2259,Z3651⟩,⟨Z735,(R u32 Z1620 32),Z2453,Z3881⟩,⟨(R u18 Z985 18),Z1875,(R u56 Z2756 56),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4119,(R u67 Z176 67),(R u67 Z176 67)⟩,(R (R Z1232 u96 96) u120 120),(R u34 Z2125 34),Z3451⟩,⟨(R u67 Z547 67),(R Z1446 u96 96),Z2311,Z3726⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z1038,(R u34 Z1918 34),(R u56 Z2878 56),Z4005⟩⟩,⟨⟨⟨Z308,Z4141,Z308,Z308⟩,(R u18 Z1290 18),Z2172,Z3521⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),Z2342,Z3789⟩,⟨(R u18 Z890 18),(R u67 Z1781 67),Z2636,Z3929⟩,⟨(R u18 Z1082 18),Z1971,(R Z2991 u60 60),Z4033⟩⟩,⟨⟨Z379,Z1344,(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨Z692,Z1534,Z2374,Z3835⟩,⟨(R u67 Z949 67),(R u98 Z1827 98),Z2706,Z3950⟩,⟨Z1126,(R u56 Z2019 56),(R (R Z3201 u61 61) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4105,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u32 Z1187 32),(R u57 Z2076 57),Z3335⟩,⟨(R (R Z509 u66 66) u73 73),(R u32 Z1406 32),Z2268,Z3665⟩,⟨Z750,(R (R u32 Z1630 32) u64 64),(R Z2460 u64 64),Z3885⟩,⟨(R u82 Z1007 82),Z1886,(R u56 Z2768 56),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4125,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1236,(R u34 Z2134 34),Z3464⟩,⟨Z565,Z1455,(R (R Z2326 u111 111) u125 125),Z3745⟩,⟨(R u32 Z796 32),Z1746,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z1046,(R u98 Z1937 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4017⟩⟩,⟨⟨⟨Z315,(R Z4149 u60 60),Z315,Z315⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3540⟩,⟨Z632,(R u32 Z1501 32),Z2351,Z3801⟩,⟨(R u82 Z909 82),(R u67 Z1791 67),(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨(R u18 Z1089 18),(R Z1984 u55 55),(R u128 Z3115 128),Z4039⟩⟩,⟨⟨Z399,(R Z1364 u59 59),Z2230,Z3617⟩,⟨Z706,(R Z1552 u96 96),(R u63 Z2390 63),Z3842⟩,⟨(R u67 Z953 67),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3954⟩,⟨Z1135,Z2026,(R u63 Z3246 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4109,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u56 Z1192 56),Z2091,Z3351⟩,⟨Z518,Z1424,Z2276,Z3686⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),(R Z2483 u111 111),(R Z3897 u79 79)⟩,⟨(R u82 Z1011 82),(R (R Z1903 u69 69) u97 97),Z2788,Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4131 u60 60),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u57 Z1248 57),(R u98 Z2151 98),Z3489⟩,⟨Z612,(R Z1470 u61 61),Z2330,Z3759⟩,⟨Z821,Z1763,Z2597,Z3918⟩,⟨Z1058,(R u98 Z1944 98),(R u57 Z2932 57),Z4023⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4153,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u82 Z1322 82),Z2198,Z3560⟩,⟨Z640,Z1510,Z2359,Z3813⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1801 34),(R Z2671 u60 60),Z3939⟩,⟨(R u82 Z1108 82),(R (R Z2008 u111 111) u119 119),Z3177,Z4043⟩⟩,⟨⟨Z403,Z1370,Z2250,Z3632⟩,⟨Z719,(R u63 (R u32 Z1563 32) 63),(R u63 Z2398 63),Z3854⟩,⟨(R u67 Z963 67),Z1854,Z2745,Z3960⟩,⟨(R Z1154 u55 55),Z2039,(R u128 (R u127 Z3296 127) 128),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4115,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u56 (R u32 Z1202 32) 56),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3397⟩,⟨Z525,Z1436,(R Z2299 u61 61),Z3716⟩,⟨(R u32 Z785 32),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3902⟩,⟨Z1025,(R u34 Z1910 34),(R Z2802 u120 120),Z3995⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4135,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1262,(R u98 Z2158 98),Z3496⟩,⟨Z616,Z1490,Z2335,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨(R (R Z1074 u69 69) u81 81),Z1958,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4027⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4161,(R u67 Z345 67),(R u67 Z345 67)⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3582⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u32 Z1515 32),Z2364,Z3830⟩,⟨Z935,(R u34 Z1813 34),(R Z2695 u120 120),Z3944⟩,⟨(R u82 Z1115 82),Z2013,Z3197,Z4049⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2255,Z3641⟩,⟨Z723,(R u63 Z1572 63),Z2435,Z3873⟩,⟨(R u18 Z974 18),Z1867,(R Z2751 u125 125),(R Z3965 u79 79)⟩,⟨(R Z1176 u95 95),Z2046,Z3319,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4101,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1182,Z2065,Z3328⟩,⟨(R Z483 u2 2),(R u32 Z1395 32),Z2262,Z3654⟩,⟨Z747,(R u32 Z1623 32),(R Z2456 u64 64),Z3882⟩,⟨(R u82 Z997 82),Z1877,(R u56 Z2757 56),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z184,(R Z4122 u60 60),Z184,Z184⟩,(R (R Z1233 u96 96) u120 120),(R u34 Z2128 34),Z3456⟩,⟨Z548,Z1447,Z2320,Z3733⟩,⟨(R u32 Z793 32),(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z1039,(R u34 Z1922 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4007⟩⟩,⟨⟨⟨Z309,Z4142,Z309,Z309⟩,(R u18 Z1297 18),Z2174,Z3524⟩,⟨Z628,(R Z1498 u125 125),Z2343,Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1782 67),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨(R u18 Z1083 18),(R Z1979 u55 55),(R Z3015 u121 121),Z4034⟩⟩,⟨⟨Z392,Z1349,Z2223,Z3613⟩,⟨Z694,Z1535,Z2375,Z3837⟩,⟨Z950,(R u98 Z1828 98),Z2719,Z3951⟩,⟨Z1129,Z2020,(R u128 Z3218 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4106,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u56 Z1189 56),Z2077,Z3337⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1411 32),Z2269,Z3670⟩,⟨Z777,(R (R u32 Z1631 32) u64 64),(R u128 Z2473 128),Z3886⟩,⟨(R u82 Z1008 82),Z1892,(R u56 Z2769 56),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4126,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u57 Z1239 57),(R u34 Z2135 34),Z3465⟩,⟨Z575,Z1464,(R Z2327 u125 125),Z3749⟩,⟨(R u32 Z797 32),Z1751,(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z1048,(R u98 Z1938 98),(R u57 Z2920 57),Z4018⟩⟩,⟨⟨⟨Z316,(R Z4150 u60 60),Z316,Z316⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3543⟩,⟨Z633,(R u32 Z1502 32),Z2354,Z3803⟩,⟨(R u82 Z910 82),(R u67 Z1792 67),Z2647,Z3934⟩,⟨(R u18 Z1094 18),Z1985,(R u128 Z3116 128),Z4040⟩⟩,⟨⟨Z400,(R Z1366 u59 59),Z2236,Z3618⟩,⟨Z715,(R u63 (R u32 Z1557 32) 63),(R u63 Z2392 63),Z3847⟩,⟨(R u67 Z960 67),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3955⟩,⟨Z1141,(R u56 Z2028 56),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4112 u60 60),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2112 u73 73) u97 97),Z3384⟩,⟨Z519,Z1428,Z2283,Z3688⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),Z2488,Z3898⟩,⟨(R u82 Z1012 82),(R (R Z1904 u69 69) u97 97),Z2789,Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u57 Z1251 57),(R u98 Z2152 98),Z3491⟩,⟨Z613,(R Z1471 u61 61),Z2331,Z3762⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1768 u3 3),Z2598,(R Z3919 u79 79)⟩,⟨Z1064,(R u98 Z1948 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4024⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4156 u60 60),(R u67 Z332 67),(R u67 Z332 67)⟩,(R u82 Z1323 82),Z2200,Z3572⟩,⟨Z643,(R u32 Z1512 32),Z2361,Z3823⟩,⟨Z917,(R u34 Z1802 34),Z2681,(R Z3940 u79 79)⟩,⟨(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),Z3194,Z4044⟩⟩,⟨⟨Z404,Z1381,Z2252,Z3633⟩,⟨Z720,(R u63 Z1566 63),(R u63 Z2399 63),Z3861⟩,⟨Z970,Z1855,(R (R Z2747 u119 119) u125 125),(R Z3961 u79 79)⟩,⟨(R Z1155 u55 55),Z2041,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4116,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1211,Z2117,Z3412⟩,⟨Z528,Z1440,(R Z2300 u61 61),Z3718⟩,⟨Z786,(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3904⟩,⟨Z1027,(R u34 Z1911 34),(R Z2805 u120 120),Z3997⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4136,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R u98 Z2161 98),Z3498⟩,⟨Z617,(R Z1494 u95 95),Z2337,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨Z1076,Z1959,Z2965,Z4028⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),(R Z4167 u60 60),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u32 Z1516 32),Z2365,Z3831⟩,⟨(R Z940 u3 3),(R u34 Z1814 34),(R Z2696 u120 120),Z3945⟩,⟨(R u82 Z1119 82),(R u56 Z2014 56),(R (R Z3198 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z421 1),(R Z1391 u123 123),Z2256,Z3642⟩,⟨Z725,(R u63 Z1573 63),Z2446,Z3874⟩,⟨(R u18 Z981 18),Z1868,(R (R Z2752 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2052,Z3321,Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
