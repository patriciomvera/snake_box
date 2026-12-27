import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2518805 : Store4 := (node (node (node (node (node (lf 548875) (lf 98531217785703672605851654) (lf 208914457788476) (lf 15033213024)) (node (lf 1288081172622204942) (lf 62127843434573) (lf 3162439) (lf 1288081172622204942)) (node (lf 32438747488267) (lf 1794139) (lf 9664503824) (lf 32438747488267)) (node (lf 1396146674501828646) (lf 1612345848116068390) (lf 119858445107246) (lf 1396146674501828646))) (node (node (lf 25840603766799) (lf 15638012103) (lf 3514795) (lf 16644882534)) (node (lf 6509830173) (lf 132506252353743) (lf 3539291) (lf 6509830173)) (node (lf 7315365933) (lf 123709890978005) (lf 86871887822876) (lf 7315365933)) (node (lf 136901614297257) (lf 1925227) (lf 126456051843126) (lf 136901614297257))) (node (node (lf 7674638247921714299016) (lf 129206509478091) (lf 3326245) (lf 7674638247921714299016)) (node (lf 811043) (lf 14832836821) (lf 3457387) (lf 811043)) (node (lf 96218744414351) (lf 53332555800657) (lf 10603487262) (lf 96218744414351)) (node (lf 4094124061) (lf 7584194605) (lf 14362001475) (lf 4094124061))) (node (node (lf 1302685) (lf 1695823) (lf 3440955) (lf 1302685)) (node (lf 126455515512999) (lf 53332287348761) (lf 3383707) (lf 126455515512999)) (node (lf 132503030849681) (lf 15436906723) (lf 12214255651) (lf 132503030849681)) (node (lf 1441184869865881632) (lf 203417436438578) (lf 131955220676686) (lf 1441184869865881632)))) (node (node (node (lf 4764852231) (lf 127008023109831) (lf 1974497) (lf 131956428636256)) (node (lf 1318945) (lf 53331750412305) (lf 3359055) (lf 1318945)) (node (lf 90067113590792198824411146) (lf 1558297154224275530) (lf 16644177936) (lf 90067113590792198824411146)) (node (lf 1507511) (lf 127008828350631) (lf 126455514972206) (lf 1507511))) (node (node (lf 25840603750407) (lf 1663051) (lf 3277077) (lf 25840603750407)) (node (lf 88521357631641) (lf 8855446076609772716176) (lf 3490145) (lf 88521357631641)) (node (lf 15906218155) (lf 121510733389981) (lf 102265050841116) (lf 15906218155)) (node (lf 1116994424494424216) (lf 1630362445917470762) (lf 12482797626) (lf 1116994424494424216))) (node (node (lf 47830836387863) (lf 128657491853515) (lf 3326251) (lf 47830836387863)) (node (lf 1482925) (lf 48934106488855) (lf 3482023) (lf 1482925)) (node (lf 96218677297294) (lf 12986944728738600452128) (lf 10603749406) (lf 96218677297294)) (node (lf 499757) (lf 1080994217999302828) (lf 1876035) (lf 499757))) (node (node (lf 1794205) (lf 12322848423588720623630) (lf 3350935) (lf 1794205)) (node (lf 7046832169) (lf 119311441764505) (lf 3506559) (lf 7046832169)) (node (lf 3959873587) (lf 860261) (lf 14630469667) (lf 3959873587)) (node (lf 811075) (lf 958517) (lf 14362124374) (lf 811075)))) (node (node (node (lf 109962438312073) (lf 5436416071) (lf 3195139) (lf 15704342629)) (node (lf 2214846489) (lf 62128917192721) (lf 3244369) (lf 2214846489)) (node (lf 129205167055019) (lf 53332555817037) (lf 100065759117336) (lf 129205167055019)) (node (lf 1515577) (lf 127008761233574) (lf 102266795671606) (lf 1515577))) (node (node (lf 96217938927759) (lf 58829979639883) (lf 3359007) (lf 96217938927759)) (node (lf 123705863954585) (lf 6107619411) (lf 3342691) (lf 123705863954585)) (node (lf 1433647) (lf 6510338079) (lf 119857237147676) (lf 1433647)) (node (lf 1414163272303001642) (lf 129758144512170) (lf 123157785346106) (lf 1414163272303001642))) (node (node (lf 47832447049751) (lf 6241787981) (lf 3211569) (lf 47832447049751)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3449251) (lf 1368103)) (node (lf 7583703087) (lf 15101305049) (lf 123155906297886) (lf 7583703087)) (node (lf 4094107697) (lf 1657386792527921200) (lf 2031683) (lf 4094107697))) (node (node (lf 14698373279) (lf 114912858267791) (lf 3506497) (lf 14698373279)) (node (lf 15637749927) (lf 136903762043081) (lf 86871082516496) (lf 15637749927)) (node (lf 7852204085) (lf 1908965) (lf 15704342563) (lf 7852204085)) (node (lf 125358554317000) (lf 1121530463204868280) (lf 16644751446) (lf 125358554317000)))) (node (node (node (lf 112711552868493) (lf 7047094345) (lf 3350935) (lf 2031717)) (node (lf 6509830175) (lf 114912858316945) (lf 3211609) (lf 6509830175)) (node (lf 3288703019) (lf 6241869853) (lf 123155503644696) (lf 3288703019)) (node (lf 3825541145) (lf 13282128667113555558440) (lf 119858981978166) (lf 3825541145))) (node (node (lf 95668115996815) (lf 99739700883462732043010058) (lf 3178789) (lf 95668115996815)) (node (lf 1008894837687255184) (lf 6241853525) (lf 3309929) (lf 1008894837687255184)) (node (lf 1360113478899417102) (lf 6376054863) (lf 126454307012636) (lf 1360113478899417102)) (node (lf 12617998506) (lf 1941613) (lf 128655343566906) (lf 12617998506))) (node (node (lf 119309428007049) (lf 15906480331) (lf 3211577) (lf 119309428007049)) (node (lf 88859811120682653817520134) (lf 1761478) (lf 3391869) (lf 88859811120682653817520134)) (node (lf 91882494582086001678942224) (lf 1013430876934635680) (lf 128653464518686) (lf 91882494582086001678942224)) (node (lf 175925887434800) (lf 7852548147) (lf 13825253454) (lf 175925887434800))) (node (node (lf 1302559) (lf 114363102445710) (lf 3195205) (lf 1302559)) (node (lf 1400875) (lf 136903762026649) (lf 113259361976336) (lf 1400875)) (node (lf 1499191) (lf 57731273482311) (lf 102266258800686) (lf 1499191)) (node (lf 56630687948871) (lf 7315628093) (lf 126458467762266) (lf 56630687948871))))) (node (node (node (node (lf 1161964990027087878) (lf 118211393167559) (lf 3129438) (lf 15369764960)) (node (lf 10551960966121102950414) (lf 53331750412361) (lf 3211591) (lf 10551960966121102950414)) (node (lf 58827831894059) (lf 12765570287955625001034) (lf 126453501706256) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 1612345298024710182) (lf 123156980039726) (lf 1396146674501828630))) (node (node (lf 43432789811215) (lf 13490512009) (lf 3547567) (lf 131957099724906)) (node (lf 2214797329) (lf 123709085573265) (lf 3318163) (lf 2214797329)) (node (lf 7315234829) (lf 123709890977997) (lf 10469269532) (lf 7315234829)) (node (lf 136901614297241) (lf 59930565173323) (lf 128655075131446) (lf 136901614297241))) (node (node (lf 7674638256168252833928) (lf 129207314784459) (lf 3162407) (lf 7674638256168252833928)) (node (lf 10773348927599370633250) (lf 1761367) (lf 3285391) (lf 10773348927599370633250)) (node (lf 96768768688294) (lf 53332555735073) (lf 95668115193886) (lf 96768768688294)) (node (lf 499771) (lf 132507057873101) (lf 14630469699) (lf 499771))) (node (node (lf 12550660253) (lf 44535523139599) (lf 3473723) (lf 12550660253)) (node (lf 126456052383911) (lf 12691760790363645214744) (lf 3408255) (lf 126456052383911)) (node (lf 32439284441139) (lf 15705342179) (lf 12482723875) (lf 32439284441139)) (node (lf 581699) (lf 203416228479026) (lf 16644685902) (lf 581699)))) (node (node (node (lf 4764917767) (lf 117661570236615) (lf 16644964576) (lf 16644833376)) (node (lf 18144022470681) (lf 62127843434513) (lf 3457359) (lf 18144022470681)) (node (lf 90068884532266470469812234) (lf 14765744330) (lf 85772107743256) (lf 90068884532266470469812234)) (node (lf 12349530278) (lf 127558852821190) (lf 128654538260526) (lf 12349530278))) (node (node (lf 43432789794823) (lf 50033081294923) (lf 3375389) (lf 43432789794823)) (node (lf 88521357631633) (lf 50033618231379) (lf 3514795) (lf 88521357631633)) (node (lf 12685025453) (lf 6510338139) (lf 10469531676) (lf 12685025453)) (node (lf 1531963) (lf 1630362445917274154) (lf 113262180548666) (lf 1531963))) (node (node (lf 47832447000599) (lf 5436448843) (lf 3359023) (lf 47832447000599)) (node (lf 1876141) (lf 12617996333166656897094) (lf 3391859) (lf 1876141)) (node (lf 1450033) (lf 12986944728738332016672) (lf 113260301500446) (lf 1450033)) (node (lf 499741) (lf 1974385) (lf 15435874371) (lf 499741))) (node (node (lf 14698373277) (lf 12322848423588720590862) (lf 3375425) (lf 14698373277)) (node (lf 7046897705) (lf 123709622509769) (lf 3539327) (lf 7046897705)) (node (lf 3825639475) (lf 893029) (lf 15033172003) (lf 3825639475)) (node (lf 11953940565911115726914) (lf 16712016057) (lf 15369683030) (lf 11953940565911115726914)))) (node (node (node (lf 2885804043) (lf 5973286983) (lf 3227907) (lf 15705350250)) (node (lf 53328528793625) (lf 101553901283135817486237712) (lf 3342675) (lf 53328528793625)) (node (lf 102266259734699) (lf 6510321755) (lf 102264782405656) (lf 102266259734699)) (node (lf 3825655861) (lf 1908841) (lf 12214362166) (lf 3825655861))) (node (node (lf 113810124972175) (lf 50033081278475) (lf 3408159) (lf 113810124972175)) (node (lf 123705863954577) (lf 12470404365078758056002) (lf 3359079) (lf 123705863954577)) (node (lf 26941189349391) (lf 6376087639) (lf 123155772080156) (lf 26941189349391)) (node (lf 172627352576050) (lf 1062978719843958954) (lf 12483076154) (lf 172627352576050))) (node (node (lf 31337759301653) (lf 5436448781) (lf 3408183) (lf 31337759301653)) (node (lf 30239724216359) (lf 14497276102) (lf 3187075) (lf 30239724216359)) (node (lf 7583703085) (lf 15101272273) (lf 10604027934) (lf 7583703085)) (node (lf 4094107681) (lf 1657386792527724592) (lf 117661569302606) (lf 4094107681))) (node (node (lf 1794235) (lf 114363102478534) (lf 3522881) (lf 1794235)) (node (lf 12416589993) (lf 119311441666201) (lf 95667175669776) (lf 12416589993)) (node (lf 7852236853) (lf 1941733) (lf 16107044899) (lf 7852236853)) (node (lf 1630279) (lf 7852630109) (lf 123159932829786) (lf 1630279)))) (node (node (node (lf 112161730035853) (lf 7047159881) (lf 3416479) (lf 2031845)) (node (lf 2214830105) (lf 123709085573321) (lf 3359067) (lf 2214830105)) (node (lf 4094009387) (lf 6510321749) (lf 15369175064) (lf 4094009387)) (node (lf 11511025036863824265240) (lf 13282160193960214593576) (lf 123157516910646) (lf 11511025036863824265240))) (node (node (lf 113260302041231) (lf 99740291179273090748661770) (lf 3195173) (lf 113260302041231)) (node (lf 319523) (lf 7852466261) (lf 3342697) (lf 319523)) (node (lf 1360113478899384334) (lf 6376054815) (lf 128653330300956) (lf 1360113478899384334)) (node (lf 1548349) (lf 7584194667) (lf 131953878499386) (lf 1548349))) (node (node (lf 101165808427144) (lf 14832771277) (lf 3326265) (lf 101165808427144)) (node (lf 100617059377319) (lf 1777753) (lf 3416479) (lf 100617059377319)) (node (lf 97318524526737) (lf 1859683) (lf 131951999451166) (lf 97318524526737)) (node (lf 175925887434784) (lf 7852417075) (lf 15369617486) (lf 175925887434784))) (node (node (lf 18144022421519) (lf 113813011087502) (lf 3227973) (lf 18144022421519)) (node (lf 32438747504683) (lf 123709622395033) (lf 117657408552976) (lf 32438747504683)) (node (lf 31339772796967) (lf 57731273482279) (lf 11677491246) (lf 31339772796967)) (node (lf 47834057990151) (lf 208914994790492) (lf 128657491050586) (lf 47834057990151))))) (node (node (node (node (lf 1543626759) (lf 127007486189767) (lf 2040049) (lf 126458870415456)) (node (lf 1288081172555022350) (lf 62127843434569) (lf 3162443) (lf 1288081172555022350)) (node (lf 58827026554891) (lf 1558297154291458130) (lf 128652524994576) (lf 58827026554891)) (node (lf 1396146124410372118) (lf 128108608643271) (lf 11677769774) (lf 1396146124410372118))) (node (node (lf 25840603750411) (lf 14564335817) (lf 3383707) (lf 16644915306)) (node (lf 6509830169) (lf 132505178595473) (lf 3375457) (lf 6509830169)) (node (lf 11879686315) (lf 123709890977949) (lf 95667980976156) (lf 11879686315)) (node (lf 136901614280857) (lf 58830516477995) (lf 131953610063926) (lf 136901614280857))) (node (node (lf 1243039680132481045) (lf 129207314800843) (lf 3162411) (lf 1243039680132481045)) (node (lf 1417385) (lf 48934106587207) (lf 3375473) (lf 1417385)) (node (lf 96768768688270) (lf 12986944728738600517712) (lf 100066161770526) (lf 96768768688270)) (node (lf 4094124061) (lf 130307900154029) (lf 15033172035) (lf 4094124061))) (node (node (lf 14698143901) (lf 43435743043599) (lf 3506491) (lf 14698143901)) (node (lf 3825541159) (lf 123709622509781) (lf 3441023) (lf 3825541159)) (node (lf 3691421747) (lf 1876069) (lf 13825064995) (lf 3691421747)) (node (lf 614467) (lf 2007157) (lf 119861129461846) (lf 614467)))) (node (node (node (lf 4765048839) (lf 126457663258823) (lf 3162371) (lf 15435874405)) (node (lf 2214846493) (lf 62128917192781) (lf 3490127) (lf 2214846493)) (node (lf 102816082665643) (lf 1810525) (lf 86871619387416) (lf 102816082665643)) (node (lf 12349530278) (lf 127558852821158) (lf 131953073193006) (lf 12349530278))) (node (node (lf 43433863667727) (lf 58829174317131) (lf 3490077) (lf 43433863667727)) (node (lf 123705863954589) (lf 5839167571) (lf 3539297) (lf 123705863954589)) (node (lf 15906250925) (lf 6510338135) (lf 113260167282716) (lf 15906250925)) (node (lf 33539064487979) (lf 1630361895557480490) (lf 117660227125306) (lf 33539064487979))) (node (node (lf 30238650327047) (lf 6241755211) (lf 3457327) (lf 30238650327047)) (node (lf 1876149) (lf 12617996333166656897046) (lf 3424627) (lf 1876149)) (node (lf 3288719405) (lf 12986944727638820388896) (lf 117658348077086) (lf 3288719405)) (node (lf 103916399599773) (lf 62129722499121) (lf 15704342595) (lf 103916399599773))) (node (node (lf 1532063) (lf 12322848423038629232654) (lf 3408193) (lf 1532063)) (node (lf 11879653543) (lf 136904298930391) (lf 83572547584016) (lf 11879653543)) (node (lf 4094107701) (lf 958565) (lf 1876003) (lf 4094107701)) (node (lf 1679561) (lf 16711884985) (lf 128657222615126) (lf 1679561)))) (node (node (node (lf 5033287691) (lf 7047028807) (lf 3293443) (lf 16107044965)) (node (lf 2214846481) (lf 123709085573325) (lf 3424599) (lf 2214846481)) (node (lf 128655344107691) (lf 53332555816989) (lf 10201096216) (lf 128655344107691)) (node (lf 3825655849) (lf 62129454243913) (lf 113261912113206) (lf 3825655849))) (node (node (lf 113811198713999) (lf 58829174300683) (lf 3490079) (lf 113811198713999)) (node (lf 88521223381137) (lf 1744981) (lf 3424615) (lf 88521223381137)) (node (lf 25841409253391) (lf 6376087631) (lf 10469810204) (lf 25841409253391)) (node (lf 172627352576042) (lf 129758144315562) (lf 15369453626) (lf 172627352576042))) (node (node (lf 48932092846101) (lf 7315628109) (lf 3424567) (lf 48932092846101)) (node (lf 30239724199943) (lf 1769687) (lf 3219847) (lf 30239724199943)) (node (lf 7583703081) (lf 15101272225) (lf 15369224222) (lf 7583703081)) (node (lf 4094042145) (lf 1657386792259289136) (lf 119860592590926) (lf 4094042145))) (node (node (lf 10478164998020239958036) (lf 936862535504150670) (lf 3547567) (lf 10478164998020239958036)) (node (lf 12416524425) (lf 136903762043033) (lf 100065222246416) (lf 12416524425)) (node (lf 7852171285) (lf 2007269) (lf 2031651) (lf 7852171285)) (node (lf 47834058006599) (lf 7852630077) (lf 14630559834) (lf 47834058006599)))) (node (node (node (lf 1171471) (lf 14027399367) (lf 3449251) (lf 128658296356966)) (node (lf 2214830097) (lf 132505178595529) (lf 3391835) (lf 2214830097)) (node (lf 7315234859) (lf 6510321741) (lf 131951596797976) (lf 7315234859)) (node (lf 101717107974297) (lf 136904835915977) (lf 12214640694) (lf 101717107974297))) (node (node (lf 113261375783055) (lf 99740291233316286277107722) (lf 3260709) (lf 113261375783055)) (node (lf 352291) (lf 5973385237) (lf 3359083) (lf 352291)) (node (lf 1360112928808026126) (lf 6375989279) (lf 131951865233436) (lf 1360112928808026126)) (node (lf 4094124085) (lf 62129722712109) (lf 16644522042) (lf 4094124085))) (node (node (lf 118759605141657) (lf 15906513101) (lf 3359035) (lf 118759605141657)) (node (lf 127005875314855) (lf 53332287348821) (lf 3539325) (lf 127005875314855)) (node (lf 132503030849709) (lf 7181492323) (lf 16644292638) (lf 132503030849709)) (node (lf 175925887369248) (lf 203417436569682) (lf 126457662455886) (lf 175925887369248))) (node (node (lf 1288047087694561294) (lf 1712209) (lf 3293509) (lf 1288047087694561294)) (node (lf 58827026571307) (lf 136903761928345) (lf 119856431841296) (lf 58827026571307)) (node (lf 31339772796951) (lf 1612345848116297798) (lf 113261375242286) (lf 31339772796951)) (node (lf 56630151012359) (lf 208914994790460) (lf 131956025983066) (lf 56630151012359))))) (node (node (node (node (lf 2617368583) (lf 127008023060679) (lf 2040033) (lf 128657893703776)) (node (lf 10738720910) (lf 62128917192783) (lf 3342667) (lf 10738720910)) (node (lf 58827831861259) (lf 1558297154291458122) (lf 131951059927056) (lf 58827831861259)) (node (lf 12349530278) (lf 128108608413863) (lf 15369355310) (lf 12349530278))) (node (node (lf 43432789794827) (lf 15638143177) (lf 3244303) (lf 16644964464)) (node (lf 6509830161) (lf 132506252353741) (lf 3408225) (lf 6509830161)) (node (lf 12684992683) (lf 121510733455517) (lf 100066027552796) (lf 12684992683)) (node (lf 136901614182553) (lf 1630362445917470794) (lf 16644489270) (lf 136901614182553))) (node (node (lf 30238650343447) (lf 119860593524939) (lf 3309867) (lf 30238650343447)) (node (lf 1876137) (lf 48934106587159) (lf 3457393) (lf 1876137)) (node (lf 96768768655502) (lf 12986944728738600517664) (lf 102265185058846) (lf 96768768655502)) (node (lf 499765) (lf 1067481769849749676) (lf 827459) (lf 499765))) (node (node (lf 1532061) (lf 12322848423588720623686) (lf 3522875) (lf 1532061)) (node (lf 3825606697) (lf 136903762043093) (lf 3473791) (lf 3825606697)) (node (lf 3959857203) (lf 827491) (lf 14362001443) (lf 3959857203)) (node (lf 680003) (lf 958549) (lf 123159664394326) (lf 680003)))) (node (node (node (lf 110511187435657) (lf 126458200129735) (lf 3187075) (lf 15436914790)) (node (lf 53328528793629) (lf 62128917192777) (lf 3539279) (lf 53328528793629)) (node (lf 129204361732267) (lf 53332555817045) (lf 95667712540696) (lf 129204361732267)) (node (lf 1499302) (lf 127558852591782) (lf 16644423726) (lf 1499302))) (node (node (lf 81605370723237347941498886) (lf 58829979623499) (lf 3522845) (lf 81605370723237347941498886)) (node (lf 88521357598865) (lf 6107603027) (lf 3162467) (lf 88521357598865)) (node (lf 15906349229) (lf 6510338127) (lf 117658213859356) (lf 15906349229)) (node (lf 1414163272303001642) (lf 129758144512202) (lf 119859250413626) (lf 1414163272303001642))) (node (node (lf 47830836371463) (lf 7315497035) (lf 3522863) (lf 47830836371463)) (node (lf 125356406571176) (lf 12617996333166656798742) (lf 3252619) (lf 125356406571176)) (node (lf 3288719377) (lf 123709890961617) (lf 119857371365406) (lf 3288719377)) (node (lf 103915929829532) (lf 1657386792527921232) (lf 16107044931) (lf 103915929829532))) (node (node (lf 1794207) (lf 114912858300615) (lf 3473729) (lf 1794207)) (node (lf 12416524455) (lf 123709622509721) (lf 85771570872336) (lf 12416524455)) (node (lf 3825639445) (lf 1876195) (lf 15435874339) (lf 3825639445)) (node (lf 1745101) (lf 136904835801273) (lf 131955757547606) (lf 1745101)))) (node (node (node (lf 5033517067) (lf 5973352521) (lf 3326211) (lf 16108003440)) (node (lf 53328528793617) (lf 132505178595533) (lf 3490135) (lf 53328528793617)) (node (lf 1417261) (lf 6241869909) (lf 119856968712216) (lf 1417261)) (node (lf 3825655833) (lf 62129454243881) (lf 117659958689846) (lf 3825655833))) (node (node (lf 113811198828687) (lf 58829979607051) (lf 3522847) (lf 113811198828687)) (node (lf 123705863905425) (lf 5973385299) (lf 3457383) (lf 123705863905425)) (node (lf 1360113478899417126) (lf 6376087583) (lf 15369207836) (lf 1360113478899417126)) (node (lf 172627285393450) (lf 129207784521898) (lf 126456320278586) (lf 172627285393450))) (node (node (lf 119309428072601) (lf 14027432139) (lf 3522871) (lf 119309428072601)) (node (lf 56628540203047) (lf 14497276102) (lf 3375485) (lf 56628540203047)) (node (lf 7583703057) (lf 15101206689) (lf 126454441230366) (lf 7583703057)) (node (lf 3825606689) (lf 1085497268139327664) (lf 123159127523406) (lf 3825606689))) (node (node (lf 10478164998020239958028) (lf 114363102478478) (lf 3178821) (lf 10478164998020239958028)) (node (lf 15637881001) (lf 123709622493337) (lf 102264245534736) (lf 15637881001)) (node (lf 12685090997) (lf 1892455) (lf 100067235512366) (lf 12685090997)) (node (lf 56630687899719) (lf 7852499005) (lf 15369715802) (lf 56630687899719)))) (node (node (node (lf 17043571204107) (lf 14564270279) (lf 3482023) (lf 131956831289446)) (node (lf 53328528777233) (lf 114912858284177) (lf 3490139) (lf 53328528777233)) (node (lf 3288702989) (lf 6510321693) (lf 16644243480) (lf 3288702989)) (node (lf 136901614297269) (lf 9150666052578913616040) (lf 15369420854) (lf 136901614297269))) (node (node (lf 1187857) (lf 120410416455883) (lf 3309861) (lf 1187857)) (node (lf 417827) (lf 7852433429) (lf 3391851) (lf 417827)) (node (lf 97318524510375) (lf 1843297) (lf 16644276252) (lf 97318524510375)) (node (lf 4094124077) (lf 7584194637) (lf 13825065027) (lf 4094124077))) (node (node (lf 118759605084296) (lf 15906611405) (lf 3391803) (lf 118759605084296)) (node (lf 127005875364007) (lf 53332287348809) (lf 3359103) (lf 127005875364007)) (node (lf 97318524493969) (lf 106993846205060452603936802) (lf 11677319203) (lf 97318524493969)) (node (lf 175925618933792) (lf 203417436569650) (lf 128656685744206) (lf 175925618933792))) (node (node (lf 1288081172622204950) (lf 53331750412365) (lf 3342661) (lf 1288081172622204950)) (node (lf 58827831877675) (lf 9150593986187708924056) (lf 123154966773776) (lf 58827831877675)) (node (lf 31339772698647) (lf 1612345848116297766) (lf 117659421818926) (lf 31339772698647)) (node (lf 98530627489893313900199942) (lf 208914994659388) (lf 16644784218) (lf 98530627489893313900199942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18a6143832f04cd 0x9da315c22503e1 0x12ca316c27b043a 0x138421844b389c2) (w 0x11aa317c46b0863 0x18bc0ee463189c2 0x18ce14c82768c5f 0x108c2394635806a)) (q (w 0x7c231bc1df08e7 0x138422542f385e6 0x264198834a8897 0x18ee21884a48c73) (w 0x109621284df0805 0x18f625284e109bd 0x19061a5863f8806 0x12da22ec4e108b9))) (q (q (w 0x190e1c184b7883e 0x622322c2450615 0x3c41cf46478322 0x192e27084c48c93) (w 0xa7c0f8464d89be 0x108c21b429f8532 0x194608881488c9f 0x77a329c0d7026d)) (q (w 0x13a4201465582a2 0x100c21184ea8caf 0x70429e4437886e 0xe0c068818e8cb3) (w 0xcac19685e48cb7 0x179c19985f28cbb 0xcc42a7465d8cba 0xcdc2a8465f8656)))) (q (q (q (w 0x13fa330c65f0be6 0x21a331c099012a 0x70c0ec46658166 0x87411282d68ccf) (w 0x24c0238082844b 0x19ae22e846a8cd3 0x19b620f844d0275 0x129a337c0df0719)) (q (w 0x1652338c4d909b6 0x12a2339c577006e 0x19d623884a98956 0x1232245c4c90915) (w 0x107422a448d8956 0x115631d8348883b 0x126a31dc3330a9d 0x136c22f449b89c2))) (q (q (w 0x10f233bc43308bf 0x11406184290986 0x7ac20c847e808b 0xa6c0f844298882) (w 0x130e1048272887b 0x100a21ec3230879 0xba417944e589ca 0x160401b85d485d3)) (q (w 0x19e620f844c85e7 0x160a336c66d08dd 0x174a33dc5d7006e 0x153233ec54b0676) (w 0x19f633e833d0672 0x139a24ac4d10929 0x1136201844d0992 0x108c227467f8276))))) (q (q (q (q (w 0x1a0606f818e889f 0x10d2341c4db09b1 0x135421d44218842 0x51221ac0c308b2) (w 0x17ac0674459806e 0x1a1e23b81ea8d0b 0x106606184190881 0x11060f5816f08fe)) (q (w 0xf8620d84cb07c1 0x154220dc10d0371 0xd22344c33b065a 0x19d40ee468b8c7e) (w 0x6cc22f84528d1b 0x19c41a64453830a 0x1a3e0b481b28ce3 0x1272348c4070a3d))) (q (q (w 0x80c13c449d89b6 0x150c19d857e8d27 0x155419d85ea8d2b 0x18ee31d854c8bd7) (w 0x18ec19d83370bc9 0x1a5e06f81488c77 0x100c0ee863109bd 0x1492318c1cb09bf)) (q (w 0xcdc2ff46998396 0xcf42f1469b8aba 0xcec2f8469d8aba 0x10d40cd469f8aba) (w 0xcc42a644358c32 0x155a344c6890bce 0x1562350c6050662 0xd7430346a386ba)))) (q (q (q (w 0x1a9e35183310d4b 0x1aa62aa83310c05 0x20a274c4ab09d1 0x107c2634437886e) (w 0x14cc18c85f28d57 0x49c09783b48d5b 0x12f627084bc8d5f 0x13860e281030369)) (q (w 0x1ac60a7866d03bd 0x922266c4d10999 0x1ac427e46b384ae 0x1754179803301ae) (w 0xbce00e832f0656 0x135a358c0d70d61 0xf1a25ec3a7097a 0xcd42f943c786e6))) (q (q (w 0x134c20646b58bae 0x30c00184390d6f 0x1aee07e81050d73 0x16ac2a3803309ed) (w 0x132e26d84ca8d7b 0xa35fc0d10705 0x83a206c40f081a 0x87613d8277043a)) (q (w 0x147a207c1250229 0x19ac0da46c1832e 0x166c19785948cd7 0xcac19785d48d87) (w 0xa740f846b58d6a 0x108e2118466853b 0xd82233c0d70705 0x192c244436186de)))))) (q (q (q (q (q (w 0x107e20f846e8913 0x11be19783310a95 0x11bc2eb833d0aa1 0x192e330824508df) (w 0x131a362c1110289 0xcc428c441f883e 0xcc42a244c78a1a 0x5a41f146c78b36)) (q (w 0x160c19885428d93 0x181c19885588d97 0x130626484c08d9b 0x4ac0a244c988c6) (w 0x3b40a24127824e 0xeac26481b481db 0x12fe26d84be8257 0x13260da84c90751))) (q (q (w 0x16c20d8c4230361 0x1bc03685af0656 0x181419585f88d9f 0x121626984848da3) (w 0x8e60f5823908ee 0x10f2369c06f0bfd 0xeec200443d8642 0x80c17281f08dab)) (q (w 0x83236bc2d905aa 0x83616c82d5043e 0xf4a36cc20305ad 0x134425a46db8776) (w 0x3840778188896b 0x1b7619181f089a3 0x89416a82c103e1 0xdc13b422584b6)))) (q (q (q (w 0x1b8610182728dbf 0xb9617282eb03e1 0x21a36ec3210db9 0x12f4200427184e2) (w 0x1b8e26083aa897b 0x63a372c03704f5 0x1adc23b44d189a2 0x1ae223bc1eb0006)) (q (w 0xcd42ff416382c6 0x40c26446b78bc6 0x1b9e21480c28993 0xd2a346c68d068d) (w 0x91413946e98522 0x1bb601084f48dd7 0xd1a1c4c38906c1 0x1274271463f8c7e))) (q (q (w 0xc4c20183030ddf 0x8cc23b46f18656 0x72c0ed46f38456 0x1bde15885968deb) (w 0x4237cc3bb074d 0x11da008c0f50446 0xbdc0f840f58556 0x8c418342ab85f6)) (q (w 0x1bee055808685ef 0xc1a37ec20905b1 0x3b40a446ff8626 0x1c06271840281db) (w 0x8ec20b8469090d 0x2bc043423b8006 0xe5c0aa83d08e07 0x11f4251843f0186))))) (q (q (q (q (w 0xaec0b981c903d6 0x131426b83fb0802 0xcfc03786ca8e0b 0x71c1f483fc8e0f) (w 0xe5414783ce8e13 0xf4407581de872b 0x1c2e262846b02aa 0x1c1e19587070b01)) (q (w 0xd1c06182bb0851 0x16142af857b0e16 0xfec147828d094a 0x1a62214c70709ae) (w 0x1b2c200858100ca 0x100234cc33f0656 0x1a641a48429038e 0xf3a214c4d7094a))) (q (q (w 0x13a424b4699850e 0xc7c31f44e98806 0x1c2e189863e8e0f 0x136626c84db09c5) (w 0x7aa26dc3fb0806 0x135c1fe447f88fe 0x125e255849689c7 0x136620184d90801)) (q (w 0x6dc386c42309d5 0x11d422b41b78806 0x100c0c184eb08af 0x1c3e0e281b28307) (w 0x1c4627980330a85 0xf4a389c20f04e5 0x14403f4715850e 0x193632684028e2f)))) (q (q (q (w 0xe4223dc47b03d5 0x7aa324c38b0c92 0xcdc201447d88fa 0x1c6e04783468e33) (w 0x1c4604c80a70e21 0x2842a180610a49 0x12ac24f471d8132 0x1c363868402893f)) (q (w 0x6ca38fc247075d 0x18f41a4470d8e1a 0xc1231ec3130e32 0x99a377c4030dde) (w 0x7e4314471983f2 0x1c8e10482d28e43 0xe7a392c19703bd 0xdcc1e4439f86e2))) (q (q (w 0x8f60f2823c8793 0xe62085c0bd0215 0xda41cd439986d2 0xace0f382b28737) (w 0x362084c0bd0211 0x78c10040d98176 0x7fe0f181fe8403 0x19a21afc0c106bd)) (q (w 0xcdc03f46698662 0x1bfe19586fe8e4f 0x8ea21ac5750869 0xbcc32f423b83ca) (w 0x197e05e86ba85e7 0x1c2a35dc1e50de5 0x79c07a46f38656 0x18f6198863c81eb))))))) (q (q (q (q (q (q (w 0xa20ac4150005 0x10440014417882e 0xe20980028823 0x30a209c4390185) (w 0x10fc06144398876 0x7ae23c81ea8187 0x100a21dc4eb0805 0x12ac216440389ce)) (q (w 0x10be23a842e885b 0x120221fc4d3095d 0x134c221447589a6 0x111626984448887) (w 0x10e2208c4d50821 0x13540f5443989aa 0xe267800283d7 0x105223cc4cf08f5))) (q (q (w 0x128c23e44158946 0x1126234844888f7 0x105a22dc46908b5 0x7a41af441788d2) (w 0xdbc1b1435f86ce 0x11a619d871686c7 0xc2223ec1f304e5 0x1c62240c701093a)) (q (w 0x7040ed44a38462 0x12be212846a8957 0xf4a267c64d07a5 0x8fc389441f883e) (w 0x1be4260840289a7 0x105a26ac58b0b1a 0x72420c44e7809e 0x7ec0fa847689d7)))) (q (q (q (w 0x107e20f81dc8e17 0x162c2c683bb09b1 0x133e1dd84ce89b3 0x1c5e32b842100fd) (w 0x76a38cc47303b5 0x11cc0f04729895e 0xf6c18241e189ba 0xb5a395c3ff0e1e)) (q (w 0x4a41e4427184e2 0x1cbe1d783b70e5b 0x1aea025c04b0599 0x12e20fac1fb03ea) (w 0xefc37341fb88f6 0x19341e747318782 0x1cce1dd83ce8c9b 0x99c39ac2290615))) (q (q (w 0x1cba39bc657091a 0x70c26f4739848a 0x1cae18c872a8e77 0xb6239ec4070b1d) (w 0x284346473f83e6 0x1d0605281da8d1b 0x99a3a1c3bb07f5 0x105a128c251049a)) (q (w 0x9ac1338015000a 0xace15983dc8e8b 0xf0e1e18243075d 0x9ac13380150479) (w 0x1d1e20c84ba847b 0x8861c882210719 0x1c6a346c1c10d19 0x1c42928543063e))))) (q (q (q (q (w 0x115403f471b80d6 0x1d2623581de88ab 0xb5a3a5c1f90595 0x10142c74207840e) (w 0x1d36032852485af 0x195c2548349063e 0x1d3e16b858d050e 0x7c23a8c0a10e99)) (q (w 0x150a193c329064e 0x97c39643298ea2 0x1a1a396c3af076e 0xe623a8c23d090a) (w 0x86c18d831d03f6 0xf4c1a4834b01d2 0x195c35584a9079e 0x12241e941fb8806))) (q (q (w 0x150c3a785808913 0x10142c6474f8b06 0x1604194874e8ea7 0xb9c0f843298b06) (w 0x7e439b474f85e2 0x7cc1694737850e 0x143c049834a8eab 0x44a049c2f505b6)) (q (w 0x143e1d783b7078a 0xd7c11e82c507b9 0xfcc343843f090a 0x18e41a482dd05be) (w 0x133424584a9077e 0x1394201865703f6 0xe2a162c099050e 0xb542bf43bf873a)))) (q (q (q (w 0x1d3c121830a887f 0x1634162857f087e 0x15ec2c28587080a 0x16041d083290b06) (w 0xd12162c58f06ee 0x7c221fc31b05ba 0x1d4a17ec2fd05f2 0x12162c0858f0e6e)) (q (w 0x161e114875504cd 0x11fc1cb81530831 0xe5438483cf07a6 0x18e62af857b0b0a) (w 0x18e41dc8587075d 0x2641a4831b063a 0x1aac24587010d06 0xa1c32b84a90806))) (q (q (w 0x24c2c784050b1a 0x15fc202858d050e 0xca42c1858f090a 0x162432b84a906c2) (w 0x96c3154093858a 0x2641a4425b8582 0x163414386570952 0x24c186858305ae)) (q (w 0x2640fd40938652 0x7ee1bb857b0b0a 0x7ea162c1c303b5 0x10142c682870776) (w 0x70c0ee44858b1e 0x1216242858a8b0f 0x4241f4816707bd 0x157c2c284490832)))))) (q (q (q (q (q (w 0xc6c1f383fa8c57 0x4641cb862b08fe 0xe541d483cf07a6 0xa1c1dd8235045a) (w 0x15ec2c2858d09aa 0x109426b84c506ba 0x1c0425f84e5099a 0x12142c484050b16)) (q (w 0x24c19485830b1e 0x6e00d80408127 0x121a020c3cd0801 0x8f4013802b082e) (w 0x422116c1f904d6 0xf72194c413088a 0x24a1fdc4e5099a 0x1bba049c58f080e))) (q (q (w 0x1c7434544858562 0x163c202858d050e 0x24e2c180930626 0x24a315c361075d) (w 0xd6c1d840938e7a 0x1c2615786ba8c73 0x13a627482b10e95 0x1cde12f82590615)) (q (w 0x1492399c2870e65 0x1caa3a5c0a100d6 0x1cb4185472b838a 0x1d5e104838a8ea7) (w 0x8e23a6c74d0a85 0x8fc1854239802e 0xb6c38e86f28eb3 0x1d7612081f08eb7)))) (q (q (q (w 0x150a242c4850afd 0x2643a6475f80ca 0x1d6c2c0863f0142 0x44a3a6c58305b6) (w 0x10e422841138252 0xb84025412982b2 0xebc11483068097 0x1c141dc83bb0b16)) (q (w 0x12941a4828f051a 0x1c043798425093a 0x1c74391858906c2 0x15f42af857b0b0a) (w 0x16343a685830126 0x13ca0acc581080a 0x29c29285430df6 0x10e638880a10132))) (q (q (w 0x11461f2819107e1 0x5662c081590909 0x150a242c27d0d15 0xa4427980330102) (w 0x109432784a50692 0x15f413b801d0876 0x9143a944f38126 0x91421c84f28a87)) (q (w 0x10142c680930afa 0x15e43a5842889e7 0xeec21281c30392 0x10a62c6858b09b2) (w 0x10a421c848509e5 0x24c2be840502b2 0x2c10041598b06 0x1912005c2cd0596))))) (q (q (q (q (w 0x9bc18542cd8582 0x12160f584828853 0x10620acc1590b1d 0x20a26cc15302aa) (w 0x8a413b44f380a2 0x80600482008e0b 0x18ca388c01d04ed 0x90413946338482)) (q (w 0xa5e14b829c8e3b 0x1c9a14ec6370959 0xe5411c463780a2 0x135425f86ab0752) (w 0x16141ae87010806 0x16341dd80930af6 0x80421b42398b16 0x8062728495059e))) (q (q (w 0x41c1d580150101 0x11d42738200820f 0xd04147847f0d0e 0x1912100c31d0636) (w 0x5641898581061a 0x1356049857d0b06 0x135411c86fd0b11 0xc7418d80930afa)) (q (w 0x13562c181590626 0x804083871b0af1 0x157c2bd85850696 0x160c0ac83130b02) (w 0x109425283bb0126 0x1c0425f86570842 0x41c1a081fa820f 0x162c11c83bb0b12)))) (q (q (q (w 0x163426a857f0c8a 0xc6c18680930afa 0x5641898581063a 0x14943af82d70b06) (w 0x5641898581063e 0x89c32441078b06 0x8141df41598716 0x80612e81f083f7)) (q (w 0x15f42c18439020d 0xac416540938126 0x24e39e8092820f 0x21a113c4230369) (w 0x111408542398066 0x5bc02242d78826 0x39c08f8055057a 0x76c0ee807700ea))) (q (q (w 0x7042568473085e 0xc1416a86f6808b 0x110202ac2db0936 0x39c08f8253057a) (w 0x77408fc07700ea 0x154235842b03b6 0x85c2ce85610b26 0x149c030854480ab)) (q (w 0x10ea0b7c0a10132 0x101c2d342bd8672 0xefe0e084de8717 0x18403685270b22) (w 0xe2c2cd832d02de 0x127c395442b829e 0x109432b842309ae 0x16642c883390876)))))))) (q (q (q (q (q (q (q (w 0x184037806d0a4e 0x10e620285a6885f 0x13d4019842f0b29 0xe2c2cd442b8856) (w 0x7740e58526885f 0x5bc15e847300c2 0x101c2d2859b02ae 0x13d433985a7080a)) (q (w 0xaf621585770062 0x1bcc215c06f0b31 0x27c03085268883 0x10ae195842a89ab) (w 0x149a220c4d50881 0x1b0c0b780610e0e 0xcfc22084f50066 0x135616d82d48883))) (q (q (w 0x10bc15e85970882 0x11061898348857b 0x15dc0da80f90289 0x10142d2815109cf) (w 0x7040a584230b4e 0x21c05585270b22 0xd22292c4f5057a 0xc7c200455f863e)) (q (w 0x166c20285a5079a 0x149c2c881c10cca 0x13d415e80870156 0x157c2d3852509ba) (w 0xcac0368525095a 0x166c044806f0b32 0x21c05585270cca 0x165a292c4f5057a)))) (q (q (q (w 0x1a3416d82e105aa 0x16642c8832b0632 0x19942cd806f00da 0x2ac29380af0a22) (w 0x149427a82bd010e 0x53c21184e68157 0xd1c34684ad0296 0x1141a444e78382)) (q (w 0xc640e084e700aa 0x1b429385990b22 0x16742b0806100de 0x10bc21580ab057a) (w 0x18404e8526808b 0xffa022c0ab008a 0x1560e381db02e2 0x18d2055c66b0b0d))) (q (q (w 0x38c0a442bd8482 0x1142a240ed81da 0x8ee00a823a8857 0x5221e1c3c30e59) (w 0x91a207c147081e 0x91e1db83b104b2 0x182a078c0f101c5 0x1a2416a84e785ea)) (q (w 0x1084388807c8a23 0x5a423781b308ca 0x8fc185825b038a 0x1a2423782d50d52) (w 0x16c403485330aa2 0x52203ec66100e6 0x1d3c305452581a2 0x11c045807d0abf))))) (q (q (q (q (w 0x15442998511098e 0x198416a80690d52 0x157203ec6c70d12 0x1bf4344408b8e9e) (w 0x89421444c788de 0x1a24354846f05b2 0xb5434442258cc2 0x1444160830a8a23)) (q (w 0x1446354866103e2 0x13222bbc30b0cc1 0x1cc2a386a7038a 0x1a841dd83a10cc2) (w 0x1b341b0872c8993 0x15dc19385210992 0x1aa428886350d96 0x8942ad84c30cc2))) (q (q (w 0x1a24370868908de 0xf5a264c22508de 0x4e41be814b0726 0x118c33c84b70d4e) (w 0x1a841d0810309c2 0x1b341b0850e89c3 0xb040f8825f09c2 0xb542a385210616)) (q (w 0xd4365807300d2 0x9dc0f98203003a 0x198435484c904e6 0x1a24112846f0986) (w 0x22e04582d4844b 0x22a12fc4050ab9 0x198411f86890d52 0x1a22112c22508de)))) (q (q (q (w 0x19c436a44c985b2 0x12cc35f44e18522 0x156a259c4d7031e 0x151c0e284e104be) (w 0x27c18686cd00e6 0x132410183270a42 0x1aa4330868908de 0x15dc11284f10aa2)) (q (w 0x27e34482d505b6 0x27c354823f0115 0x22e23786890cc2 0x1914375825b05a5) (w 0x7c439b862a813f 0x27c10182d50582 0x1aa4045864b0c8a 0xddc330846f0d12))) (q (q (w 0x22c26385568117 0x27e173860a8117 0xcc4354855f05a9 0x89634481ef0116) (w 0xb0611f83c30c89 0xcc41e1c4050c15 0x12cc36a44e18116 0x16c40e284e10c12)) (q (w 0xc9c299807300fa 0x1b340f9830b061a 0x7c411f82c10d4e 0x1a242648203044a) (w 0xd8404583310d52 0x131c350846f0cc2 0x22e03786b480fb 0x2aa112c07d006e)))))) (q (q (q (q (q (w 0x5240a580f90382 0x1f2055c089028e 0x1b3c03e408b8116 0x38c06281148583) (w 0x1f208ac40f01da 0x68c0c4446f80de 0xb541f6860a8967 0x6ac37e81150312)) (q (w 0x22c237865d0582 0x1acc13c42c1844a 0xaf427380b8898f 0xb04043809f03e2) (w 0xb6410182d500c2 0x22c112807d0c06 0x1ae204fc46f0cba 0x37c0c642258236))) (q (q (w 0x6241f686d28583 0xb5437e80ed0993 0xcac237832d0bca 0x1f40458037013e) (w 0x7bc064801a89c3 0x4417f81a90172 0x62406d83ed00ae 0x6e3a786d28023)) (q (w 0x4fc00881150482 0x16bc04380ab09c2 0x18429886fd00da 0xb5416c820304de) (w 0x1f404580370bee 0xcb4195846f0bca 0x97400d4011813e 0x4542fb8361075e)))) (q (q (q (w 0x82436f806d006e 0x179416a84c90dca 0x11bc196807d0022 0x46045809f0656) (w 0x6e32e86fd0d69 0xb5202bc1690301 0x145c2ff809f85ea 0x21a055c65d032e)) (q (w 0x8e427e40c985e6 0x1f405580c9014e 0x6c36885f30d6a 0x6c00884d08157) (w 0x32405585988193 0x35c0c7859a8157 0x11ac225813b01a2 0x53c04e81c103ba))) (q (q (w 0x1b3c03084ff0a66 0x1b44043801d0066 0x160c35a807d0036 0x6e00880ab0656) (w 0x6a055c2a509fd 0x44c1d7401b88de 0x8241c840c9876e 0x1d402981808227)) (q (w 0xbd4216841d0a32 0x114c305846508c2 0xc640e281690e1e 0x17cc00d82d50112) (w 0x166c008858301ae 0x4426886d10a66 0x86407586e680a7 0x5d415f82530246))))) (q (q (q (q (w 0xd340c083ff0802 0x135c1c0807500ee 0x12dc21684a9083a 0x118c232846108ba) (w 0xc7c0e281690366 0x15a42fa801b0112 0xcac2c080d70b86 0xcac29885990022)) (q (w 0xb540f982db00a6 0x18436884d105b2 0x4403786fd0d9e 0x1114209401180fa) (w 0x78c24281fe8037 0x1d6227813680a7 0xdbc1b887570c1d 0x48e0a8872480ef))) (q (q (w 0x22a09fc209071d 0x9f41e940118022 0x5d614886da8117 0x4403e806f0cb9) (w 0x1f613e87048023 0x4419984070bfd 0xec412c83b68353 0x7be0fc826a838b)) (q (w 0x10ea11cc28704d1 0x122431441b18362 0xedc1d882290772 0x10542234253850e) (w 0x1554067425d8212 0xc640f086d484df 0x3820f0c1cb013a 0x82a070c087006e)))) (q (q (q (w 0x5dc0dc420b8442 0xa2414885e0857f 0xbfe03685b085e7 0xf610680df0079) (w 0x99a1a6c4070b79 0xc7c298438f8462 0xd742d044538626 0x91e088824688c3)) (q (w 0x1562231c4530d59 0xa1c1a4446f8776 0x12261dd864c890b 0x9da264c3130a9d) (w 0x190c20144e1848a 0x92431644e786ba 0x29c2a8424983da 0x1652287c66309e2))) (q (q (w 0x1652288c5a5050e 0xcd417b4517805a 0x128e19a84a285ef 0x20221fc32d087d) (w 0xcec279455f866e 0x15a6198865689e7 0x972274c33509d1 0x7b4269425d817a)) (q (w 0x134e1b5873083db 0x8b2240c33d0901 0xcb4025422d867a 0x41e19981068097) (w 0x8e2178c2f10db1 0xcbc2424239865e 0x7860ab81e0865b 0xe0018427005d))))))) (q (q (q (q (q (q (w 0x3c2017c35d06fd 0x1a0c36a40f1870e 0x924107432f894e 0xe34110839e870f) (w 0xe7e3a38398871b 0x109e27f828b0bad 0xf22242c0310cc9 0x33a0e2c3b1038a)) (q (w 0x82c1c844a78c36 0xe4611883ac8417 0xf1a2bbc1110371 0xac41ee425984b2) (w 0x14fc18c85fe878f 0x15e608d832887bb 0xcbc1964017802e 0x15f626c847e865f))) (q (q (w 0xec22c0c4070aa1 0x152a2c1c1c5025a 0xb94391458583f2 0x162e33681d88b13) (w 0x17ca095c1030255 0xeaa2c6c5d70462 0x1d421d43ab8452 0x4dc009822480eb)) (q (w 0x5440ee42258276 0x18ae01685d68c1f 0x9a40fc82310c39 0xebc2f6463584d6) (w 0x8a41ad83b90746 0xe941db85ec8747 0xe96114835b01f2 0xa1c2e981ed0e71)))) (q (q (q (w 0x1d20f6c5ef04fa 0x101400885ef02a2 0x190e2cb80d7080e 0x6ec0e185770b59) (w 0x192e12285e48aef 0x21a275c1c709d5 0x29c2a684fb0062 0x6e2326c0890132)) (q (w 0x4441d881c5025e 0x9dc07c83aa825f 0x14ba0e2c035028a 0x264050854d00c6) (w 0x199c2d681df0757 0x1986009810a8cbb 0x101c257c011095d 0x7404346638be2))) (q (q (w 0x35c21d844f0276 0x15fc2a684d10b2e 0x161c044864d0132 0x1bfc325466586ee) (w 0xe941db82530ba6 0xde41bd813701f2 0x15fc2f784070bce 0xd6c2f88405025e)) (q (w 0xec407c864284a7 0x94c1e886470772 0x10ec32b844f093e 0x101c0088425098a) (w 0x1014097857f0bde 0x16b432e835b0be2 0x442f386630cca 0x94e2f685f1080e))))) (q (q (q (q (w 0x109426b80410d15 0x6dc0b384d28083 0xec431480f90426 0x159c2e083b90746) (w 0x100c24585e706b6 0x10142f784070022 0xde43a8437b8be2 0x174c1bd83cf072a)) (q (w 0x1aac2f485c10a86 0x17bc00884030916 0x179c2f685e503da 0xddc2f88405080e) (w 0x17940f6864106b6 0x104189831d0636 0x16b40aa801106ee 0x101c2f3864d025e))) (q (q (w 0x94c0a8857f0aee 0x17b42f884050bde 0xd0c36a41ed86b6 0x135c23581c30b0e) (w 0x11fa129c4c50db6 0x7121a1c31d0636 0x7b20e2c5d304fa 0x198409d41ed86ba)) (q (w 0x101c2f84379826e 0x70c1ec870c86f7 0xc4c03785e48747 0x109426b83a307fe) (w 0x15340e185e70022 0x179c25785870132 0x10921d1c5ad06f6 0xede1bd83a58022)))) (q (q (q (w 0x10640ca81890b2d 0x6440ee81c70392 0xeac2b385e90cba 0x179c1d1866307b3) (w 0x7b41af84b106f6 0x4bc0a8857e8747 0x5ac38644af8bde 0x13642bf864d03b6)) (q (w 0x442f385ef02a2 0x159c2f48407080a 0x12c42f8816b8386 0x198c1d181ed06be) (w 0x15de20285f089a7 0xd6c26985ad095e 0x14ba1d1c3a30bda 0xe92257c54d00c2))) (q (q (w 0x94c2f343a5880e 0xe8c2f88407074a 0x122410d864084a7 0x5c426c8343051e) (w 0x193436a83fd03b6 0xe9400885e709ae 0x159c2f485c1080e 0xff60a8857f0776)) (q (w 0xe8c2f782530be2 0x94e2d681c30cc6 0x12be04c80a1095d 0x772129c57704a5) (w 0x179c2f783ab07fa 0xe8c2f88407080a 0xe7a269c2530cc6 0x1b6c1e8828f01d6)))))) (q (q (q (q (q (w 0xeec2b385e90cba 0xcb40e283488b2f 0xc4c03585e4838b 0x55c2bf84fb038a) (w 0x13042cb814b02a2 0x13141d583bb0806 0x442f385ef094a 0x7162038405074a)) (q (w 0x4dc09c800701b1 0x14bc0e285f0800f 0x134c0e381cb0392 0xe8c0f6866304a6) (w 0xe3407b82c081b3 0x61a07bc66f01be 0x6320c3c0d10322 0x110c00341c581a2))) (q (q (w 0x1ac29740078826 0x7b6189831f0bca 0x174c27d803509c1 0x94e13e82870522) (w 0x19f20f6c1ed0691 0x1c321c6c30b048a 0x12bc2f343a382d2 0xedc235858706f6)) (q (w 0x18fc15b83fa8887 0xa3c23f834307ce 0xeac1ec81ed051a 0x17a42e080110bce) (w 0x1294235837b01b2 0x7b622185ad076e 0x86c1e783f30565 0x11fc24982530c82)))) (q (q (q (w 0xc7418d816b0bca 0x1aac23984cb0626 0x100c21d87010082 0x3642f485c10386) (w 0x101c2f3864d0022 0x17b40f681510afe 0x18f403985e48083 0xc42e9854d050e)) (q (w 0x16b40888145006a 0x101c2f3864d0082 0x13ec0a8857f0296 0x17c42f681ed02ae) (w 0x71c0e180168083 0x13041fe86f90752 0xeec1d2840308d6 0x159c2f484070022))) (q (q (w 0x7b40aa815101b2 0xea200bc5f10082 0x15dc2f740418982 0x89c21d4017802e) (w 0xcc404c872881b3 0x19f4122863a82d7 0x89e191875883db 0x1032129c2910881)) (q (w 0xa342be42b3809a 0xd7e258835e86f7 0xe6a1d2c1510e75 0xe6e1bf8383042a) (w 0x40406a80d302c5 0x40c0d843a981f6 0xeae23581d88363 0xede01480250829))))) (q (q (q (q (w 0x126417143cf8186 0x4b41da41eb83d6 0x59c0d9412d824a 0xf661ae83e285c7) (w 0xd7438084bf0759 0x110606d818c87fb 0x157a1cdc4bb0735 0xc4c2ff4443805a)) (q (w 0x78c0f382d08927 0xffe18983fe8933 0x141a1e2c3c50769 0xbce17984f9050e) (w 0x434257c15b0289 0x12ee28b85448963 0x57e0af80db028d 0xc12269c15109bd))) (q (q (w 0xeba163c49f058e 0x35c33f44f98eba 0x195c163871689f7 0x54438a42c78c7e) (w 0x145e0e5853c8a0f 0x159e19686750ca9 0x36421081330abd 0x4ce0e186570e76)) (q (w 0x61e09d818703bd 0x15de2f280510b31 0x1a2c24e824b060d 0x145a125c3110e02) (w 0xd0a28bc1db0caa 0x113409e457d89d6 0xc1c3848304889b 0x28405384ee8aff)))) (q (q (q (w 0xe0e0fc83828b2f 0x17822f3c0130829 0x172321c5df0776 0x284296405d85f2) (w 0x5a415883e285f3 0x2841df464b86b6 0x197618985fa8c9b 0x11da330c01d04e9)) (q (w 0xc5417b4477855a 0x199611b83088cc7 0xba092c125019d 0x40c312402f81ae) (w 0x40c31146678b7a 0xb42a3466d8b76 0x23c03f46718b56 0x264052850c8ce7))) (q (q (w 0x19fe30b80ce8ceb 0x14b2344c2870c81 0x81c324468d863e 0xddc104807702b2) (w 0x81e12280c882b3 0x33a350c3bb09b5 0xa4429e46a78a6e 0xb842d644ef89de)) (q (w 0xb8429745ad8a26 0x1cac2ff452f8a16 0x7ba354c5bd0a7e 0xcd41c741ef8672) (w 0xe3e19886728673 0x94a19bc3370cc9 0xda41cf42538656 0xca605e83288657))))))))) (q (q (q (q (q (q (q (q (w 0xea21cfc0bd0af1 0xcc422a43a9817e 0xcce19986348663 0x2020b1c0bf02c5) (w 0xcd42bf44558676 0x15e61dd8606866b 0x17e22bfc5850aad 0xa2c0f7458583f2)) (q (w 0x126624c85c08517 0x361bf800d00a5 0x33a029c0970dd1 0x54409b4097821a) (w 0x199619f840a8c6b 0x16a339c0310e05 0x264290405b816a 0x2642a540b58142))) (q (q (w 0x1ab604c85568d57 0x179a359c0670169 0xf8a2f3c0c3000a 0xf6205fc0bf0182) (w 0x88c02f43d98562 0xa5c139405f843e 0x17e02f820e843f 0x88e05380a509d9)) (q (w 0xa5e2ac82f70a95 0x9e2276c0990aa9 0x191c0ed46b5854a 0x2b404346bf88e2) (w 0x156419d85ec8d87 0x155419e85da8d8f 0x5240798096867b 0x6a400b4097828e)))) (q (q (q (w 0x17bc19d855a81e7 0x17be203869e8aab 0x186c36b469f8022 0xd4418546cb847e) (w 0xb5410682ed0d96 0x1a6a365c69f0022 0x1b2e00886cb080e 0x1b3e07986cd80de)) (q (w 0x63c1aa80db01c1 0x1b2c00882d509a2 0x101c35b40e18d9e 0x384365c01106ab) (w 0x37c34a40e18d9a 0x151c0e1818f0256 0x1b1c11480e100e6 0xeec31d830b03da))) (q (q (w 0xcec18581ed0d8e 0x4ae2aa863b002e 0x1a5406881510275 0x137407b8221089e) (w 0x72c25e840106b6 0x101c00b833b0a42 0x1b1c114801d0776 0x814375827304f2)) (q (w 0xc8c190832503e2 0x442aa812b061a 0x38433e85eb0c76 0x3cc03780110812) (w 0xd8c20486488257 0xbb417582e50e3a 0x4403b82090e46 0x4ae09580e106ee))))) (q (q (q (q (w 0x44203806f0d3a 0x4ae008812b06aa 0x19f419e82e505a9 0x4ac00882a1054e) (w 0x441a982d483db 0xa9e33e82218256 0xa541bb80770b11 0x38415380110256)) (q (w 0xd8c21486488677 0x17ac31d829b01c2 0x101c0f6812b054e 0xcec31d838d0022) (w 0xd3c39180e083db 0x10f2070c12b0022 0x44070863b0bd6 0x1bc0f682a70256))) (q (q (w 0x1a72070c22101e6 0xb92079c011080e 0x4430d812b847e 0x3cc00884070616) (w 0x7b600885ef05aa 0x886176861b05c9 0x1a6a11fc24105c9 0x7b6008840703da)) (q (w 0xb4c101861b03e1 0xc84191840706a2 0x1a7c0f680f30022 0x3ce00884070d36) (w 0x80e35b81ed80de 0x38401b806d0229 0x784313411581e6 0x17fc312853f0a12)))) (q (q (q (w 0x2b405880b30d82 0x38407980450812 0x21c07940ad8022 0x163c05186b08163) (w 0xcc28f85090c42 0x45436080b1003a 0xd8c0ac82d505de 0x3cc02284090406)) (q (w 0x2b6056801101c2 0x1b7c1b0806d0191 0x2b416a86fd047e 0x186c00880f30406) (w 0xb54095830a8163 0x44058861b0dba 0x7b40d440b18406 0xb52058c0b1002e))) (q (q (w 0x2c4008801705d6 0x4420381ed0352 0x2ce17782d48163 0x101c0d480ad002d) (w 0x1b2a056c1ed0022 0xd5c13840c983da 0x2c400880f306a6 0x38606481a9002e)) (q (w 0x1ce41b786dd0615 0xa5405680e1048a 0x44064829b0542 0x2b621280118162) (w 0x175a058c0110609 0x26430340c98d56 0x3ce04c854e81c3 0x14c2070c0e10ab1)))))) (q (q (q (q (q (w 0x142a08ac54f011a 0x28c27f412b8122 0x1132051c2230a32 0x17ca0d4c01101ae) (w 0x10c422140f381e6 0x11bc2ad41e188d6 0x4ae046812a83db 0x17f2101c5790c11)) (q (w 0x1542111c5d5050e 0x2d605a8533011a 0x8fe2a582870ab5 0x1482138c15103b1) (w 0x4ae095850d0136 0xa8605281970acd 0x1572153c2f90bad 0x1bba169c60b0132))) (q (q (w 0x4403f42e58022 0x20e008808280ff 0xd2a165c0110595 0x441a342eb8022) (w 0x206008808085f3 0xc1a042c0110109 0x4418143058022 0xc1e00883488607)) (q (w 0xb3a190c0110689 0x4416842cf8022 0xc26008830885a3 0x9aa134c01104d1) (w 0x44133426b8022 0x9b6008826c84cf 0x18c2191c011086d 0x4431f433b8022)))) (q (q (q (w 0x60e0088182867b 0x13921a2c0110875 0x4438043478022 0xd2e00886568693) (w 0x8f21a7c0110805 0x443a2423d8022 0x6de00881b686a3 0x9421a9c0110e2d)) (q (w 0x443a842518022 0x24e008809286ab 0x1cea005c0110015 0x4432043578022) (w 0x100e0088488871b 0xfea212c01109cd 0x441df43fb8022 0x10a6008868a877f))) (q (q (w 0x1c3221bc01109b5 0x440d8443b8022 0x10f600884ce8363 0x137a1d2c0110749) (w 0x441fe44438022 0x1d6008807487fb 0x13ea163c011058d 0x44125444d8022)) (q (w 0x36600880d88497 0x4ca237c0110c99 0x4426941338022 0xe8e00883a28913) (w 0x1aa225ec0110d41 0x4438344cf8022 0x1266008849889a7 0x14a26dc0110d11))))) (q (q (q (q (w 0x127c1a540118022 0x13760a2809280a7 0x17ea167c497059d 0xccc2f644df8206) (w 0x1d3c39143338462 0xa66261829909cb 0x24a273c75504d5 0x76c0c884fb8582)) (q (w 0x9541e9450d8c1e 0xa3425284c5060e 0x1556016826a84ab 0x15e613f8311060d) (w 0x20209bc0e5026d 0x3ac19545898c9e 0x1e09b80068657 0x4de239844f030d))) (q (q (w 0x30c0c981bd03b1 0x35407d8101082a 0x113c09d813901a6 0x193c1a240d588e6) (w 0x61e34183488203 0x183a0ecc0ad0755 0xc4c18143ab8396 0x1056263827a8607)) (q (w 0xc22172c2b105c9 0xd7431244c78562 0x17ae2c4848e8b1f 0x17be0d381a5019d) (w 0x9a2318c2b105a1 0x2b43a445eb8bd6 0x18fe15880b08c77 0x19062d884ab0a65)))) (q (q (q (w 0xc1a324c4cd068d 0x2b4262464d861a 0xac4005465787aa 0x19f60ab83d28017) (w 0xd4a257c10f095d 0x54431d468980a2 0xcce19982688d17 0xac41f0c3e10691)) (q (w 0x8c415884808d2b 0x1a7601680848d37 0x1b5234fc7190689 0x1b8c1a746a1830e) (w 0x1aae18982f88d53 0x138a358c4c1069d 0x50a271c3bb015a 0xa4418340e381c6))) (q (q (w 0x1b0614382ea8d6f 0xd2a0bac15702e9 0x8c435446c7891a 0x1b2e18984288d53) (w 0xac4366c2310611 0x16642ca85a30d9f 0x153c36785588da3 0x61c20046cf8a96)) (q (w 0x1407f86b8830f 0xd4c04081b50026 0xd2422f834b0842 0xb7416f847e836b) (w 0x128e36384a28d73 0xa16142828108fd 0xefa369c31f0851 0xb3c1a543bf813a))))))) (q (q (q (q (q (q (w 0x61a36bc1f9059f 0x5dc0c441878386 0x49a0bbc0db0cfe 0x11ac2188081003a) (w 0x2340c481910dea 0x73429e806d0ab6 0x189a093c41b02ee 0x49c33f8189033e)) (q (w 0xcea06dc18f01b6 0x125c1a54127811a 0x73635883ac82ef 0x133a19dc1910c75) (w 0xd1424f84d70846 0x14fa1d6c34b015a 0x70433544cf811a 0x5a40db46418c82))) (q (q (w 0x19de33b870e8cd7 0x7940f483a70b99 0x1ac62c483448cff 0xacc0d981bd0825) (w 0xd14211816306a6 0x654013802b02c7 0x7740ef86b1037e 0x9b236cc0ad08d6)) (q (w 0x6740c446dd805a 0x1b8e143843c8dc3 0x177c2ee83d90ba5 0x2442a843d98baa) (w 0x181233ac6750a32 0x54436d46a58d4a 0x18c60fc86308db7 0x10a21dec3bd0651)))) (q (q (q (w 0x5442f046e5862a 0x1ba626485508dcf 0x1822276c4ed0c05 0x10a2179c2f3084e) (w 0x4441d844278dd2 0x406080855e8763 0xcaa2afc313058d 0x1241a942198432)) (q (w 0x1bde01b80868ddf 0x95e13d825704f1 0x6cc05883db07fd 0x54433640b18d06) (w 0xffe0f384768367 0x840a7862f0101 0x18b41008276829f 0x9ac2c285e48403))) (q (q (w 0x1b1c14543338666 0x11de02383528517 0x175c30382030d51 0x136c31345858be6) (w 0x18be21385508bcb 0x1782315c62b0aa1 0x19a2336c55b005a 0x72c2944669803a)) (q (w 0xc4c2ea47018386 0xb2e0fc82ca8e07 0x30c26c819903bd 0x6660f5847b08fe) (w 0x13fa0f5c68106c1 0x2762cb8533013a 0xd522cbc2870b75 0xd56133824d03ca))))) (q (q (q (q (w 0x47a383c21b0685 0x19c05a411f842e 0x1c36203855c8e13 0x14c17b47098e12) (w 0x1c3e118826885ef 0x3d2388c10301b1 0x14f207ac0270056 0xf4a38ac55b011a)) (q (w 0x341be471782a2 0x178c2f2860a801b 0x3ac072837e8bcb 0x142c050851881cb) (w 0x29404d85328a33 0xd742db47198a32 0x11842d1471b8b72 0x1c96246826c88c3))) (q (q (w 0xea621d83a901b1 0xa6e17d829b06b1 0x17a217dc0210b11 0xdb41b385f5078e) (w 0x147c048855c878f 0xbee17d83448123 0x147e2d883a50c11 0x4ae05a80b30255)) (q (w 0x17a605a8407099d 0x6ec380841b0125 0x61a28bc1db0a2e 0x1c9e1ab8429079a) (w 0x70c0c483a30a4d 0x1ca403685288e53 0x16240ca83ce8e57 0xd1431d81c9038e)))) (q (q (q (w 0xc121e7c1510912 0x9dc114834b093e 0xa1c277852d006a 0xf3c049863d04fa) (w 0x14cc29585230a6a 0x149c202853d080e 0x1cc29884630312 0x101c3958521016a)) (q (w 0xb421e7c7290a52 0x11dc285417782ee 0xf3c0cf81a50a4e 0x162636a853a88ef) (w 0x11b40dd86af0d06 0x101429e85170836 0x1b405a83cf0322 0x74191441b880e))) (q (q (w 0x149c2858097008e 0x1a9c0d081a701de 0x148405a84770836 0xf3c203853700da) (w 0x73c3578588812f 0x4e407c81b90376 0xc1c13e8277003a 0x11c422586830952)) (q (w 0x1954296846b08da 0x64420385330ace 0x25c0498151079e 0x2d2077c4050a7a) (w 0x3be20380ef00da 0x34429c813f0a5d 0x12a431a865305f2 0x11ac238852d0896)))))) (q (q (q (q (q (w 0x142c05281230542 0x67c0d280f90a4e 0x24c0a880ef057e 0x14f42038533012e) (w 0x25e1e783eb080a 0x7401a81390125 0xf341da827701f2 0xee4296827d09de)) (q (w 0x100419683070a76 0x112c34184a90daa 0x76c235846d08e2 0x101429e84070a66) (w 0x25c38083cf0322 0x5441d4858a81df 0x21c00e80310126 0x27428c81a30a4e))) (q (q (w 0x3bc04480b5014a 0x14d404b87010a52 0x14f420385330a56 0x25e1e78191080a) (w 0x101c299830b08a5 0x1bfa04bc097061a 0x14cc039853100a6 0x14e04b8229080e)) (q (w 0x7401982390a59 0xf3c0c8869e81df 0x35209fc0530e02 0x3bc049848f02a2) (w 0x14640438673003a 0x22405a80a5013a 0x148c29a8527027e 0x14f420385330a56)))) (q (q (q (w 0x14a404b8229080a 0x2b4235409780a6 0x25c0d1850b0e82 0xf3c0c884070a66) (w 0x14e29f80530e02 0x156a04bc0890c75 0x55c28240a58806 0x1dc12b81f081df)) (q (w 0x37c105413f8412 0x69e00e86c4834b 0x2f406083910ae1 0x181c17b85d6839f) (w 0x82e0e183a283b7 0x193418542398b7a 0x17ac2188229094a 0x8a437f42578102))) (q (q (w 0xafe14386d28543 0x193c0a581a70101 0x1b920d3c3450886 0x5c434f43a98142) (w 0x5c626c84eb09c6 0x3c60a380f104f1 0xce214ac2950e39 0x2541ab43398d8e)) (q (w 0x8c27343cd82ae 0xc3c1888686879f 0x142401185e28623 0x11e02386908047) (w 0x444312873f0849 0x644095863a87d7 0x5140a5818900ce 0x1b40c780d107d6))))) (q (q (q (q (w 0x69a095c6fd0c42 0x69e2ae81b90376 0x1054124812b041d 0x1084040801d01da) (w 0x157403981a70696 0x1574267837700da 0x169a095c06700da 0x1a042f881a78d12)) (q (w 0x133c09586210dfa 0x4ae03680670aba 0xd2c21084cf0101 0x1b42ae801d00ce) (w 0x9262048626841f 0x110a1f5c40905a5 0x10062dd86590e2a 0x16aa20dc02d0d61))) (q (q (w 0x112e20d85d50266 0x16e42d586e30b75 0x11c604a850288a7 0x10da23bc4690da1) (w 0x121c11e8251049e 0x9ac00a802b082e 0x93e1a5848d04ce 0x9a2119c2330611)) (q (w 0x4640ee41f583ea 0x5f420981bf035e 0x108c23981950326 0x6be32c85ba82fb) (w 0x5c14584050c11 0xb040c68605007a 0x19ec01b801d09fe 0x25c043403d8262)))) (q (q (q (w 0x14ca04bc1890322 0x18407c81910c82 0x224036818905fe 0x25c0a58087028a) (w 0x5160e1869e812f 0x68c05182ff0322 0xf604b8031007a 0xcc04bc0610139)) (q (w 0xbda133c089010e 0x5a40c142f78632 0xd3c1ae80408307 0xf4c10c83d08083) (w 0xbfe147837a8433 0x16ec2d884db0b55 0x123e015808486f7 0x1692047c08f0855))) (q (q (w 0x23c269442b89b6 0x101c29382db0b36 0x54263408f8b4e 0xe2c0b7859a89a7) (w 0x5162c8814502df 0xf5a26cc0eb0af9 0xa9413b80f104b2 0x5ec1ef40f1806a)) (q (w 0x14a405085b084b3 0x31408680e287af 0x1664034808e818b 0xb6c1c5859b0de6) (w 0x14940c0408f82de 0x1a3c33581d301f2 0xd2422f8347083a 0x10ac2cd40e382d2)))))))) (q (q (q (q (q (q (q (w 0xb92086c16f0b2a 0xb7c35d442b8626 0x13be18c863e89cf 0xe8c17283f707c1) (w 0x1021f0c1690562 0x101c30d43f78776 0x142e08e810a8a07 0x14da28bc4050c35)) (q (w 0x180c05084ed00ca 0x146c32387408a33 0x102c1d1859f0966 0x11ac0e185030c06) (w 0x146e28b85b5015a 0xeec0b883950685 0x180c2e4856d06ca 0x145c30b81550a06))) (q (q (w 0x13b403185368a47 0x146c28186030142 0x5540b8870680c7 0x1b8c26d832d0e66) (w 0x180c2e4856d06ca 0x185c05684c50a06 0x3ac27544ed8a2e 0xd0c221863b07a2)) (q (w 0x17242b683650a46 0xeec05684c5072a 0x140c30185170c2e 0xaec146819881d7) (w 0xcf418380550392 0xe5407586a1097a 0xeec27685db00ee 0xb0c2e4856d06ca)))) (q (q (q (w 0x9bc2b484a900c6 0x32c06680c700da 0x131423585030c06 0xec430980ad09ae) (w 0x185c28d837306de 0xfc430d40778a2e 0xdc41ba833d05b6 0x1a2c0c885030c06)) (q (w 0x185c03b809300c6 0xa3c26c40eb8a2e 0xd941fc871707a2 0x140c30185c90ada) (w 0x18c345848902a2 0x1dc04980ad098a 0x18e07585170c2e 0x14da03bc2910cf9))) (q (q (w 0xc4c18f85f700d6 0x3ae28d85030c06 0x1541f882ff0675 0x135c16d84a705ba) (w 0x2b419e842908d6 0x15b41b8836506ea 0x185c28186030b92 0x32c03186850a2e)) (q (w 0x146407580c7019a 0x10ac30140eb8a06 0x32c03186850a06 0x3ac2fb80c7019a) (w 0x31e203862680c7 0xd62065c68b0b75 0x7c205bc2a3016e 0x18c17440cd80c6))))) (q (q (q (q (w 0x66603182aa81d7 0x1d3a067c063019d 0x18c12d41f180c6 0x9be031832684b7) (w 0x13e2155c06305f9 0x18c10f42bb80c6 0xba603185ee843f 0x49214cc0630531)) (q (w 0x18c14f412580c6 0x8060318200853f 0x1b7a031c06309c9 0x7d413542fd8452) (w 0xc7e0bf863a83eb 0xc9e2e080510931 0x1b2210fc2cd043d 0x1b72166c1e703d2))) (q (q (w 0xcee0f281e30d8e 0x9143918209043d 0xd9619d85be843f 0xc0a1b7c4050ba1) (w 0x119a181c1e703ca 0x48a1b8c1e903c6 0xbd417685150cea 0xc9c1b885cb0e46)) (q (w 0xcec24a84b50b7e 0x1524056846b068e 0x48e1b785cf0af6 0x171418180710b85) (w 0x48c1a5849f080e 0x46c16b40718ba2 0x16a432482cc8247 0x732038c071059b)))) (q (q (q (w 0x4bc2e6867f077a 0xdf41f1839702ca 0xd3c25a84cd0982 0x7940f181ab068e) (w 0x79c00085c703d2 0xdbc2e780710262 0x62e58361059a 0x152403783090b85)) (q (w 0x125c0f381e5064e 0x437e834b093e 0x1c614a82208003 0x1714110c4070ba1) (w 0x78c00085bf0c52 0x12341b785cf03ca 0x12cc28a40018696 0x72c34f41e58ba2))) (q (q (w 0x14ac05081890322 0x1714000859300c2 0xd1c25a865a8397 0x164c0f481e30b96) (w 0x96c26141e98002 0x78c0bb425b8e46 0x1bf40f441e383ce 0x78c02481e483cf)) (q (w 0x72c2a481e70b82 0x15241b280010b26 0x1a042bd40498396 0x42c981e90092) (w 0x9c04040018442 0x55c04a863a8093 0x29c14e86b68397 0x79604d84aa83c7)))))) (q (q (q (q (q (w 0xcf41c683150445 0x11ac307862683cf 0x1bf400b41e9815a 0x6860d084408443) (w 0x15ba14ac4970c61 0x30605d80c10706 0xce214ec2e105d5 0x41a083110426)) (q (w 0xb5e000870a859b 0xb8639182f502b1 0x1a7a176c6c70aa9 0x179c0404303835e) (w 0x10840b3811901ce 0x10ec06c83030802 0x18542b9834b06a6 0x1c540d785bb0ab6))) (q (q (w 0x1a4039806f0002 0xc9e0e181b08607 0x10a19dc4b30c4d 0x188a021c27d0296) (w 0x19dc1c7434186ba 0xd2c24681f486cb 0x16940d783a283eb 0x1b403085bb0676)) (q (w 0x14f432381e4835f 0x147403080ad08d6 0x65c0f2433b835e 0x1694056846b0a7a) (w 0x1840d7851d0676 0x79613e81f4835f 0x6be0d7806d0b75 0x1244024801f0525)))) (q (q (q (w 0xc3c18884790566 0x432f41f58002 0xcee00084168527 0x1a1a1b7c00108f5) (w 0x423f43718002 0xdd6000840c86e7 0xd421c1c0010821 0x411643518002)) (q (w 0x976000825c845b 0xd0a112c0010449 0x41db43438002 0xace00082b2871f) (w 0x6d206ac00101a9 0x40b141b58002 0xec600086d882c7 0xa121dbc0010d71))) (q (q (w 0x400142858002 0xbfe00082fe8007 0x15f208fc001023d 0x418843bd8002) (w 0x6000824e8623 0x1482127c0790bd1 0x1adc27a44018756 0x10a2206c5a50b36)) (q (w 0x47412e441184fa 0x9761188391074e 0x5da1c8c0d10849 0x2642a341778562) (w 0x110618682e4882f 0xd2a12bc28704ad 0xcaa23cc1f90e4a 0x77c360816d0436))))) (q (q (q (q (w 0xcae23584a503ba 0x1bfa23dc2db0679 0xd2c24f85650476 0x9a4126842888ff) (w 0x9a61a5848d04fe 0xcd6040802b0669 0xf541e981210655 0xac0fe826c8243)) (q (w 0x2040fa833483fb 0x9fc141828706a6 0x7d61a5849f0842 0x30a136c15b0a1d) (w 0xe0c2414335871e 0xf4e20780928707 0x16c2241c6ad0c09 0x1a405a4417882e))) (q (q (w 0x26e04d80528923 0x4ea24cc7010745 0x1234227826b0086 0x33c00c834b068a) (w 0x34406e805903e6 0x63c0c484d105b2 0x22424c816f0dc2 0x74339809307ae)) (q (w 0xcc16a80eb054e 0x2240438719013a 0x18404d401980c2 0x6600c80b30d22) (w 0x60a021c4070471 0x24a02cc3a303a6 0x70c388409b806a 0xbbc17a82d281bb)))) (q (q (q (w 0x60e00c80eb85aa 0x2d4029808d0e19 0x5860b0809284d7 0x19d4153c4070121) (w 0x19c00cc0190306 0x1b407582a7016a 0x18429d40198032 0x3ae19f80e10142)) (q (w 0xd420c1c6f70125 0x6fc00342a78592 0x157434d85e2800f 0x1432164c5ff0c4a) (w 0x11d418842f58386 0x125c08382110016 0x2e1a5833d071a 0x8461a9857f059d))) (q (q (w 0xa0c165804907fd 0x193c24a848b04a2 0xd3c19e838d009e 0x7e436b8345068e) (w 0x5a415885ae8507 0x131c11d80808597 0xd2c24f84210496 0x7460e8868e8477)) (q (w 0xa1c0fc82510459 0x13c19d422d865a 0x2c1a9824b076e 0x158414185948017) (w 0xb3e028859d00a2 0x187a062c15d0189 0xdc20aec5dd09b6 0xac1be837506d2))))))) (q (q (q (q (q (q (w 0x94411a81ef06ba 0x7e43908287045a 0x5720f7c0c1065a 0x16ba108c211059e) (w 0x8b62a784fd079a 0x11ac1ab81d10589 0x7461a4845f015a 0x41c16d844106b1)) (q (w 0x8d61a584970112 0x166c00584d30201 0x132c05f834b093e 0xf1c23482b10692) (w 0xd2c1a484210996 0x1ba43934251802e 0xc460d182c0859f 0x10842d3802309e5))) (q (q (w 0x8e2ae80170696 0x4ea153c2a7076d 0xc1209ec13d0366 0x204189842904c6) (w 0x1274305834b0842 0xb6c1e741b38692 0xb4c0d985fe84c7 0x70c34741b380f2)) (q (w 0x6ca19ec5a7060b 0x2ac13b41b38812 0x131c05f82290016 0x1bf400b83c70562) (w 0x132c00e80250042 0xddc1a48101093a 0x1a0422580928157 0x1a040558092867f)))) (q (q (q (w 0x2ae204833f0366 0x178c37e840904a1 0x2ae0d983770156 0x4cc0d9c6810125) (w 0x108431b8220867f 0xd662d3833d08ca 0x17fa1bec6ff0c15 0x1e41f540ab8156)) (q (w 0x1e416940ab8156 0xf3e20d81b2879b 0x4c0aa82b30825 0x4041a981bf037a) (w 0x5a421d81b70762 0x15d42d38627037f 0xcfc2de43eb8c32 0xcfc1f585bc867f))) (q (q (w 0xfae2ff85e30156 0x9437e800b002d 0xddc08086810126 0x11cc17a43ff84c2) (w 0xcfc2fe8441868a 0x189a19fc0ab0b7a 0xd642de444b8156 0x1c8c104807086b3)) (q (w 0xfac19f835880e3 0x71409d433f8bfe 0x75c16080930c56 0x113c04c80790322) (w 0x7ac07b41c5868a 0xcec1af83e283af 0x9c409c804f035a 0x24c31581510d3a))))) (q (q (q (q (w 0xddc03c81c503ae 0x11cc04c856b002e 0x641a2864f089e 0x5bc0288058835b) (w 0x132c3668233035a 0xac41a58349093e 0x1e4064841701e6 0xcfc00c80170156)) (q (w 0x9f411a41ad8896 0x75c16b809305da 0x127c2f18233062e 0xd2426580bf0696) (w 0x93400c80170562 0x127c2658309078e 0x2ac1a5834905ca 0x6400b81ad0562))) (q (q (w 0x16f2055c5ff067e 0x6400b805100b2 0x16619f80ab02de 0x8d2055c3cd067d) (w 0x8a428482a308fa 0xac41a5849f0612 0x1640558019002e 0x1662ff833f012a)) (q (w 0x2ae143832b07a9 0x6b61b4836b07a1 0xd601a80df081d 0x71613f831d060d) (w 0x98a0ebc3cf0bc5 0x8c1a5838d091a 0x169a011c28900f2 0x8ce2de81eb83a2)))) (q (q (q (w 0xac0b1424d83ae 0xc8c0a98155004e 0xe240c541638762 0x81c12282a504e6) (w 0x53c284418b8582 0xb040c5814f8126 0x2020c5c5bd0386 0xa942708263803a)) (q (w 0x11ac2188681029e 0x70c0c58191058a 0x9bc322414f8b7a 0x9340a780588317) (w 0x9be034853e829f 0x16f4049815108de 0x16430586270d02 0xd94137414f829e))) (q (q (w 0xc2c12d801700a2 0x16f42d3860b02d2 0x164126814f048a 0x1104313414f8812) (w 0x1a7a0a7c14f0b7a 0x53c119424d8e02 0x2340348052829f 0x53e02c814f0467)) (q (w 0x16f41a284230679 0x4a401f802284df 0x6dc073819301fe 0xec40e182c50362) (w 0x16f42d3860b02d2 0x178c1e586190aea 0x53c056846b0c4a 0x18ac358402383ae)))))) (q (q (q (q (q (w 0x14416a8016807f 0x189c2f2816305b6 0x15d42f185bd0b4e 0xdac34c40ff8c32) (w 0x75c07f412986d2 0x8e03c82d30046 0x5340b386ef0869 0x39c16080930362)) (q (w 0x70c1ab82c50322 0x1bf400b80ad08d6 0x53c31285bd02f2 0x3fe234801681cf) (w 0x5361a584210dfa 0xb4c01180e70b4e 0x134041402380f2 0x2ec31a85728107))) (q (q (w 0x58e204802281cf 0x1c020d8c41b0bc5 0x164181848900d2 0x53c1b180f70126) (w 0x16602c823302c6 0x16401182390715 0x1660ed85f28047 0xfa07bc15703c5)) (q (w 0x191c162403f80f2 0x7ac0a7c0ad08d6 0x126c05841638b7a 0x70c235846d08ba) (w 0x6de0e885988163 0x6d20ebc6470d3d 0x3320dac43b02ce 0x1bca0edc29f0d26)))) (q (q (q (w 0xf340b141e389aa 0xae403d81e483d7 0xb9431884e9046a 0x18842ff85e303f2) (w 0xd2c24b80170aea 0x641a384cd078e 0x8c0b181eb03cb 0x8a414d87128467)) (q (w 0xb9426382a3061a 0x1e404885ff0a12 0xd2c24f80170112 0x25401182330032) (w 0x11e2119c1eb02c6 0x203dc07b0e6a 0xab41ed828509c6 0x123c16880270676))) (q (q (w 0xd2c24b8421010a 0x7e4313843b00f6 0x178c0e183250812 0x15d431085bd099e) (w 0x8cc18080170c32 0x7ac01181630032 0x2dc11381988003 0x14c19280910a12)) (q (w 0x25403c81eb0002 0x61198163011a 0x18540fa4023880a 0x1ee11185e10ae6) (w 0x17cc30481bf0b35 0x16c42b586010bae 0x70c058850c810b 0x2362f085ab0e06))))) (q (q (q (q (w 0x1a0428681e10125 0x175c2f986090386 0x5540ef40918b62 0xf3c04685d4812b) (w 0xc142d5408d8122 0x1ec1a282870846 0x82c2d2407b8a22 0x1b2c2d740918b76)) (q (w 0x2de04782d48163 0x58e2af83a3002e 0x70c0b183a30b31 0x234042807b0162) (w 0x165c2d5407b8046 0x2360ca8094810b 0x622015c02b0105 0x7dc0834083833e))) (q (q (w 0xcec1b983b702ba 0x92c1878015000a 0xb1c26383530202 0x127c26683c7017e) (w 0xac41a58347092e 0x8c03d81e3002e 0xb141c98450812b 0x41e0e1840309c6)) (q (w 0x57600b82df03dd 0x25604a814f0b5d 0x58e257815f019d 0x2540ccc14f0b61) (w 0x6fe04280b0812b 0xb7405f84e70b29 0xac402884c70422 0x78c0028017078e)))) (q (q (q (w 0x6fc0db83530202 0xd1c24f84cd080a 0x1ec00080790696 0x78c00b40bf812a) (w 0x5f416241b788ee 0x40423580270566 0x166c056834506a6 0x15ac30085d70be6)) (q (w 0x9e04a80bf0b62 0x6ca04ac2570b75 0x16ac03c80950ce2 0x24a04ac0270046) (w 0xbd418140bf8622 0x11ac0118095004e 0xfa417f4095815a 0xedc141417d8636))) (q (q (w 0x12d4106815c83bf 0xd1c15c84a5091a 0x10a41c680ad0696 0xc042db85bb010a) (w 0x2540138023029e 0x9c0a785aa804f 0x12419d40278332 0x110a04ac3b7009e)) (q (w 0x48605684c50242 0xdea05bc027016d 0x2dc105802309aa 0xd4c0e282a6816f) (w 0x16742b0810d0a22 0x123405684a50b2a 0xd2c21084690696 0x8c01380b7002e)))))))))) (w 0xbac3558222816f 0x21b 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644522015),(1,23575750736071234615853062),(3,3367551376800415157656411500290138221190660130),(5,16949685427405916440410709178099949578),(6,59485062437019639940397353020015870024),(8,12987016787981636984849),(11,1753174),(12,1761313),(13,11031603344631304355874),(17,16174759967),(19,8265069188811980013599),(21,10551893424771143294983),(23,13208350699117684908079),(26,70730683775565250262589585),(30,9187487455640946991200),(31,8265069139324829958175),(32,59380809392170),(33,15101018167),(34,12215115830),(35,1013393482733314071),(36,1288072926284996619),(37,12618009843415447429145),(41,1277980),(42,1711543786435682336),(43,1396148323836420134),(44,8634085152673193787484),(45,828748653367795848),(46,1121513417552953497),(47,1035945575395557529),(49,1121523315238363340),(56,1058472921126330575),(58,26391433527334),(59,1657386792527863825),(61,69823731205987837665345567),(62,113808983597131),(63,157232310509590),(64,157232310509582),(65,16711606453),(66,8855364999164914704442),(69,1657439569421631536),(70,1441214006856851488),(71,14564114486),(72,131953879072880),(73,1425454),(74,389299645075115024828768181776107941650455),(75,123155973799969),(77,113809185431598),(78,123155772473377),(79,16711868569),(81,123155504037921),(82,8855148782952561377310),(85,68462705989462591335182352425515499552),(86,413),(88,8043618138999738548256),(89,15101255833),(90,123155906789409),(91,8265069188806208651295),(95,1121523313090437166),(96,1612415116274950179),(97,14905419600110310195234),(98,8892366574258851537069),(99,16107970672),(100,1008919576832491553),(101,8855274856800871374880),(102,14228750536),(103,12081004712),(106,1072086299343593208860675162126),(108,4027015210),(109,1080966727188471920),(110,7181131823),(112,1053965468711075873),(113,788208004075282465),(114,1612345298024603689),(115,1360219032015683619),(117,128649974784033),(118,1035927981598785678),(119,1053921485226065969),(120,596757828733772546724802691217),(121,1008926173902356513),(122,16617195862012035674647215643683971087),(123,508960090381287441),(127,1288147144863383583),(128,50029926801422),(131,792356888744416792031225405472),(132,10994520702001000833034),(133,10994736881380184383498),(134,106394327545140722933628960),(137,1040455773166624934),(138,981871590655082529),(143,386577386038335467288713041540026365902877),(144,279805280065924796874930536480),(145,2150183024433192946639856491315210),(146,98967926169768),(147,3221479453),(148,1657386792058101839),(149,1117006519592149162),(150,129206173704365),(151,1080993118353318063),(153,409860004838113311),(155,15975704552955713945614),(158,91282754872004453815599118),(159,69823399137573463825432678),(162,102266795655222),(166,1040445317067309087),(167,12281405472),(172,9150666051479267893455),(175,824254950418817166),(176,132503030603822),(177,8670793972343089799310),(181,53330340937759),(183,12214255649),(184,1012669108237898796818969673760),(186,1657386792460754961),(187,50033618108438),(190,289712125036968812639072690210),(193,113810192195630),(195,7248511035),(197,1058466322848481437),(208,136901480013993),(210,8523413693231168676015),(211,1116992768984743967),(212,463901001343385614),(214,202317723639856),(215,16107430000),(216,1117005960439922719),(217,15503646766),(218,264949393766436767773455810591),(219,57494912166266088324436137046742138911),(223,72543592885137672176615456),(226,1585320400450592800),(229,62126165319697),(230,58830449360938),(231,1630431714076123171),(232,3959873568),(235,12281413664),(236,4026990640),(237,7933054828629254611086),(239,67792717120837213158438831358239571999),(241,118204010291232),(242,74961887331810691976011807),(243,72543592885088743304986653),(244,1117024653010133024),(246,1080992564033462302),(248,136903762043084),(253,1121523315976560841),(254,12322888955435275247623),(255,12027664488512367419398),(256,1067469673812541582),(257,1080992568462647392),(259,8670987648569691291822),(261,483383),(262,15436800206),(263,16644530319),(268,7464206541237453734074509424951330),(270,1035945575932575886),(271,8892389116448727556303),(272,15503843414),(273,8855419053355559501905),(274,50180385232885341968731617219062284294),(278,8043618172539138613338),(284,16644522039),(285,2150175605860970909712843033272326),(286,827043686533867342118183862342),(287,8855364983771751915550),(291,8670987648019868377263),(292,16644841584),(293,53332421484576),(294,102265050824736),(295,10469253151),(296,4543799557759349024406726435405855),(297,12987016787981838319633),(298,15200626076826045120544),(300,13651113085981738590247),(301,1040453024387555530),(302,7342497225312352008643822783381510),(303,16174530590),(305,157239759601695),(307,123159195148321),(308,436892599731879950),(309,10604478497),(310,8264938578374802260001),(311,16644522166),(325,4169428079254035374094),(329,32342455257719094366240774),(330,15827770336038032629782),(331,104580717400720310513917982),(332,9187518998432672465041),(334,12986944724889504055321),(335,116562259992721),(336,190229135499355),(341,136903761952921),(349,8707921672962383143112),(350,1058459725644292241),(351,508960089508675613),(356,9150639022733335445591),(357,8043618133502381711411),(358,960673812940915499691307376719),(359,554663029886699447825213947934),(360,1540278906820018198),(368,8855477611153751400601),(369,172627352576053),(370,6174761047),(372,136901614207129),(376,136903627759817),(377,1080987069696835665),(378,11806956639300933345312),(379,58829979639837),(380,1585320401323098144),(381,25840670990353),(382,936862533691891787),(383,279804675603033005058632851490),(385,16107921520),(386,21072666679),(399,247724370401951767),(400,1585320401323098192),(401,17594266599438),(403,58827831918639),(404,247605539200129040543652315146),(406,12987016787981905813536),(407,34156102444244794721402912),(408,3579082725447983947798),(409,827014676889565655717609332750),(410,247603725626923168463912689679),(411,12765628834200420605963),(412,481935193277063238),(413,224852409663494),(416,1080992560946405475),(417,1837523630058872904),(418,432),(419,420),(420,416),(421,428),(422,15101018170),(423,424),(424,123624987840968476691021847),(425,2147737622),(426,55497419007054343473973257905663180870),(427,3959816224),(432,1884387),(433,1917155),(439,1824012830304206920),(440,1747451636638908488),(441,1837523629186318408),(442,213857293385734),(444,747805852612901954708832616486),(446,1558381825545166922),(449,179772432924678),(451,70730646931632093518160014),(452,15235342503),(453,15100985398),(454,53332220182560),(455,1823983689890258959),(456,91816402411590),(458,13577312604388663763017),(460,1621353597059530792),(461,123323641973908741550309414),(463,247606446115881703097323814922),(466,62126366777376),(468,53332421509149),(469,1441214006319906845),(470,136354073100444),(475,15052993577442018517068),(478,30226724577590380878692386),(479,32438814482449),(481,16175071328),(482,1058458625931321514),(483,203424282624101),(484,131957301805228),(489,1053944578527313966),(491,1008908581581832225),(492,916146359718113035518801985586),(494,136354072854621),(496,50033618018359),(507,62129588461610),(509,7785431122),(510,58830784905258),(511,4685749180931846048448843853594655),(512,96719895442921293625950238),(518,871582331471045670604538036256),(520,114905475416096),(521,14315123789751604543522),(522,1053962173465280654),(523,1008908581716049953),(524,15089887040847405711394),(525,43433863675935),(526,3449143),(527,4169450593402606714912),(528,3514655),(529,3547451),(530,58830784872486),(531,67707889390457443955507230),(532,53332488618016),(533,6510305367),(534,3514653),(535,12214599734),(539,7785513052),(540,16174727222),(541,4027015218),(542,62129588273200),(543,1585320400987529296),(544,1040432126820311072),(545,4026925088),(546,3186987),(548,3350827),(550,463901001410535438),(551,3547439),(553,72544183180948030882267184),(554,1288077324331507726),(555,3547447),(556,932341891634380959),(557,3350841),(559,3416379),(560,1053968768856514614),(561,123159933321309),(563,13208332681418425950255),(564,1288077325875019807),(567,53330273763357),(568,1035907085977788447),(569,3547457),(571,7018421895296153359916519964016671),(572,463918595677175822),(573,119303521927200),(575,510063336298874681683366502406),(576,409872651369660447),(577,1035951070201561121),(578,123706803478673),(580,62126433886240),(581,3481935),(582,3514703),(584,123160000446497),(585,136354072371293),(587,3514711),(590,3416411),(591,3514715),(593,3948067152569081397327),(596,3514721),(597,1441184320109936669),(600,842269349196734606),(601,16711606425),(602,3449191),(603,3481959),(605,7600878300365559554063),(606,63779258589276),(607,3416427),(608,3481963),(611,190221619224650),(612,981871586695684126),(614,3449203),(616,15436538030),(621,508960090113040416),(622,96768432914478),(623,8634058060696819982379),(624,1058466322915647630),(625,63779258589244),(629,1842027227269890082),(631,190221619224605),(637,127005942538286),(643,13577312604388260962351),(645,10994750418568285085706),(646,11806956639300933353504),(647,123155906691105),(655,8855446063958139985952),(673,1080993118353580239),(699,8043744286519219970071),(700,12986944727088460570656),(704,136899801645086),(705,1080993118353236138),(706,72544183262030423676157994),(707,175925820260384),(710,8265123242997524987979),(711,136355146162275),(726,7896044216647773003834),(775,1441214007192444960),(789,8265069173412978876431),(790,113813011112078),(791,8265123216607433457694),(792,12618036867212570648598),(793,1058459725644046478),(794,1360149213027319846),(796,129758144053347),(797,3758489632),(799,190221686366295),(801,1080992567254687822),(802,129207382008015),(803,1499193),(805,13651612981694099316791),(807,3547423),(808,1058448728514674830),(809,11142297321521979711530),(810,1441214006924009504),(811,62129386946608),(814,1053962166686457949),(816,936862535504150543),(817,12765628837499559862301),(818,16644964449),(819,1117021362930966571),(820,10552181678238582693913),(821,3959873578),(822,8855364983772758269967),(823,1044962122311065775),(825,96217938993297),(826,123155906756641),(828,3481903),(837,62126165450784),(838,927827291655610446),(842,63777782030386),(843,1040432130981970062),(845,481935193746825247),(847,4026990624),(848,62129588371516),(849,1053929181136314398),(850,1053968771675086944),(852,486447589735653418),(853,1585320401255989280),(856,2147737614),(857,102814941192225),(858,1085481322938507406),(859,12987016787981905428497),(862,6862832853051513225232),(863,235307769757728),(865,123705729720462),(866,1058448728581857422),(869,53332421509152),(871,104580717454789898750582814),(873,53331682918429),(875,463919145969901590),(877,1657386792460615727),(880,12282405017),(881,508965588275159088),(883,1080977165501472815),(885,1058466322915647686),(886,6715263390866586460175),(888,53332421525578),(889,53332421574688),(890,175925618802717),(892,1630365194696540234),(893,87421711687822),(894,15503909071),(895,190222021910602),(896,12483526717),(897,981897974974750798),(898,114363101986891),(900,102814940667934),(902,15100788766),(903,12322906976431257542670),(908,123155772538913),(909,1053968769124950074),(910,1058460275534569670),(911,8707921672962785788108),(913,127008090284239),(915,508960090381312032),(919,1080993118353457354),(923,15906595021),(929,1711431637659377756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2518805,get4 s2518805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2518805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4fa0aec0510441 0x4fe1bb872305ce 0x11a0ccc15d0645 0x3ac30341e185de) (w 0x7ae0f185f881d7 0x144026838303fd 0xa40b2829283df 0xd1c20e8323030a)) (q (w 0x19141868428830b 0x1bfa0fac6eb04fa 0x16bc058827d05fa 0x7fe15886f083ef) (w 0x16bc27b82530b75 0x13c4129855a8423 0x4a41aa42218a9e 0xb74143832d03f2))) (q (q (w 0x8fc213422785be 0x8d6178813e8467 0x13dc29482910da5 0x43c04942538b76) (w 0x4460888092821f 0x24a01cc1310071 0x51c04941438286 0x5260a48092828f)) (q (w 0x24a06fc0df0125 0x50404940318062 0xde01b80928283 0x24a0adc15b0125) (w 0x3b40494257857a 0x9c609884d081db 0x24a123c2470125 0x1a5c049427f8ca2)))) (q (q (q (w 0xa1624280928507 0x24a144c66f0125 0x12c4049415f82be 0x4c609882068537) (w 0x24a103c4590125 0x1b1404940db81b6 0xa9e33980928547 0x24a0d2c1a50125)) (q (w 0x4ac049412f825e 0x38e07180928257 0x24a062c0c50125 0xf404940f181e2) (w 0x9b61368092807b 0x24a0b1c1630125 0x7dc04941a18342 0xd601a809283ef))) (q (q (w 0x5a049c019002d 0x42ae42ad8c7e 0x2a605481828567 0x60a15ec1c100a5) (w 0xcc37d42c18112 0xa9e15380968067 0xa9c162c0610e31 0x193c2348546854f)) (q (w 0xb4e00b82c7868a 0x113432980130245 0xf7a009c5630b6e 0x4a091c36d06ce) (w 0x544244808d0326 0x11ac2d985bb0196 0x4e1a2844f015a 0x2c40ed82b505fd))))) (q (q (q (q (w 0x13dc03482570136 0x18ec0e58529038e 0x16cc2b186f502d6 0x144a034c0ad08d6) (w 0xb4c0348197013e 0x8e42d88547016e 0x18429440698b76 0x27e056846b0dea)) (q (w 0x2a412980af0305 0x2bc03781be815f 0x1a404f81970a26 0x242034c1d10b62) (w 0x4c048c179074a 0xe942ad40138742 0x4e0098068813f 0x1a604983e101e5))) (q (q (w 0x2be009820b082d 0x38a058c06107ad 0x82c05840e3806e 0x8e42038013015e) (w 0x2be11985508027 0x4ce1d281330bf9 0x286050806100a5 0x4c0b5c4050471)) (q (w 0x75409a80d48027 0x48c05d843b0cd6 0xd1c22b84cd00ae 0x10ea02bc169068a) (w 0x15e0b4805703a6 0x1ec0cc801d0469 0xfea03dc2390026 0xd1c26683df0596)))) (q (q (q (w 0x3560f882d48177 0x48e2d880b70a8d 0xb1a06ac0d50471 0x3e43354199882e) (w 0x1bc105819883a7 0x35606a81d5802e 0x7520edc4170245 0x354121830b04b6)) (q (w 0x19429442538026 0x16c42d58123057e 0x75400c81d30b76 0x35412183b504a6) (w 0x8e420280d50e6e 0x16c40ff85ae81ab 0x2240c1806883a7 0x26c15441d583a2))) (q (q (w 0xe741c2827304f6 0xba405d83e507e2 0xebc289835b0556 0x74c15882290096) (w 0x125c0ea85b10b5e 0x5c1e480d50696 0x12e11c801300c6 0x16c205dc0b1082d)) (q (w 0x7560e881bf837e 0x90e02581ff81aa 0x17ca058c0b103b5 0x24c38f864b0142) (w 0x3541a384cd00d2 0x12c12180b10792 0x151c0ae83308097 0x144c0ee87010152)))))) (q (q (q (q (q (w 0x55c256819708e6 0xc4c108829101ee 0x16ec2d885af09ee 0x95c0e880698026) (w 0x272050c0d50096 0x28428780a30152 0x2c2025c04b04ae 0x12c0ea809d8416)) (q (w 0x1ec128404b81aa 0xddc0bc85af0a8e 0x1ee13080910026 0xa4427b86bd0df5) (w 0x16bc24486cb0e02 0x1e603c82610b76 0x1ec03c83a5035d 0x10ac2d740798a3e))) (q (q (w 0x1e402b80930b62 0xe6203dc1d500f3 0x112425c837901a6 0xf0416f83b706de) (w 0x10fc19086570456 0x74c0a883130a0e 0x16c42d785ab010a 0x24c1e380570b76)) (q (w 0x113c266807b0032 0xd141a384a5098a 0xe840258079015a 0x101406a801306ee) (w 0x61c0cc404b8472 0x81c1858017061a 0xf1409683b900c6 0x8e40098245076a)))) (q (q (q (w 0x151a02bc04b021e 0x95c103806304a2 0x5e42d7806902b6 0x98411c801306ee) (w 0x74402b804b021e 0xde41fa825880af 0x113c26684450432 0xd141a38413098a)) (q (w 0x12240c98195015a 0x16cc2dd868b02a2 0x4c1bb83a10ac6 0x1a61d283028027) (w 0x1e4098835b0026 0x1014025811700ae 0x84c11e40138472 0x7fa02bc48706e6))) (q (q (w 0x4e11c84050026 0x143c136809b09b9 0x12c05d80e3021e 0x101403c404b8026) (w 0x12e06a82390096 0x101c025809d0025 0x26c07640138472 0xfdc0ba80f909ee)) (q (w 0x16dc2dc85bb0b62 0x4c05684c502f2 0x7440ed404b83a2 0x82c05d404b8096) (w 0xc4076404b8096 0x5d41fb84f701f2 0x16dc2dc85bb0b62 0x4c05684c502f2))))) (q (q (q (q (w 0x21a03cc1d10096 0xbcc199407b8112 0xf6403d801d0062 0xd1c266834b091a) (w 0x60c03781690032 0x12c03c80890176 0x71c1cf404b8026 0x1ee1a0861e80f3)) (q (w 0x12a048c4070001 0x9d42d5404b8086 0x8a4132827d003a 0x1be436d813d03e6) (w 0x16e42dd80d708ce 0x2b426285b70e36 0xd1c25a8345089e 0x12c0098349097e))) (q (q (w 0x12e1a28423060a 0xb8409f86690a25 0x12c1b185470246 0x16c400983450c9e) (w 0xc60188096813b 0x76c0fd809d01fd 0x4c1a2864f06c6 0x101c02585470002)) (q (w 0xd0a04bc5470002 0x74404b409d8436 0x1bc0fb81be812f 0x25c1a5849f0b62) (w 0x151a04bc20b069a 0x25c10580bb0122 0x24402182a68123 0x2f40734091812e)))) (q (q (q (w 0xeec0e48218812f 0x195424481930143 0x158c2dc85bb02a2 0x1314235804b06ee) (w 0x7440098091015a 0x114c01984f68097 0x105c2d883d7014e 0x4c04881510096)) (q (w 0x3aa019c34d0b76 0x244009804b064e 0x4e021803302d2 0x64c0e484c50431) (w 0x5443458489015a 0x193c00f80808067 0x5ac009401f868a 0x433285508027))) (q (q (w 0x18415e869e8087 0x62433281910b62 0x10e0098043008a 0x156c2a382cf0aa1) (w 0x166418987268097 0x4c2c885a50b36 0x28e00980448123 0x2461b085430121)) (q (w 0x33c087858309b9 0x8b42fe40a78106 0x2a600e809b0202 0x12c0548361014d) (w 0x10c1b085430342 0x58c05c40a78122 0x1840c481a3033e 0x29c01b8091010e))))))) (q (q (q (q (q (q (w 0x3940da40918086 0x15842a281450386 0x168423085a30b3a 0xd1c25a80130b22) (w 0x29e00980450122 0x137413b814b0115 0x3e411484f70136 0xeec1fb86f902ea)) (q (w 0x16ec2db85b10e36 0x12fc05684c50b72 0x244053814f0692 0x17ec0ba84fc8117) (w 0xc3420884e08123 0x161a053c2450616 0x10340ab84ad08e6 0xc34053809b09ea))) (q (q (w 0x166c2d282450616 0x41c0be84e2814f 0x11ac0e183570e4e 0x158405385a3015a) (w 0x23c2cd85a50b3a 0x29c1288598814f 0x164404785450e46 0xddc02182610026)) (q (w 0x67c27d40a78116 0x6841418147024a 0x6cc05340a981be 0x2a405180a78116) (w 0x10c04580a7006e 0x26c37081628087 0x21a045c50f0cea 0x22404580878062)))) (q (q (q (w 0x22e009804302de 0x1374370826d019d 0x87411483fd01f2 0x143c33a84830136) (w 0x143c04d815f0032 0x5bc04580eb0582 0x13ea045c0130086 0x19d404d8163033a)) (q (w 0x21e04480870a1e 0x5bc04380350a1d 0xc41e940358026 0x22c06f8087006a) (w 0xc6009804302de 0xeb201ac2b3080e 0xdc01886c300de 0xc60188407006a))) (q (q (w 0x151201ac3870829 0x11400980310046 0x101415940238026 0x64412640378062) (w 0x8c0c480610087 0xb041594023806e 0x8e01884050046 0x5bc018c3a50b49)) (q (w 0xde01180130b22 0x1162ad83a50a8d 0x47c17c40878002 0x11bc25583150752) (w 0xd2c254842d0382 0x18429f80ad08d6 0x182c30c85750bfe 0x22e15985bd00de))))) (q (q (q (q (w 0x29e011827104dd 0x1a2c22781bd000d 0x1e0a883450912 0x8c00983a50b21) (w 0xaca054c0130b4a 0x127c35f40b180de 0x2ee08180068173 0x18042b586070c12)) (q (w 0x2e427740d38026 0x2c42ff80610a7e 0x22c03880170386 0x4c2d380a70b7a) (w 0x1c12440b98566 0x18642ba80b90cce 0xddc01180130b7a 0xb92045c08b014e))) (q (q (w 0x24c03085ff07ba 0x22e159808b0162 0xdc201bc037080a 0x8a43788375056e) (w 0x1b2c10b827d04ee 0x942d985630de6 0x1ac412a801d0052 0x16c42d78151015a)) (q (w 0xd8409885bb0a8e 0x4c409940a78046 0x29c025802306c2 0x29e01183610262) (w 0x16bc35880290475 0x9842b185470b62 0x115420040b18046 0x1bac00e82050316)))) (q (q (q (w 0x9f4210846b04ee 0x147c214834b015a 0xc0c186825b002e 0x29c01182450616) (w 0x90414c80388173 0x2c400b8063046a 0x29c1d0808b0046 0x4cc01140398172)) (q (w 0xe404f80390172 0xe604584070046 0x17c14f871d0199 0x22402d805d001e) (w 0x68c28780b50032 0xd6c1fd400f8cea 0xee41f982290766 0x3e407d8219098e))) (q (q (w 0x76424e84c502ce 0x2b421d80d905ca 0x15ac30481510692 0xac41bb80230132) (w 0x24c24880f30386 0xdc045800f082e 0x1324172400f8072 0x24c007805b8aa2)) (q (w 0x101c01c849101e6 0xa4149400f8116 0x1c6c35880e507ee 0x12d42d985b90b6e) (w 0x1a2c244816d068e 0x11401183a50046 0xe6181800f0046 0xa3406183e706dd)))))) (q (q (q (q (q (w 0xc4c07e8437072a 0x1b6c244816d01ca 0x32c2d783f70776 0x16e42dd85b70e36) (w 0x12d409980970b66 0xd1c28f84c5089e 0x8c00780ad068a 0x28201cc0390096)) (q (w 0x544345804582da 0xddc2dc85bb0a1a 0x25c05684c508d6 0x12e0118345089e) (w 0x1a02ec0690045 0x5440d683ff09be 0x13141bb80230026 0xffc2fe4007815a))) (q (q (w 0x34c02e80070c2a 0x113c04b83770096 0x3c01c8023068a 0x2ec2ac4007806e) (w 0x151c2a085530ab6 0x4c01c8377000e 0x22c2038023001e 0x105c06e8022800f)) (q (w 0x101c003800f01c2 0x1e04584050116 0x3e00980310b21 0x6bc018c6470d15) (w 0x101400380a90046 0x101c13340238116 0x1e04580070046 0x4c2a280b70b35)))) (q (q (q (w 0xb8c20c4023800e 0xc740aa815300ae 0x1b2c245845f0572 0xd241c6842906ae) (w 0x15440e18287069e 0x15042a9854b0ab6 0xe840038123004e 0x5c404e40378046)) (q (w 0x154c2a084db014a 0x107c2ad8155050e 0x48c0f681c3065e 0x15442a582870ab2) (w 0x1c01b80270ab6 0x9e05180238046 0x6cc01bc0070419 0x1943464039804e))) (q (q (w 0x18429c404b8e06 0x12c36586d3044e 0x1314252838d0852 0x15e1a5848d015a) (w 0xa1c042804b0e4d 0x16b202ec023000e 0xe3402b80bf05ea 0x1c056846b00ba)) (q (w 0xe8401c80170046 0xb5201cc0270cca 0xdc27d828907de 0xe41b18665004e) (w 0x1c025842880bf 0x5c2025c02300ba 0x15c371834302aa 0x136c196812905be))))) (q (q (q (q (w 0x12d402582870182 0x2b41a384a5098a 0xd8c02f8017034a 0x9c01180070072) (w 0x182c01cc023035e 0x4c01c859b007a 0xc401340398046 0x116c0cd40278072)) (q (w 0xa7409083b7072e 0x95414384db0cae 0x6b4345848902da 0xe60a880ad098a) (w 0x8e0118027035d 0xefc00e86c30a7d 0x178c28481570516 0x16f43108285000e))) (q (q (w 0xacc0118037002e 0x8c20382b3035e 0x1a007c00f000f 0x101c0114027810e) (w 0x3a013c027006f 0x9c0d780070062 0x156c2208546800f 0x1c00080130a8a)) (q (w 0x18402184fa801f 0x101c00780a3000e 0xe942de40078046 0x6bc2ad4007800e) (w 0x601b8001000e 0xacc03780610759 0x5bc2598674800f 0x101c00380130002)))) (q (q (q (w 0x12cc162400f800e 0x3c203801302de 0x1a000c001000e 0x6ac000c001080a) (w 0x41b0812e800f 0x4e1fb8620801f 0x80c02040238c4e 0xfe403b40278c0a)) (q (w 0x3bc28284430d6e 0xde05684c5094a 0x2013c0270c0d 0x1cc000403d8222) (w 0x10e03580008083 0x2025c06d0001 0x6e4000405780ce 0x17e003810a80bb))) (q (q (w 0x2030c0070211 0x9fc0004063848e 0x19e003832880cb 0x2034c00706f1) (w 0x1acc000406b8536 0x1be06d800080db 0x2039c2a30001 0x4bc00040858e12)) (q (w 0x2261078000810f 0x142a045c12b0001 0x3140004099800e 0x276003825c8003) (w 0x1882003c00700f1 0x11cc0ee40798b1e 0x2860b080f0813f 0xd2051c1bb00b9)))))))) (q (q (q (q (q (q (q (w 0x6600c850f0136 0x176201ac3f70b41 0xf42c240a58252 0x15c05a40a781f2) (w 0x2c61b080628153 0xd4c24f84c70aed 0x4205bc0170696 0xc19d824b076e)) (q (w 0x15dc02785610b4a 0x1fc2348081002a 0xd143278017016e 0x13341e380ad094a) (w 0x98c0764003868e 0x17ec1fb801181f2 0xd1432785fd0bf2 0x1c1200ac361010e))) (q (q (w 0x1a8c13e83a70136 0x18bc2ac81ed0442 0x130405684a50aae 0x13e1b08087069e) (w 0x13c00a81e30005 0x18200ac2610082 0xe5408c8371088a 0xfdc1dd86e30636)) (q (w 0x17ec0e2832d0092 0x17542fa85fd0bf2 0x131425283450c9e 0xe5c006404f815a) (w 0x46c0b983e700ce 0x127c0db804e801b 0x21c1a2834b0c9e 0x10400a83610466)))) (q (q (q (w 0x44013401580da 0x3c1a2864f0aa2 0x7cc0bb4011802a 0x186049809b082a) (w 0x120410b828101e9 0x163425186d708f2 0x181c28780610bae 0x440498051001e)) (q (w 0x1814300856b0be6 0x542cd86090aa2 0xf4045400f8082 0x104058800f080a) (w 0x1b2c03e81cc8023 0x22c03c862501f2 0x10400885ff0112 0x3c1e1800f080a))) (q (q (w 0x3c00080a10a1e 0x12404e40018022 0x178c31280790056 0xd3c26083450c9e) (w 0x157400ac5a70bfe 0x101400880010082 0x14414a400f801e 0x3cc06480850696)) (q (w 0x3c049816f0906 0x18a000c0410002 0x1041b0803d0116 0x460f98390801f) (w 0x18843128415031e 0x4020800f0112 0x198c02b853e8057 0x127c2ff85e30c4a))))) (q (q (q (q (w 0xac00780410696 0x1014043400f8c16 0x9ec00881488057 0xfdc04d822901f2) (w 0x17ec1ae80910df2 0x13ac22140118bf2 0xe041b982ff072e 0x63437880d1055e)) (q (w 0x9e40cf822903e6 0xa3414780cf04ee 0x15404d806b04fa 0x184432e80370852) (w 0x11cc0d085710c3a 0x4425b84d7068a 0x2b4262834f0982 0xde1b0802b00de))) (q (q (w 0x26c0358083019d 0xa3c00640618342 0x1a843a18237045e 0xc4c37c86cb07ee) (w 0x130425b80ad09ae 0x1402006c35d069e 0x184006836b00ee 0x2b426282610586)) (q (w 0xf1c215800c80cf 0xd1c266826100ce 0x13141a784c10022 0xd84015806f015a) (w 0x86431d400d806e 0x1540e483e705fe 0x1b2c1dd86a10e86 0x342b7860d0626)))) (q (q (q (w 0x135c2608011006e 0x2b41a78473098a 0xd84015806f068a 0xd840158019080a) (w 0x360208001001e 0x72c22180e5000d 0x9c1a784b702ae 0x1a9400f860100de)) (q (w 0x18427f84050c0a 0x10400c800d0aa2 0x400783610056 0x18c41a881de800f) (w 0x17b4143857903f2 0x15c430e85fb0bbe 0xd2c24b848d094a 0x3605684c5014a))) (q (q (w 0x4611981e3009d 0x662e987030c7d 0xb340e7800906e9 0xce4024832d0e1e) (w 0x29400c828709b6 0x1314246849f0982 0x34027864f094a 0x2b41a5834f0022)) (q (w 0x1040378233068a 0x3c1b0802b000e 0x7f404e40018002 0x2004c23106ba) (w 0x212000c00f080a 0x3ac07980c90d36 0x124004400d8126 0xd3c210848d0982)))))) (q (q (q (q (q (w 0x17cc30385d70696 0x3400085510c0a 0x1041b0802b000e 0x1892000c04b001e) (w 0x102404340078046 0xfdc2ac400986c2 0x3e4003400d8aae 0xfdc2fd40078012)) (q (w 0x1c000400f8bf2 0x17f2003c0010812 0x7b4354400f801e 0x462ac854b0a9e) (w 0x662d180350b49 0x5a006c00d0ab5 0xd4c23480470166 0x641a584210002))) (q (q (w 0x3e400680f9007a 0x7e0008409007a 0x22a004c0090001 0x2c400a401f803e) (w 0x562ae8041003e 0x7e1a980510715 0x22a009c0130605 0x1024312801301f2)) (q (w 0x31c1fb84708027 0xb440f984150136 0xd2c02882b1092e 0x24c312800d001e) (w 0x4c20480f902de 0x22c00080150012 0x3e021826a801b 0x127c00781e50d9d)))) (q (q (q (w 0x5404980010696 0x42038009001a 0x620380008013 0xd4a004c04b0011) (w 0xd2c2108081000a 0x157402b824e800b 0x1c05181d6801b 0x15c02940078012)) (q (w 0x1e00680068013 0x1084040801d0291 0x4003400d8696 0x50420a40018096) (w 0x1e01e82090226 0x16542cc82f70a4d 0xc64172400f8b46 0x69c00ac54f0027))) (q (q (w 0x5c02b804100a6 0xf41b1800102b2 0x29c0f083528047 0xb6c04781e70022) (w 0x3e402b805305aa 0x46020803d0046 0x4400b84770d9d 0xd2c210849f0082)) (q (w 0x452008c03d0046 0x10402b80530026 0x4600880138126 0x10cc24e863f0bfd) (w 0x5c23185a708d2 0x1c02b84090aba 0x4401e83630002 0x11ec02c40078082))))) (q (q (q (q (w 0x102402b846305aa 0x1c0208011007a 0x8c16480168047 0x1e01e8041000e) (w 0x4400384090151 0xb62008c08b000f 0x157400680238712 0x104003801100c6)) (q (w 0x5c00f840a801b 0x14a006c55d001a 0x13740a58057024e 0x10840038081003a) (w 0x15c290401f8696 0x15642a7854b05ee 0x7e0208011003e 0x58401d400d801a))) (q (q (w 0xb641c481490286 0x224039402780c6 0x17fc231863e8057 0x12840dd809e806b) (w 0x52c204803500ba 0x15c01380170056 0x1c00680110082 0x40d98013003e)) (q (w 0x36234838a800f 0x3600680150a41 0xb942a780030be5 0x1084006801708c6) (w 0x10437e80170696 0xe000826100ae 0x153c2908319052d 0x740118064801b)))) (q (q (q (w 0x461a584210102 0x4424e82ad0aed 0x21c057834906a6 0x88a008c40708c6) (w 0x118c02c842903c6 0x342348017080e 0x3c1a58421093e 0xc02080570022)) (q (w 0x101c05a4003800e 0x1014003800300ae 0x12c00081b3000e 0x46c00d80688003) (w 0x47400d80988007 0x1d418f8352800f 0x111402f400d82a2 0x46330854a801f))) (q (q (w 0x4e0b281930301 0x3a4082833b0735 0xc8c22681a9009a 0xd3c25b80d706fe) (w 0xb435a85e2802b 0x5428481f3003a 0x1e431282fb08ce 0xd3c25b83cb0aea)) (q (w 0x3e0078412802b 0x19540ca80030c69 0x7ba001c1510912 0x7bc0c2401b842a) (w 0x41405e83970836 0x12dc017821506d2 0x7e06b8425069e 0x46c00f8025001d))))))) (q (q (q (q (q (q (w 0x65431a86b1035a 0x5442448655012e 0x19e405684c508d6 0x4e2007c0d7069e) (w 0x1a200fc34f0cf2 0x842844023888e 0x9e20285e28043 0x8a42ff840906f9)) (q (w 0x8415284e104ee 0x127c358801d080a 0x106c01380010696 0x1a010c25f0002) (w 0xcc006808d038e 0x15bc306861f0912 0x1e056846b0742 0xb9c12082010575))) (q (q (w 0x3617882d503e2 0xe3c0e481510045 0x3404b81e90c4e 0x741a786790742) (w 0x108423480170102 0x3600080d70696 0x183c0a8808d0449 0x19b42ec85650026)) (q (w 0x9400380d7001a 0xd8420d80050102 0x2b4235834b0842 0xd1c20e834f0cf2) (w 0xa003c0010042 0x155c2ad80d70026 0xe8400385410aa6 0xd3c33c80ad08d6)))) (q (q (q (w 0x40108347083a 0x1664150872e800f 0xe2c2a186330b36 0x1ac400e84bb0dda) (w 0xd2c24f80070a8a 0x1e1b080010042 0x2340c9817f0449 0x187c32a860f02a2)) (q (w 0xdfa006c56f0c1a 0x15cc03d84670036 0x6e06b834f096e 0x102402081eb0c09) (w 0x19e4056846b001a 0xd4c0008005069e 0x342028014801b 0xd2c2108469002e))) (q (q (w 0x3a00ac001000e 0x35c00a801b0026 0x11a40128017001a 0x108420d83530102) (w 0x1c1a3841d0696 0x9f4008400d8002 0x1b6c226822904ca 0x97c2ad81510df2)) (q (w 0x1a8c06b842503e6 0x131400685570ab2 0x1c1a784c1015a 0x5b4112400d8002) (w 0x12240a8813501ca 0x11ac2d280190caa 0x12d41a2844f015a 0x16742b08461068e))))) (q (q (q (q (w 0x2042d384050b42 0x193c0068545000a 0x160008007068a 0xf7a003c02d0bc5) (w 0x4ec0bd80f90c72 0x12241dc83f5003e 0x113c01981510d16 0x361a384cd068a)) (q (w 0x435885410ab6 0x1574202800506ee 0x64c19a400f8d62 0xcc34583c1032a) (w 0x15942ec83770cda 0x40028405005a 0x3c0008007001e 0x724055862a800f))) (q (q (w 0xddc3078151080e 0x1314000854b0a82 0xd14239866d0aba 0x10140028001015a) (w 0x1c2ae800f000e 0x15943218032800f 0xddc358802d0cda 0x3e0038001000a)) (q (w 0x400784050361 0x156c0f68032801f 0x4002801186ee 0x97c00780070a82) (w 0x140a68007801e 0x1bcc0fa854e801f 0x824391855105b6 0x74316401380e2)))) (q (q (q (w 0xddc200800d0316 0x41a284730a82 0x1c122800f000a 0x1a52006c00f0ab6) (w 0x71c1fa800302f6 0x11cc019860f0d16 0x342a78345089e 0x42ad80130a9a)) (q (w 0x154c2a0800706ee 0xe1d0800f000a 0xe001800f04bd 0xc00285410021) (w 0x3c12f8001001e 0x425d86b08007 0x149a003c0030a8a 0xd1423983ab0086))) (q (q (w 0x10ac2cc400d8002 0x1c3918017001a 0x10bc001808f000a 0x10e400185a50006) (w 0xfb416a40038006 0x16001840b0312 0x9542ea802908fd 0x54401f80390d62)) (q (w 0x1e1a584a9015a 0xc8c13480950219 0x1c33685e10c12 0x113c2668097078e) (w 0xd141a384210952 0x10400280170696 0xc1d0800102f2 0xb409b8344800b)))))) (q (q (q (q (w 0x3601880c6800f 0x2003c151000d 0x160018005001a 0x8fc2a083770241) (w 0x156c0a8854b0aa2 0x1600080050e1a 0x1400082710005 0x3600385e2800b)) (q (w 0x1a2c24484c50089 0x159437385df015a 0x40018377000e 0xf9c1b9400f800a) (w 0x3941de84eb097a 0xd7412a84b5051e 0xd1c3458489087a 0x15942eb85df015a))) (q (q (w 0x54400385dd0bb2 0x140008003001e 0x3e20d8000800f 0x101c003c0070bc2) (w 0x400680028023 0x1e00380c70022 0x40a886e30b01 0x152c2ad85590aba)) (q (w 0x162028005000e 0x2003c00f0bc6 0x142ae400d84e2 0x3e402e4005800e) (w 0x6ec0c680d10c6a 0x1e34584890322 0x3e304800b0bf9 0x2600083ab0011)))) (q (q (q (w 0x8d4020800f002d 0xddc358801d004a 0x113c04b840704c2 0x11cc00486150002) (w 0x41388405068a 0x2004c003000a 0xc40004007800e 0x1c06386088003)) (q (w 0x241a2844f0cca 0x1aac2ff40078006 0x1c8c10f82db0c16 0x3e204834b0952) (w 0x182c2ff849305c9 0x102400780170082 0x15d4005860a801f 0xd2c24f82b1066e))) (q (q (w 0x18942f884090bfe 0xd1c26683c706ee 0x3c13086fd0082 0x3400280070012) (w 0x42ad40058006 0x1412f8003000a 0x2001c24f0003 0x15c00140058922)) (w 0xc02d854e8007 0x101c00280010126 0x2580030aba 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h55 h57 h59 h60 h61 h62 h73 h77 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518805 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1769,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4133⟩,⟨(R (R Z748 u13 13) u31 31),Z2014,Z3642,(R (R Z748 u13 13) u31 31)⟩,⟨Z1037,Z2276,Z3910,Z1037⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z4024,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z308,(R u98 Z1828 98),Z3337,(R Z4156 u60 60)⟩,⟨(R u32 Z793 32),Z2045,Z3741,(R u32 Z793 32)⟩,⟨(R u18 Z1094 18),Z2356,Z3940,(R u18 Z1094 18)⟩,⟨Z1429,Z2700,Z4044,Z1429⟩⟩,⟨⟨Z402,Z1881,Z3496,Z402⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3806,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,Z2446,Z3961,Z1167⟩,⟨(R u32 Z1503 32),(R u62 Z2768 62),Z4081,(R u32 Z1503 32)⟩⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z1958,Z3593,(R u77 (R u73 Z645 73) 77)⟩,⟨(R (R Z966 u67 67) u81 81),Z2230,Z3881,(R (R Z966 u67 67) u81 81)⟩,⟨Z1218,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3983,Z1218⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4110,(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1789,(R u128 (R u127 Z3298 127) 128),Z4137⟩,⟨Z777,Z2020,Z3680,Z777⟩,⟨Z1044,(R (R Z2302 u13 13) u61 61),(R Z3916 u60 60),Z1044⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u95 95) u123 123),Z2636,Z4028,(R (R (R (R Z1390 u75 75) u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z317,Z1852,Z3417,Z317⟩,⟨Z804,Z2063,Z3762,Z804⟩,⟨(R u82 Z1109 82),Z2364,Z3945,(R u82 Z1109 82)⟩,⟨(R Z1446 u96 96),(R (R Z2722 u55 55) u61 61),Z4051,(R Z1446 u96 96)⟩⟩,⟨⟨Z519,(R (R Z1903 u69 69) u97 97),Z3525,Z519⟩,⟨(R u82 Z910 82),Z2179,Z3830,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2459 u64 64),Z3967,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z2805 u126 126),Z4088,(R u62 (R u32 Z1515 32) 62)⟩⟩,⟨⟨(R u77 (R u73 Z651 73) 77),(R Z1982 u55 55),Z3613,(R u77 (R u73 Z651 73) 77)⟩,⟨(R u18 Z983 18),Z2253,Z3885,(R u18 Z983 18)⟩,⟨(R u57 Z1248 57),(R u34 (R u18 Z2557 18) 34),Z3997,(R u57 Z1248 57)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u62 (R u57 Z2972 57) 62),Z4116,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u34 Z1800 34),Z3319,Z4143⟩,⟨(R u32 Z783 32),Z2031,Z3691,(R u32 Z783 32)⟩,⟨Z1064,Z2331,Z3923,Z1064⟩,⟨Z1394,(R (R Z2646 u119 119) u123 123),Z4034,Z1394⟩⟩,⟨⟨Z334,Z1866,Z3460,Z334⟩,⟨Z810,(R u57 Z2076 57),Z3774,Z810⟩,⟨Z1129,(R u63 Z2392 63),Z3951,Z1129⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z4056,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z531,(R u34 Z1916 34),Z3546,Z531⟩,⟨Z917,(R Z2196 u59 59),Z3861,Z917⟩,⟨(R u32 Z1191 32),(R u128 Z2473 128),Z3972,(R u32 Z1191 32)⟩,⟨(R u32 Z1617 32),(R (R Z2881 u55 55) u64 64),(R Z4099 u60 60),(R u32 Z1617 32)⟩⟩,⟨⟨(R u77 Z660 77),Z1991,Z3618,(R u77 Z660 77)⟩,⟨(R u82 Z1000 82),Z2257,Z3897,(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2583 82) 98),Z4007,(R u18 Z1303 18)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3121 u123 123),(R Z4122 u60 60),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨Z289,(R u34 Z1811 34),Z3328,(R Z4149 u60 60)⟩,⟨(R u32 Z787 32),Z2041,Z3726,(R u32 Z787 32)⟩,⟨(R u18 Z1077 18),(R u62 Z2339 62),Z3931,(R u18 Z1077 18)⟩,⟨(R u32 Z1411 32),(R Z2671 u60 60),Z4040,(R u32 Z1411 32)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1874,Z3488,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z829 u96 96),(R u34 Z2128 34),Z3799,(R Z829 u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u63 Z2399 63),Z3955,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z2753,Z4060,(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨Z611,(R u98 Z1937 98),Z3582,Z611⟩,⟨Z941,(R (R (R (R Z2222 u75 75) u105 105) u111 111) u123 123),Z3874,Z941⟩,⟨Z1205,(R Z2483 u111 111),Z3976,Z1205⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u57 Z2921 57),Z4106,(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩,⟨⟨Z724,(R (R Z2009 u111 111) u119 119),Z3633,Z724⟩,⟨Z1023,Z2265,Z3906,Z1023⟩,⟨Z1341,Z2597,Z4018,Z1341⟩,⟨Z1763,(R u62 Z3197 62),Z4127,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1777,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4134⟩,⟨(R Z749 u31 31),Z2016,Z3644,(R Z749 u31 31)⟩,⟨Z1038,(R Z2297 u61 61),Z3912,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z4025,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z309,(R u98 Z1829 98),Z3339,Z4158⟩,⟨(R u32 Z794 32),Z2046,Z3756,(R u32 Z794 32)⟩,⟨(R u18 Z1095 18),Z2357,Z3941,(R u18 Z1095 18)⟩,⟨Z1430,Z2706,Z4045,Z1430⟩⟩,⟨⟨Z405,Z1886,Z3498,Z405⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2450,Z3963,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z2782,Z4083,(R u62 (R u32 Z1504 32) 62)⟩⟩,⟨⟨(R u77 Z647 77),Z1962,Z3594,(R u77 Z647 77)⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2247 u60 60),Z3882,(R (R Z967 u67 67) u81 81)⟩,⟨Z1236,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3985,Z1236⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4112 u60 60),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1794 u67 67) u97 97),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R Z4139 u60 60)⟩,⟨Z778,Z2021,Z3684,Z778⟩,⟨Z1048,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3918,Z1048⟩,⟨(R (R (R Z1391 u75 75) u89 89) u123 123),(R (R Z2641 u119 119) u123 123),Z4029,(R (R (R Z1391 u75 75) u89 89) u123 123)⟩⟩,⟨⟨Z318,Z1854,Z3451,Z318⟩,⟨Z805,Z2065,Z3763,Z805⟩,⟨(R u82 Z1113 82),(R u63 Z2385 63),Z3947,(R u82 Z1113 82)⟩,⟨Z1447,(R (R Z2724 u55 55) u61 61),Z4053,Z1447⟩⟩,⟨⟨Z522,(R u34 Z1906 34),Z3536,Z522⟩,⟨(R u82 Z912 82),(R Z2191 u59 59),Z3835,(R u82 Z912 82)⟩,⟨Z1182,(R Z2460 u64 64),Z3969,Z1182⟩,⟨(R u62 (R u32 Z1516 32) 62),Z2859,Z4091,(R u62 (R u32 Z1516 32) 62)⟩⟩,⟨⟨(R u77 Z654 77),(R Z1983 u55 55),Z3614,(R u77 Z654 77)⟩,⟨(R u18 Z985 18),Z2254,Z3886,(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z3999,(R u18 Z1290 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u128 Z3115 128),Z4117,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z1801 34),Z3321,Z4144⟩,⟨Z784,Z2034,Z3706,Z784⟩,⟨(R (R Z1070 u69 69) u81 81),(R u62 Z2332 62),Z3924,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u32 Z1395 32),Z2647,Z4036,(R u32 Z1395 32)⟩⟩,⟨⟨Z335,Z1867,Z3462,Z335⟩,⟨Z812,(R Z2086 u9 9),Z3784,Z812⟩,⟨Z1132,(R u63 Z2394 63),Z3952,Z1132⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),(R Z2749 u119 119),Z4057,(R (R (R Z1470 u13 13) u31 31) u61 61)⟩⟩,⟨⟨Z568,(R u34 Z1918 34),Z3574,Z568⟩,⟨Z922,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3866,Z922⟩,⟨(R u32 Z1197 32),(R u128 Z2478 128),Z3973,(R u32 Z1197 32)⟩,⟨(R u32 Z1618 32),(R (R Z2883 u55 55) u64 64),Z4103,(R u32 Z1618 32)⟩⟩,⟨⟨(R u77 (R u73 Z663 73) 77),(R (R Z2005 u111 111) u119 119),Z3619,(R u77 (R u73 Z663 73) 77)⟩,⟨(R u82 Z1007 82),Z2258,Z3900,(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),(R u98 (R u82 Z2586 82) 98),Z4009,(R u18 Z1306 18)⟩,⟨Z1746,(R u62 Z3194 62),Z4124,Z1746⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u34 Z1813 34),Z3331,(R Z4150 u60 60)⟩,⟨(R u32 Z789 32),Z2042,Z3733,(R u32 Z789 32)⟩,⟨(R u18 Z1081 18),(R u62 Z2341 62),Z3933,(R u18 Z1081 18)⟩,⟨(R Z1418 u60 60),(R Z2673 u60 60),Z4041,(R Z1418 u60 60)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1875,Z3489,(R (R Z348 u67 67) u69 69)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2131 34),Z3800,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2401 63),Z3956,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1500,(R u62 Z2755 62),Z4061,Z1500⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R u98 Z1942 98),Z3587,(R (R Z612 u74 74) u75 75)⟩,⟨Z948,Z2223,Z3875,Z948⟩,⟨Z1211,Z2488,Z3977,Z1211⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u57 Z2922 57),Z4107,(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩,⟨⟨Z729,(R (R Z2010 u111 111) u119 119),Z3635,Z729⟩,⟨Z1025,Z2267,Z3907,Z1025⟩,⟨Z1343,Z2598,Z4020,Z1343⟩,⟨Z1764,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4128,Z1764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1778,(R u128 (R u127 Z3295 127) 128),Z4135⟩,⟨(R (R Z750 u13 13) u31 31),Z2017,Z3661,(R (R Z750 u13 13) u31 31)⟩,⟨Z1039,(R (R Z2299 u13 13) u61 61),Z3913,Z1039⟩,⟨(R (R Z1367 u31 31) u59 59),Z2623,Z4026,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z314,(R u98 Z1836 98),Z3341,(R Z4160 u60 60)⟩,⟨(R u32 Z796 32),Z2047,Z3758,(R u32 Z796 32)⟩,⟨(R u82 Z1103 82),Z2359,Z3943,(R u82 Z1103 82)⟩,⟨Z1436,Z2719,Z4046,Z1436⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1892,Z3517,(R (R Z483 u2 2) u9 9)⟩,⟨(R u82 Z906 82),Z2172,Z3826,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2456 u64 64),Z3964,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u62 Z1510 62),Z2789,Z4085,(R u62 Z1510 62)⟩⟩,⟨⟨(R u77 Z648 77),Z1971,Z3595,(R u77 Z648 77)⟩,⟨(R u18 Z972 18),Z2250,Z3883,(R u18 Z972 18)⟩,⟨(R u57 Z1239 57),Z2541,Z3993,(R u57 Z1239 57)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2965,Z4114,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1795 u67 67) u97 97),Z3317,Z4141⟩,⟨(R u32 Z780 32),Z2025,Z3686,(R u32 Z780 32)⟩,⟨Z1051,Z2329,Z3919,Z1051⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4030,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z320,Z1855,Z3456,Z320⟩,⟨Z807,(R u57 Z2067 57),Z3764,Z807⟩,⟨(R u82 Z1115 82),(R u63 Z2388 63),Z3949,(R u82 Z1115 82)⟩,⟨Z1452,(R (R Z2726 u55 55) u61 61),Z4054,Z1452⟩⟩,⟨⟨Z529,(R u34 Z1910 34),Z3540,Z529⟩,⟨(R u82 Z914 82),(R Z2193 u59 59),Z3837,(R u82 Z914 82)⟩,⟨(R u32 Z1184 32),(R Z2461 u64 64),Z3970,(R u32 Z1184 32)⟩,⟨Z1534,Z2875,Z4093,Z1534⟩⟩,⟨⟨(R u77 (R u73 Z656 73) 77),(R Z1984 u55 55),Z3615,(R u77 (R u73 Z656 73) 77)⟩,⟨(R u82 Z997 82),Z2255,Z3895,(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2561 18) 34),Z4002,(R u18 Z1299 18)⟩,⟨(R u98 Z1735 98),(R u128 Z3116 128),Z4119,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z1802 34),Z3325,Z4145⟩,⟨(R u32 Z785 32),Z2039,Z3719,(R u32 Z785 32)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2333,Z3926,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 Z1399 32),Z2653,Z4038,(R u32 Z1399 32)⟩⟩,⟨⟨Z336,Z1868,Z3465,Z336⟩,⟨Z814,Z2117,Z3787,Z814⟩,⟨Z1141,(R u63 Z2396 63),Z3953,Z1141⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z4058,(R (R (R Z1471 u13 13) u31 31) u61 61)⟩⟩,⟨⟨Z581,(R u34 Z1922 34),Z3575,Z581⟩,⟨Z934,(R (R (R (R Z2219 u75 75) u105 105) u111 111) u123 123),Z3868,Z934⟩,⟨(R u32 Z1200 32),(R u128 Z2480 128),Z3974,(R u32 Z1200 32)⟩,⟨(R u32 Z1620 32),(R (R Z2884 u55 55) u64 64),Z4104,(R u32 Z1620 32)⟩⟩,⟨⟨(R Z694 u13 13),(R Z2006 u111 111),Z3620,(R Z694 u13 13)⟩,⟨(R u82 Z1010 82),Z2259,Z3901,(R u82 Z1010 82)⟩,⟨(R u18 Z1308 18),(R u98 (R u82 Z2587 82) 98),(R Z4013 u60 60),(R u18 Z1308 18)⟩,⟨Z1751,(R u62 Z3195 62),Z4125,Z1751⟩⟩⟩,⟨⟨⟨Z300,(R u98 Z1826 98),Z3333,Z4153⟩,⟨(R u32 Z791 32),Z2043,Z3735,(R u32 Z791 32)⟩,⟨(R u18 Z1083 18),(R u62 Z2343 62),Z3936,(R u18 Z1083 18)⟩,⟨Z1423,Z2681,Z4042,Z1423⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1877,Z3493,(R (R Z349 u67 67) u69 69)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2132 34),Z3801,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2402 63),Z3957,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1501 32),Z2757,(R Z4063 u60 60),(R u32 Z1501 32)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R u98 Z1943 98),Z3589,(R (R Z614 u74 74) u75 75)⟩,⟨Z952,Z2224,Z3879,Z952⟩,⟨Z1212,(R u57 Z2499 57),(R Z3979 u60 60),Z1212⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4108,(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u31 31),Z2011,Z3639,(R (R Z745 u13 13) u31 31)⟩,⟨Z1027,Z2269,Z3908,Z1027⟩,⟨Z1344,(R (R Z2615 u55 55) u59 59),Z4022,Z1344⟩,⟨Z1765,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4129,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1780,(R u128 (R u127 Z3296 127) 128),Z4136⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z2019,Z3670,(R (R (R Z775 u75 75) u95 95) u111 111)⟩,⟨Z1043,(R (R Z2300 u13 13) u61 61),Z3914,Z1043⟩,⟨(R (R (R Z1389 u89 89) u95 95) u123 123),Z2630,Z4027,(R (R (R Z1389 u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z315,(R u98 Z1839 98),Z3385,(R Z4163 u60 60)⟩,⟨(R u32 Z797 32),Z2051,Z3759,(R u32 Z797 32)⟩,⟨(R u82 Z1107 82),Z2362,Z3944,(R u82 Z1107 82)⟩,⟨Z1440,(R (R Z2721 u55 55) u61 61),(R Z4048 u60 60),Z1440⟩⟩,⟨⟨Z518,(R (R Z1900 u69 69) u97 97),Z3524,Z518⟩,⟨(R u82 Z909 82),Z2174,Z3829,(R u82 Z909 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2458 u64 64),Z3965,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z2804 u126 126),Z4087,(R u62 (R u32 Z1513 32) 62)⟩⟩,⟨⟨(R u77 (R u73 Z650 73) 77),(R Z1979 u55 55),Z3596,(R u77 (R u73 Z650 73) 77)⟩,⟨(R u18 Z981 18),Z2252,Z3884,(R u18 Z981 18)⟩,⟨(R u57 Z1242 57),(R u34 (R u18 Z2551 18) 34),Z3995,(R u57 Z1242 57)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u62 (R u57 Z2971 57) 62),Z4115,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1796 u67 67) u97 97),Z3318,Z4142⟩,⟨Z781,Z2028,Z3688,Z781⟩,⟨Z1053,Z2330,Z3922,Z1053⟩,⟨(R (R (R (R Z1393 u75 75) u89 89) u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z4032 u60 60),(R (R (R (R Z1393 u75 75) u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z323,Z1860,Z3458,Z323⟩,⟨Z808,(R u57 Z2070 57),Z3765,Z808⟩,⟨(R u82 Z1120 82),(R u63 Z2390 63),Z3950,(R u82 Z1120 82)⟩,⟨(R (R Z1468 u13 13) u31 31),(R (R Z2747 u119 119) u125 125),Z4055,(R (R Z1468 u13 13) u31 31)⟩⟩,⟨⟨Z530,(R u34 Z1911 34),Z3543,Z530⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2195 u59 59),Z3854,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1190 32),Z2472,Z3971,(R u32 Z1190 32)⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z2880 u55 55) u64 64),Z4095,(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z1985,Z3617,(R u77 (R u73 Z657 73) 77)⟩,⟨(R u82 Z998 82),Z2256,Z3896,(R u82 Z998 82)⟩,⟨(R u18 Z1302 18),(R u98 (R u82 Z2577 82) 98),Z4005,(R u18 Z1302 18)⟩,⟨(R u98 Z1739 98),Z3117,Z4120,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 Z1810 34),Z3327,Z4146⟩,⟨Z786,Z2040,Z3722,Z786⟩,⟨Z1076,(R u62 Z2335 62),Z3930,Z1076⟩,⟨(R u32 Z1400 32),Z2654,Z4039,(R u32 Z1400 32)⟩⟩,⟨⟨Z346,Z1872,Z3467,Z346⟩,⟨Z821,(R u34 Z2119 34),Z3789,Z821⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 Z2398 63),Z3954,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z4059,(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩,⟨⟨Z610,(R u98 Z1932 98),Z3579,Z610⟩,⟨Z935,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3873,Z935⟩,⟨(R u32 Z1202 32),(R u128 Z2481 128),Z3975,(R u32 Z1202 32)⟩,⟨(R u32 Z1623 32),(R Z2908 u119 119),Z4105,(R u32 Z1623 32)⟩⟩,⟨⟨(R Z695 u13 13),(R (R Z2008 u111 111) u119 119),Z3632,(R Z695 u13 13)⟩,⟨(R u82 Z1011 82),Z2262,Z3902,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),Z2594,Z4017,(R u82 Z1325 82)⟩,⟨Z1754,(R u62 Z3196 62),Z4126,Z1754⟩⟩⟩,⟨⟨⟨Z302,(R u98 Z1827 98),Z3335,Z4154⟩,⟨Z792,Z2044,Z3739,Z792⟩,⟨(R u18 Z1088 18),(R u62 Z2345 62),(R Z3938 u60 60),(R u18 Z1088 18)⟩,⟨Z1424,Z2699,Z4043,Z1424⟩⟩,⟨⟨Z353,Z1880,Z3495,Z353⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),Z3803,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1156,Z2435,(R Z3959 u60 60),Z1156⟩,⟨(R u32 Z1502 32),(R u62 Z2767 62),Z4079,(R u32 Z1502 32)⟩⟩,⟨⟨(R (R Z615 u74 74) u75 75),(R u98 Z1948 98),Z3591,(R (R Z615 u74 74) u75 75)⟩,⟨Z961,Z2228,Z3880,Z961⟩,⟨Z1214,Z2511,Z3981,Z1214⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4109,(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u31 31),Z2013,Z3641,(R (R Z747 u13 13) u31 31)⟩,⟨Z1032,Z2275,Z3909,Z1032⟩,⟨Z1349,(R (R Z2616 u55 55) u59 59),Z4023,Z1349⟩,⟨Z1768,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4131 u60 60),Z1768⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
