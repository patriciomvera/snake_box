import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (lf 155655) (lf 8855301943827363070096) (lf 123709890928797) (lf 3359055)) (node (lf 5570453523) (lf 33539064504349) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 53328528744465) (lf 1468213065706651654) (lf 68727597867061) (lf 11677319203)) (node (lf 102816082649227) (lf 1728595) (lf 3416479) (lf 868419))) (node (node (lf 1812062219) (lf 4094074901) (lf 1585320401323098192) (lf 3408225)) (node (lf 50029859659795) (lf 139100906021037) (lf 132507057627309) (lf 10469212184)) (node (lf 1400995) (lf 6107537483) (lf 2039929) (lf 16107462768)) (node (lf 12684992653) (lf 6241820693) (lf 3522847) (lf 136354072559706))) (node (node (lf 112710479093899) (lf 66524816023605) (lf 860261) (lf 3457387)) (node (lf 85837127663781805736280076) (lf 1441187618913452064) (lf 132506789224625) (lf 16912449560)) (node (lf 1026919682631073954) (lf 14832738507) (lf 16980599003) (lf 131953073193006)) (node (lf 1450033) (lf 51133398212635) (lf 3506479) (lf 16644874360))) (node (node (lf 11678113930) (lf 1414163272302936090) (lf 127558517047462) (lf 3252619)) (node (lf 18144022470681) (lf 1663171) (lf 138005152948403) (lf 286750)) (node (lf 11342766217) (lf 6510223433) (lf 139104127525053) (lf 12885450816)) (node (lf 132503030849705) (lf 53332555816989) (lf 3408193) (lf 132503030849705)))) (node (node (node (lf 1335435) (lf 12550840499) (lf 139103053717661) (lf 3539279)) (node (lf 29138736029715) (lf 68723839311925) (lf 1941613) (lf 102264245534736)) (node (lf 123705863938193) (lf 7047028807) (lf 136905641320629) (lf 12885426211)) (node (lf 3288703019) (lf 14698586323) (lf 3383707) (lf 16241279043))) (node (node (lf 11476770955) (lf 16443154611) (lf 12986944727638820388896) (lf 3514795)) (node (lf 50031738707979) (lf 106115557073053) (lf 1080994217999302828) (lf 12482723864)) (node (lf 368681) (lf 6107521035) (lf 8121032793) (lf 16644333688)) (node (lf 1433647) (lf 16443482325) (lf 3260709) (lf 15033253984))) (node (node (lf 1171471) (lf 11511308765289616048152) (lf 1908965) (lf 3244397)) (node (lf 121508719763613) (lf 106115288670369) (lf 1085498367650955440) (lf 102265050841116)) (node (lf 11745435815) (lf 14027432077) (lf 16846119099) (lf 105565599039546)) (node (lf 62125695688745) (lf 1558295504352788506) (lf 3309875) (lf 16241279082))) (node (node (lf 114909770817679) (lf 138001394393259) (lf 66528037642313) (lf 3424633)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 138005018599603) (lf 12885426206)) (node (lf 12416524425) (lf 7583965201) (lf 1139548160517701820) (lf 12885729344)) (node (lf 106114751766673) (lf 68725987057693) (lf 3547567) (lf 106114751766673)))) (node (node (node (lf 4764852231) (lf 1089973376486105250) (lf 9298167940976811344028) (lf 3342675)) (node (lf 10330573028833030774804) (lf 95509714816837451367415836) (lf 68726792478765) (lf 119856431841296)) (node (lf 123156108116112) (lf 14027399367) (lf 139104933028021) (lf 14630469667)) (node (lf 3288702989) (lf 1089990970819895490) (lf 3424531) (lf 16912449603))) (node (node (lf 13624270987) (lf 16443220149) (lf 15101296800) (lf 3309923)) (node (lf 120409073868939) (lf 139100905906333) (lf 1958063) (lf 14630469656)) (node (lf 1417379) (lf 119860459299010) (lf 66527500640313) (lf 105564793733166)) (node (lf 1360112928808026126) (lf 1728711) (lf 3211559) (lf 138553498501216))) (node (node (lf 3154255887) (lf 16711688377) (lf 15638225095) (lf 3408241)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 7852679219) (lf 119857237147676)) (node (lf 3288670247) (lf 8707854109071898132620) (lf 1711436585663037500) (lf 123157785346106)) (node (lf 62126769446957) (lf 990912328639266970) (lf 3391803) (lf 136355548954736))) (node (node (lf 6493974569610265067656) (lf 1126003273486450842) (lf 16175145161) (lf 3375485)) (node (lf 53328528793617) (lf 1679561) (lf 1126034063570387122) (lf 15033171998)) (node (lf 32438747504683) (lf 132505178579089) (lf 2048238) (lf 133053792796736)) (node (lf 132504104607913) (lf 139103322218715) (lf 3260741) (lf 132504104607913)))) (node (node (node (lf 40133852274697) (lf 7852171315) (lf 1843297) (lf 3490139)) (node (lf 32437539397651) (lf 139101174472891) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 352291) (lf 14027399305) (lf 9298262528114529304756) (lf 1876131)) (node (lf 15906218155) (lf 5704933397) (lf 3408159) (lf 15369715802))) (node (node (lf 7453250302387237781643) (lf 1466535) (lf 1859683) (lf 3309929)) (node (lf 119859250946186) (lf 9298023808193998979228) (lf 1657386792527724592) (lf 868376)) (node (lf 1876137) (lf 5436448781) (lf 136905574121656) (lf 123156980039726)) (node (lf 1071953480082866342) (lf 66526963769417) (lf 3244331) (lf 16108003440))) (node (node (lf 3154370575) (lf 1531963) (lf 16040878279) (lf 3539313)) (node (lf 1288047087694594062) (lf 614467) (lf 7718330419) (lf 131951865233436)) (node (lf 7046832169) (lf 183623408467982) (lf 139105067180221) (lf 131953878499386)) (node (lf 97318524526737) (lf 1810525) (lf 3277117) (lf 138555109113976))) (node (node (lf 7674638256168252833928) (lf 35738222026805) (lf 15638012073) (lf 3506557)) (node (lf 53328528777241) (lf 1876173) (lf 68727597867123) (lf 16107044894)) (node (lf 90068884532266470469812234) (lf 132506252353681) (lf 3260675) (lf 14631329882)) (node (lf 8855301943827497320616) (lf 139103053766861) (lf 3211591) (lf 8855301943827497320616))))) (node (node (node (node (lf 286727) (lf 1466419) (lf 139103322218701) (lf 3408207)) (node (lf 10109185075051814354963) (lf 68723570860085) (lf 1630362445917470762) (lf 9663922192)) (node (lf 53330676293657) (lf 1646791) (lf 112434528969722038816768052) (lf 11678277678)) (node (lf 783720904639398026) (lf 63228026200147) (lf 3482023) (lf 1597546))) (node (node (lf 5033287691) (lf 7852171285) (lf 1585320401323098144) (lf 3440993)) (node (lf 32437673615371) (lf 139100906021021) (lf 139104127393965) (lf 245784)) (node (lf 1466531) (lf 7181279307) (lf 8121131113) (lf 16241279011)) (node (lf 15906349229) (lf 14832804051) (lf 3178789) (lf 138553095848026))) (node (node (lf 112711552835723) (lf 35737953443865) (lf 893029) (lf 3506539)) (node (lf 103914654638235) (lf 1441187618913386528) (lf 1085498367919587536) (lf 10469228572)) (node (lf 1368103) (lf 15906480331) (lf 16980598971) (lf 133052584837166)) (node (lf 35737416622125) (lf 1558296054712647754) (lf 3522863) (lf 16912449637))) (node (node (lf 1187857) (lf 1414162721943142426) (lf 130857454583974) (lf 3277175)) (node (lf 18144022470673) (lf 1728707) (lf 134706483716307) (lf 1335326)) (node (lf 15637749927) (lf 7583965257) (lf 1139548161054703836) (lf 13087801408)) (node (lf 106114751783057) (lf 68725718605853) (lf 3473729) (lf 106114751783057)))) (node (node (node (lf 1597579) (lf 16308936883) (lf 139103053652125) (lf 3162451)) (node (lf 12080873621) (lf 35738221912093) (lf 68727060930667) (lf 105562780467216)) (node (lf 123708011454621) (lf 5973352521) (lf 139104664576213) (lf 12886237248)) (node (lf 4094009387) (lf 16309199059) (lf 3375377) (lf 16241942642))) (node (node (lf 13624254603) (lf 12685090997) (lf 123709890896033) (lf 3539297)) (node (lf 102814874558603) (lf 139101174472877) (lf 1135037413527748780) (lf 12885426200)) (node (lf 434217) (lf 7181262859) (lf 8121032761) (lf 16912449571)) (node (lf 1360113478899417126) (lf 14832803989) (lf 3309861) (lf 131956428636256))) (node (node (lf 1140973575) (lf 12953526453) (lf 1941733) (lf 3260781)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 1085497268139327664) (lf 105563585773596)) (node (lf 1384615) (lf 15906611405) (lf 1135045111048782010) (lf 12482797626)) (node (lf 35737416622097) (lf 121510733439179) (lf 3326259) (lf 16643981418))) (node (node (lf 114910844559503) (lf 102816351084699) (lf 66528037642281) (lf 3449251)) (node (lf 35736342749209) (lf 1646787) (lf 133605898215603) (lf 548894)) (node (lf 15637881001) (lf 62128917192721) (lf 9335178535360133824700) (lf 15369502784)) (node (lf 132504104607917) (lf 68725718556701) (lf 3178821) (lf 132504104607917)))) (node (node (node (lf 4765048839) (lf 1482805) (lf 9298167940976811278492) (lf 3359067)) (node (lf 1269787) (lf 106115557187765) (lf 68727060930637) (lf 123154966773776)) (node (lf 123158188531868) (lf 15638012103) (lf 136905641074869) (lf 14631067738)) (node (lf 7315365933) (lf 1744981) (lf 3424537) (lf 16913031292))) (node (node (lf 11476885643) (lf 12416606375) (lf 123709823778976) (lf 3342691)) (node (lf 102265051635850) (lf 7084401006900703232156) (lf 1974385) (lf 15033171992)) (node (lf 1482915) (lf 112163810721930) (lf 13872496542763149099064) (lf 11677491246)) (node (lf 97318524477583) (lf 1720518) (lf 3309863) (lf 868453))) (node (node (lf 2080497675) (lf 16711622825) (lf 16040927431) (lf 3457393)) (node (lf 8117414157133615890572) (lf 106115221553312) (lf 64329148555315) (lf 123155772080156)) (node (lf 3825541159) (lf 183623811153990) (lf 1711436585662906428) (lf 12483076154)) (node (lf 62126769446953) (lf 1126020867820241050) (lf 3473723) (lf 138554572243056))) (node (node (lf 7674638247921714299016) (lf 1126003273486385306) (lf 16175145129) (lf 3391869)) (node (lf 53330676293663) (lf 1745097) (lf 1099011914909499570) (lf 827422)) (node (lf 58827831894059) (lf 132506252353737) (lf 3162371) (lf 136352327729216)) (node (lf 132503030800529) (lf 123709890977949) (lf 3293509) (lf 132503030800529)))) (node (node (node (lf 110512261177481) (lf 4094107701) (lf 53332555800657) (lf 3539291)) (node (lf 50029725442067) (lf 103916399665309) (lf 110016824881924623227781164) (lf 133050571571216)) (node (lf 417827) (lf 15638012041) (lf 9298276040562678857908) (lf 868387)) (node (lf 12685025453) (lf 6241853525) (lf 3440927) (lf 14630600794))) (node (node (lf 86321394720907) (lf 12349489318) (lf 13060808269526108487714) (lf 3342697)) (node (lf 33537051025421) (lf 1581121) (lf 1657386792259289136) (lf 16107044888)) (node (lf 1482925) (lf 7315628109) (lf 16712106168) (lf 11677769774)) (node (lf 1071953480082866318) (lf 53332287234073) (lf 3359023) (lf 16241279077))) (node (node (lf 96216999387275) (lf 33539064422427) (lf 16040878247) (lf 3342709)) (node (lf 157232310509582) (lf 680003) (lf 7718199347) (lf 133051376877596)) (node (lf 7046897705) (lf 1712209) (lf 139104664527069) (lf 133053390143546)) (node (lf 132503030849709) (lf 53332555817045) (lf 3326269) (lf 132503030849709))) (node (node (lf 3422724115) (lf 35738222026797) (lf 136905372803273) (lf 3539325)) (node (lf 53328528777233) (lf 1876181) (lf 68727329415253) (lf 16241279006)) (node (lf 102816082665643) (lf 1080987069898653896) (lf 3293443) (lf 15033172035)) (node (lf 8855234388183685070992) (lf 121510733389981) (lf 3293511) (lf 8855234388183685070992))))) (node (node (node (node (lf 548871) (lf 63225878437907) (lf 123709890863261) (lf 3457359)) (node (lf 1220629) (lf 68723570860077) (lf 1630362445917274154) (lf 10939924496)) (node (lf 53330676293649) (lf 1646665) (lf 139104933028083) (lf 12482723875)) (node (lf 837764100167843978) (lf 63228026183699) (lf 3514795) (lf 16107044931))) (node (node (lf 9597722763) (lf 12416622771) (lf 1585320401323032608) (lf 3473761)) (node (lf 50031738740763) (lf 106115557138589) (lf 1135039063399366860) (lf 1335320)) (node (lf 1859747) (lf 58829979623499) (lf 8121131097) (lf 16241680498)) (node (lf 15906218125) (lf 16443416787) (lf 3195173) (lf 15033213024))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 958565) (lf 3539307)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 1085498367919587504) (lf 10940022812)) (node (lf 1324080283297005574) (lf 14832771277) (lf 16846315739) (lf 136351119769646)) (node (lf 62125695688749) (lf 1558296054712647706) (lf 3162419) (lf 16913309820))) (node (node (lf 82209907429036952849072140) (lf 103916399648923) (lf 130857051930790) (lf 3309943)) (node (lf 35736342749213) (lf 1859779) (lf 134706483585203) (lf 11677319198)) (node (lf 12416589993) (lf 7584096337) (lf 1139548161054703804) (lf 119859653066816)) (node (lf 132504104607919) (lf 68725987057749) (lf 3506497) (lf 132504104607919)))) (node (node (node (lf 13020446858) (lf 133603213615283) (lf 9298167940976811344076) (lf 3277139)) (node (lf 14228553877) (lf 68723839311917) (lf 62129722712141) (lf 9664225296)) (node (lf 123708011454609) (lf 7047094345) (lf 139104664576181) (lf 1335363)) (node (lf 7315234859) (lf 133605361361107) (lf 3457297) (lf 16643981379))) (node (node (lf 10403045515) (lf 12416622741) (lf 15101296848) (lf 3162467)) (node (lf 120407060603019) (lf 139101174472861) (lf 1974511) (lf 548888)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 8120901689) (lf 16912769148)) (node (lf 1360113478899417102) (lf 16443416725) (lf 3326245) (lf 133055940280416))) (node (node (lf 25840603766799) (lf 16711622837) (lf 2007269) (lf 3285391)) (node (lf 8117414157133615939732) (lf 106115490054320) (lf 1990771) (lf 10469531676)) (node (lf 1433767) (lf 14832738445) (lf 2072701) (lf 13087752250)) (node (lf 62126769446959) (lf 138003407855819) (lf 3211577) (lf 16912449642))) (node (node (lf 114910844559501) (lf 846779546229620890) (lf 13282196222757233557544) (lf 3187075)) (node (lf 53328528793625) (lf 1679555) (lf 1126034063570518226) (lf 1597470)) (node (lf 15637749897) (lf 132506252353741) (lf 1139544861982818492) (lf 12885770304)) (node (lf 132503030833297) (lf 123709890978005) (lf 3195205) (lf 132503030833297)))) (node (node (node (lf 13745036271623) (lf 3825639475) (lf 9298154428528259072156) (lf 3391835)) (node (lf 32437673631771) (lf 106115557187757) (lf 68727060930605) (lf 15369109520)) (node (lf 123158188531856) (lf 13490512009) (lf 9298276040563618513076) (lf 15033172003)) (node (lf 11879686315) (lf 5973385299) (lf 3391773) (lf 123159932829786))) (node (node (lf 13624369291) (lf 1515699) (lf 15101198496) (lf 3178857)) (node (lf 119857237680266) (lf 9298023808194401697964) (lf 1657386792527921232) (lf 827416)) (node (lf 1417385) (lf 1679437) (lf 136905641238713) (lf 13087653934)) (node (lf 96218744414351) (lf 66526963769429) (lf 3326247) (lf 1876074))) (node (node (lf 2080497671) (lf 136902151184553) (lf 16040927399) (lf 3482023)) (node (lf 1288047087694594062) (lf 1597507) (lf 64329148424243) (lf 15369207836)) (node (lf 7046766631) (lf 183623811153934) (lf 1711436585126035516) (lf 15369453626)) (node (lf 62126769446929) (lf 1126020867820175514) (lf 3506491) (lf 136355683172466))) (node (node (lf 7674638256168252850316) (lf 1126002723126591642) (lf 16712016073) (lf 3416479)) (node (lf 18143888220177) (lf 1876169) (lf 1126033512673722546) (lf 1875998)) (node (lf 58827831861259) (lf 123709085524113) (lf 3187075) (lf 138551351017536)) (node (lf 132504104607889) (lf 139103053766869) (lf 3342661) (lf 132504104607889)))) (node (node (node (lf 13423149193) (lf 3825639445) (lf 53332555800609) (lf 3318163)) (node (lf 50031738724379) (lf 139100906021045) (lf 139104396091597) (lf 136349106503696)) (node (lf 811043) (lf 1044949476249747592) (lf 991347) (lf 1335402)) (node (lf 11879686285) (lf 7852466261) (lf 3473695) (lf 131956025983066))) (node (node (lf 95117487743115) (lf 1515577) (lf 1089996469384528034) (lf 3359083)) (node (lf 51129237069837) (lf 35738221944865) (lf 132507057856721) (lf 16241279000)) (node (lf 1876141) (lf 7315496973) (lf 16712007864) (lf 15369355310)) (node (lf 1071953480082833550) (lf 66526963769369) (lf 3408175) (lf 16242221170))) (node (node (lf 9664848010) (lf 1414163272303001642) (lf 130857454813382) (lf 3162487)) (node (lf 157232243359758) (lf 811075) (lf 63228563054643) (lf 136349911810076)) (node (lf 11879653543) (lf 6510223437) (lf 139104664527037) (lf 136351925076026)) (node (lf 106114751783081) (lf 53332555817037) (lf 3350935) (lf 106114751783081))) (node (node (lf 3422773267) (lf 35738222026781) (lf 136905372803241) (lf 3383707)) (node (lf 53330676293661) (lf 1026937276964864194) (lf 68727329415221) (lf 16643981342)) (node (lf 96218878664843) (lf 1008921229187940496) (lf 3326211) (lf 15033983072)) (node (lf 8855301943827497320592) (lf 139103053766813) (lf 3342663) (lf 8855301943827497320592))))) (node (node (node (node (lf 9518817198302440800262) (lf 11289920812058490978322) (lf 139103322218653) (lf 3490127)) (node (lf 15944596496403) (lf 68723570860061) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 106113677893777) (lf 5973286983) (lf 136905641320661) (lf 12483584058)) (node (lf 1417261) (lf 12470512450370236071954) (lf 3547567) (lf 16107724912))) (node (node (lf 10403029131) (lf 12685058227) (lf 1585320401054597152) (lf 3490145)) (node (lf 50031738707987) (lf 139101174472885) (lf 1135039063399366828) (lf 11677319192)) (node (lf 368675) (lf 7181393995) (lf 8121131065) (lf 16643981347)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3227941) (lf 15369764960))) (node (node (lf 112711552868493) (lf 66524816023577) (lf 1876195) (lf 3178861)) (node (lf 121508719730843) (lf 106115557171377) (lf 1085498367919390896) (lf 95667980976156)) (node (lf 11745435815) (lf 15906513101) (lf 16846315707) (lf 138550143057966)) (node (lf 35737416622121) (lf 1558296054712582170) (lf 3277107) (lf 16107044970))) (node (node (lf 82209907429036952849072136) (lf 138001394393267) (lf 1908841) (lf 3342711)) (node (lf 53328528793629) (lf 696393) (lf 138005018599635) (lf 12482723870)) (node (lf 15637815465) (lf 6510223377) (lf 1139548161054572732) (lf 123158187999296)) (node (lf 132503030849681) (lf 68725987057741) (lf 3522881) (lf 132503030849681)))) (node (node (node (lf 2617368583) (lf 16308986035) (lf 8265136760400524181660) (lf 3293523)) (node (lf 48932092846089) (lf 68723839311901) (lf 68726792478797) (lf 13087408144)) (node (lf 105563922071696) (lf 7047159881) (lf 139104933028053) (lf 1597603)) (node (lf 4094042157) (lf 16309248211) (lf 3522833) (lf 16644595832))) (node (node (lf 11476787339) (lf 16443187381) (lf 123709823778976) (lf 3195235)) (node (lf 120409073885339) (lf 139100905971869) (lf 16175194287) (lf 1597464)) (node (lf 1384611) (lf 120410282221707) (lf 66528306077785) (lf 102266258800686)) (node (lf 1360113478899384334) (lf 1098999269653364884) (lf 3162407) (lf 136354475212896))) (node (node (lf 2080514063) (lf 12953526441) (lf 16040927459) (lf 3375473)) (node (lf 8117414157133615939724) (lf 106115490054304) (lf 7852679267) (lf 13087506460)) (node (lf 1384489) (lf 15906480269) (lf 1711436585663037532) (lf 119859250413626)) (node (lf 62125695688721) (lf 1126020867820241098) (lf 3359035) (lf 133057014022256))) (node (node (lf 114910844690577) (lf 1126003273486450858) (lf 16712081641) (lf 3219847)) (node (lf 35736342749201) (lf 1745091) (lf 1126034063570518194) (lf 14630469662)) (node (lf 1400875) (lf 123709085556881) (lf 2056431) (lf 131954281152576)) (node (lf 106114751733905) (lf 123709890977997) (lf 3227973) (lf 106114751733905)))) (node (node (node (lf 22541666230281) (lf 4094074931) (lf 9298167940976408625308) (lf 3473755)) (node (lf 50029859676187) (lf 106115557187741) (lf 110016382146554406048989228) (lf 9664544784)) (node (lf 319523) (lf 15638077641) (lf 9150688575524852891828) (lf 15033720928)) (node (lf 12684992683) (lf 7852433491) (lf 3359007) (lf 14630559834))) (node (node (lf 13624500363) (lf 1515687) (lf 123709823778976) (lf 3211625)) (node (lf 119859250954395) (lf 9298010295745849426076) (lf 1657386792527921200) (lf 1875992)) (node (lf 1482921) (lf 6241755211) (lf 16712106216) (lf 119858445107246)) (node (lf 792729753094504590) (lf 53332287332377) (lf 3162411) (lf 16107044965))) (node (node (lf 3154239495) (lf 1116998273120764072) (lf 15637995687) (lf 3506545)) (node (lf 157232310509594) (lf 581699) (lf 7718330451) (lf 10469851164)) (node (lf 3825606697) (lf 183623811121166) (lf 139105067180253) (lf 12483117114)) (node (lf 106114751783085) (lf 1126020317460381850) (lf 3522875) (lf 138554706460786))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 16712016041) (lf 3473789)) (node (lf 35736342732825) (lf 1745101) (lf 2007157) (lf 868382)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 3195139) (lf 14630469699)) (node (lf 7084346957107568115856) (lf 121510733455517) (lf 3162439) (lf 7084346957107568115856)))) (node (node (node (lf 1138699) (lf 7852204085) (lf 53332287299617) (lf 3375457)) (node (lf 32437673615379) (lf 103916399599773) (lf 139104396091565) (lf 138548129792016)) (node (lf 1368227) (lf 1663051) (lf 25099698290) (lf 16107044899)) (node (lf 15906250925) (lf 5973385237) (lf 3490079) (lf 133055537627226))) (node (node (lf 95118293049483) (lf 35737953542169) (lf 827491) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 1441187618913452080) (lf 132507057660081) (lf 16643981336)) (node (lf 1876149) (lf 14027432139) (lf 16980599027) (lf 11677810734)) (node (lf 1071952929991475342) (lf 1794139) (lf 3457327) (lf 16643981413))) (node (node (lf 11678122127) (lf 1414163272303001626) (lf 130857454813350) (lf 3211639)) (node (lf 1318945) (lf 1630403) (lf 138005152948435) (lf 138548935098396)) (node (lf 12416524455) (lf 7583965261) (lf 139104664395965) (lf 138550948364346)) (node (lf 97318524493969) (lf 68725987057755) (lf 3375425) (lf 97318524493969))) (node (node (lf 5570256915) (lf 68723839311931) (lf 9150666052578913616040) (lf 9663873040)) (node (lf 35736342700049) (lf 1630279) (lf 68727597867093) (lf 16912449566)) (node (lf 102815948431499) (lf 1080978823225868432) (lf 3350935) (lf 1876163)) (node (lf 8855301943827497287824) (lf 139103322218709) (lf 3195211) (lf 8855301943827497287824))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce23edc38f0765 0x12623eec693039e 0x75439847df8886 0x73434547e1839e) (w 0xd4a3f1c7e10d0e 0xbfc1d947e586ca 0x1fa633e85968fcf 0x19f42ef47eb8bbe)) (q (w 0x1fbe3f582c28fdb 0x1f443d583bd0d75 0x1fce05280d68fe3 0x1e8437e875d01e6) (w 0x179e2c385e68feb 0x16142f247f7858a 0x19a23fcc59f058a 0x2943a846698cd6))) (q (q (w 0x1ff633e85ba8ff7 0x187a3ffc0f3084d 0x200e06d88018fd2 0x187c2e7c67d0b9d) (w 0x17cc30e85aa900b 0x20261748807825a 0x16ea405c105084d 0x58c23f45bb8fda)) (q (w 0x20361c783ce82c7 0x1682407c67d0c9d 0x198432448118b0e 0x126617484990bde) (w 0xb12409c7fd0c9d 0xf8436c4815839a 0x19542ce48178f3a 0x9f436c48198b7e)))) (q (q (q (w 0x207605280d89037 0x1b9c40fc1730359 0x3bc34948218dca 0x14c425d482381e6) (w 0x187c32782c5084e 0x48c00645318bbe 0x168c33685c4904b 0xafa2e2c12d040e)) (q (w 0x8bc28d482784fe 0x140414185509053 0x72423584b69057 0x20be40c80d8905b) (w 0x20c60cb81990ac9 0x1dd2419c5cf0bbd 0x20d63b2876707e2 0x11bc41bc14d08bd))) (q (q (w 0x1dcc3b78731095a 0x20ee2a085709073 0xb0c41ec7eb01b5 0x19cc33a8620907f) (w 0x210e2c486709083 0x1794422c6290c4d 0x1812424c425108f 0x7c416946058caa)) (q (w 0x21361b984349097 0x213e2e086290c0d 0x1782428c8010849 0x32429c6730cea) (w 0x19f43094855815a 0x175242cc61f10af 0x19d42e8485b8b0a 0x186242fc59910bb))))) (q (q (q (q (w 0x21543a7485b90b6 0x3242ac74d0e0e 0x2ac389c7790e26 0x19c242ac855015e) (w 0x1e4c006486190ae 0x1c2c00648638e5a 0x1df4006470b8ec6 0x1c1c00647178e2e)) (q (w 0xffc17e47078e9a 0x5340dc48658806 0x211c161486783ca 0x16fe2c185be90d3) (w 0x1592435c5e3035e 0x4fc225844d0566 0x2c059486d827a 0x1c6638c800c90df))) (q (q (w 0xb8c1e7487185fa 0x80c12f487385c2 0x112c226856290eb 0x165e407859690ef) (w 0x21e625d85870cb1 0x15c243dc5870b85 0xfe417e487d8962 0x19ce33a867290ff)) (q (w 0x1692440c5850b3d 0x173609685cd0cde 0x220e2c286270849 0x1702442c1d70281) (w 0x167e2cf81af0b0a 0x1592443c5eb05d1 0x502444c44b089a 0x16b2396c7c50e5a)))) (q (q (q (w 0x201a2bfc12d0afe 0x15c210ec2e9043a 0xb40df45ad8a92 0x9cc1378233001a) (w 0x150c2b8423382f6 0x222e282853a900f 0x9ba442c1dd1109 0x223614a82cd032a)) (q (w 0x223e223844d09dd 0x22463b9851d0ee1 0x1802449c50509dd 0x21ac16148439086) (w 0x225e33e8600912b 0x19d430a48998c3e 0x227623787d29137 0x167244fc5050a6d))) (q (q (w 0x228e1ab88a18c0a 0xaac452c1eb05a1 0x47c091823a914f 0x161430383569153) (w 0x89c11d45858b82 0x181e454814d110a 0x22160a684b108c5 0x1b7a454c14d037d)) (q (w 0x1d6a455c27f04fa 0x1d1a456c6db04fa 0x1192457c6c7051e 0x36a458c2df05ca) (w 0x173412448b38ff2 0x1cd400642498f7e 0x18141ab45cd8e06 0x1b4c04b87948e07)))))) (q (q (q (q (q (w 0x111c22684ec916b 0x22e640c80da916f 0x138410848bb835e 0x82413748bd8452) (w 0x113429c48bf8526 0x160c32948c18892 0x1ec41f187949187 0x19f431e48c58da6)) (q (w 0xa1c0b982608c7b 0x231e0e582c48cfb 0x1c2464c86b0589 0xb02465c029005e) (w 0xada466c55310a6 0x112c25548cf8456 0x234e336857291a3 0x23560d685bb0585))) (q (q (w 0x15ce2ba8573000d 0x6122bac6730ca1 0x19d42de48d7832a 0x98246dc5d111b3) (w 0x5cc3a248339066 0x161c2eb48dd8eba 0x175e2e786708b0f 0x180246fc3e90a9d)) (q (w 0x160c2f14601901e 0x12e416285838ca6 0x203e1fa887e8ca7 0x174c320c6550c81) (w 0x21fe0b984848ba7 0x174e24285d304c1 0x12a2470c6750c7d 0x174413044bf897e)))) (q (q (q (w 0x6b22c0c58104ee 0x236431f45d19026 0x204e1d485688c7f 0x236617082e307ad) (w 0x182e2f5866d0c15 0x238e3a081cb0d31 0x238a472c1a9039a 0x122c2aa48e38fc6)) (q (w 0x15141c783d691cf 0x23ae24584b891d3 0x1b2a476c3ef05f9 0x4ec10048ef850e) (w 0x23ce0cd82b291e3 0x1d2247ac13504ad 0x8bc28c48f782e6 0x23b247cc5370a7a))) (q (q (w 0x4d40fe48ed87da 0x13dc29b41fd83fe 0x119c29e41ff88ce 0x23f60b3853c91f7) (w 0x322e1c8790b85 0xb42352c6af0d4a 0x155243cc2d30456 0x17aa2c4c5890ce2)) (q (w 0x17ae174800711a6 0x234e2af82310a35 0xbf2097c12f0019 0x113447c48ff86e6) (w 0xd1421849018a6e 0x83c13a4903886a 0xa5413949058ade 0x66c16749078ade))))) (q (q (q (q (w 0x9dc2b4490985a6 0x243643484229217 0x104620882f70825 0x195a209c36b084d) (w 0xea4276490f8c52 0x244e1c683d31223 0x245629b816b0a75 0x245e1a2834d00e5)) (q (w 0x108a48cc1e30375 0x247606b891b9002 0x247e1eb834107a5 0x24862a3820f09e9) (w 0x17aa491c6750b31 0x158a194c3210652 0xd419945eb8346 0xb02492c3d3079e))) (q (q (w 0x139428b4927851e 0x4241bf49298452 0xbdc179842d0862 0x12ae1a584aa9257) (w 0xf0c2c4c5890c25 0x24be1d883ae925b 0x1082498c1f10989 0x24ce1b283551132)) (q (w 0x7249ac48b0901 0x11bc2644315862a 0x18564918614926f 0x248e05283c70fe6) (w 0xf1a47fc36d11fd 0x12aa49cc327012e 0x24ee26484c3033e 0x109a49ec4a105f9)))) (q (q (q (w 0x250606c893f9002 0x15c24a1c09501ad 0x38c35049458a8e 0x14fc2b149478cfe) (w 0x252e00e80789293 0x108a4a6c3df078d 0xb124a7c3c510b2 0x243c31349518fc6)) (q (w 0x243e0e984b68c4f 0x243a4a9c20f09dd 0x22641a9490f88d6 0x228406d4955884e) (w 0x9ca4acc35512af 0x24fc06b495b84ee 0x25761b284b4927f 0x257e0a5847308bd))) (q (q (w 0x108a4b0c361084d 0xab41674963877a 0x259e07686a692cb 0x1d1c4b4c2a30d8d) (w 0xba24b5c3df07c2 0x12f429b45f58bea 0x25b640080d6897b 0x97a4b7c2870d8d)) (q (w 0x189c2104971850e 0x180425a4973896a 0x25de1b287e512eb 0x14f24bcc1f10599) (w 0xd9425c497b84a6 0x25fe42c842492fb 0x26061a583470859 0x117a4c1c24f0475))))))) (q (q (q (q (q (q (w 0x17bc17449858296 0x12d42ba854e8bdf 0x26262948525130f 0x58e22e816308c9) (w 0x25224c5c46f0a6d 0x187c212498d8a0a 0x26464b386e4931f 0x1a1a4c9c0a504c5)) (q (w 0x4243434995820a 0x266602786e4932f 0x10da4cdc0a5078d 0x26761ad8369132e) (w 0x146a2f9c5f305d1 0x267e27684f50452 0x268612380f70581 0x16862f485a101b5))) (q (q (w 0xd544d1c8990849 0xd9c078804f134b 0x25c4b4872e934f 0x182c1744969814a) (w 0x1cc40fa86868c17 0x18624d4c0f301e2 0x1fb430946198c52 0x18a612386a68c27)) (q (w 0xffc4a447ed8e62 0xf7c2b187469357 0x175c2a949ad87b2 0x26c623784c2935f) (w 0x26ce398810d0d0d 0x3624dac04f01b1 0x14ea4dbc04f1146 0x58400e49b984a2)))) (q (q (q (w 0x846091821082c3 0x146228bc44d0a2d 0x49421e4519889a 0xe461718390887b) (w 0x60a0c2c1210309 0x113428a41838242 0x20a622688288a2b 0x12a228dc44d0a35)) (q (w 0xb8419944a98896 0xb8617083308667 0x1292198c44908fd 0x112c253447f8896) (w 0x48e09188bc894b 0x235a253c2bb11c5 0x113449448bd8242 0x234e1d488d291af))) (q (q (w 0xcb2180c2d70601 0x4640bc432d85b2 0x11b6220846c82f3 0x81a281c4450a05) (w 0x110c24d42078236 0x125e22184968937 0x5da1c3c2db070d 0x45c0a241778232)) (q (w 0x51608e843a822f 0x244a21dc44b097d 0x46c2e244bf8a8a 0x181e16386068b8b) (w 0x24aa124c7270491 0xb6419448e38802 0x8ce09882328653 0x1a2bdc57b000d))))) (q (q (q (q (w 0x15dc003457d8afa 0x1e2bc80068aef 0x4b2041c5910105 0x169409645798b46) (w 0x168e2d3812c8b23 0x4b22d2c5a90259 0x17b4174412d8b56 0xba62f882e88b4f)) (q (w 0x147a2d4c6630a3d 0x199428f45ab8cbe 0x17c6333851e8bdb 0x165228fc65d0a3d) (w 0x19ac2c945958cea 0x20e33580828b27 0x163a2c6c6550b19 0x19b4316458f8bd2))) (q (q (w 0x17de33685f68bd3 0x16da2d7c66d0b5d 0x19b428f45b78cda 0x18b6337862e8a3f) (w 0x15da2ffc66f0bfd 0x19bc2c845778cde 0x169e33785a68b23 0x17ba2d1c6610b45)) (q (w 0x193432545ef8cc2 0x1e32680068c5f 0xba22d2c64d0b49 0x18742fd42e98c9a) (w 0x183e30e860e8bf7 0x17ca2bdc61d0af5 0x17742da45f38c3a 0x172e2ee85ca8b6b)))) (q (q (q (w 0x15f22edc5dd0bb5 0x47c006457d8bba 0x4ce099800c823f 0x32092c1250019) (w 0x4c400641218242 0x1776386800c8263 0x3230ec6e30019 0x1c84006464b8e4a)) (q (w 0x1956362800c8c9b 0x3232ec7290019 0x1a14006465f8e3a 0x260048140801b) (w 0x5120a0c70f0281 0x1c620a2c43f05ba 0x111c21e46618efe 0x198e1d288d6887b))) (q (q (w 0x492332c44d11a5 0xb542ee412585ca 0x5063bf81408bbb 0x187221dc3470875) (w 0x1e2c325461d8dda 0x19363c3864c8c97 0x197232ac6cf0ca9 0x1e0c32f465d8f1e)) (q (w 0x36347800c8cbf 0x25c2333c89b0c05 0x14fc2b8466b813a 0x19be00488248cdb) (w 0xb1233ac27d0581 0x25bc2a94685848e 0x60a347c3d9080a 0x65c0c146c58066)))))) (q (q (q (q (q (w 0x1212371c27504e2 0x160c25c425b84b6 0x1c3e1d189108e1b 0x1c6627783a509e9) (w 0xd6438ec8a101b1 0x1b1c02780970e43 0x37c086810b0d0e 0x1ca625685708e4b)) (q (w 0x1dfe1d984590ae1 0x23423c1c3a30e1e 0x234e26184c9033e 0x1cbc46bc7f30dc9) (w 0xd4c3048811041e 0x1cdc19383b305fe 0x37c216835b124a 0x1dfc38c87830862))) (q (q (w 0x1cfc39a873d05fa 0x1e0e30a83c88eff 0x159c488c1a30951 0x1dfa494c9ab1227) (w 0x1cd439e82fd0716 0x24ae146857e8eff 0x10d406f89230dc9 0xecc17f835306b6)) (q (w 0x2741e386170c0a 0xf6420083a30d8e 0xf1a4b7c3270e5e 0xf8c04e855510c2) (w 0x141c4c54971850e 0x182440888d69357 0xe2c1d982ff06a6 0x10b4218835b01be)))) (q (q (q (w 0x26ee15482d091af 0x1cfc193896f11ad 0x1cbc39a873d05fa 0x1dfc2a287370a8e) (w 0x9fc2c182c28eff 0x25be1f1893891af 0x58a4dec8c30971 0xd4c24082ff0872)) (q (w 0x12e432788970c7a 0x58e1ad836f0fc6 0x1554027828f1365 0x215c408867101b2) (w 0x1b9404b89390c36 0xf6448180df0916 0x1d024d9c4050d8e 0x1f824dfc9b30e52))) (q (q (w 0x25bc25c86c70216 0x180c44b889b0c9e 0x122c372804f06aa 0xdbc1b686870e82) (w 0x240c4df842d06b6 0x10e424047e1864e 0x162449c49bf8c7a 0x153436388af07c6)) (q (w 0x91c1b486528b13 0x42435386870fc6 0x1dfa329c0df0e62 0x1b1a3f0c73f0fc2) (w 0x10e427a499d933a 0x5142be86329383 0x271601781829387 0x1542386c70d0585))))) (q (q (q (q (w 0x162439849c78aea 0x24c06745898dca 0x272e2be86109393 0x13c24e6c0090b99) (w 0x1c741aa49cf8702 0x25a44e8c04f0e3b 0x1a1c48180df0dca 0xdbc1a38569064e)) (q (w 0x1d1c201873f06b6 0x1c724e9c77f0fc2 0x27024eac04f06d2 0x10b24e0c2030702) (w 0x1f843a3840313a6 0xc9c39f47e18efe 0x275e481877e93a7 0x1a3c0e08527104d))) (q (q (w 0x1d042f38671098e 0xf1c245861b10ae 0xf643a2832712e2 0x1b1c04e83450696) (w 0x20444da468f880a 0x276619383c70c36 0x37c08686e50d0e 0x274347873113ae)) (q (w 0x1dfc1ec84050d8e 0x14fc3a3856f0e7e 0x1a3e3f085470e5e 0x2944ebc0e913a9) (w 0x1b1c085890293b7 0x122c193816312e2 0x1dfc39e836d0e82 0x14fc3a3856f0e7e)))) (q (q (q (w 0x10b43f085470e5e 0x276c35341638d1e 0x1a1c3a083270dca 0x1cbc39f836f06da) (w 0x1a3e3bf87e10a8e 0x25c24edc46f1275 0x1b1c3a089dd8916 0x1cfc39e840513b6)) (q (w 0x1a3c4e9842d0e8e 0x14fc2a3872f02c6 0x58e3bf87e10ade 0xfbc347c5451019) (w 0x238424047e1867e 0x278614c856893bf 0x1cda4f1c33f1019 0x1f863bf81630fc2))) (q (q (w 0x58c39b83ef0859 0x10b20b1c7e10efe 0x1dfe1f7854513c6 0x7043f0c27705a1) (w 0x2796339855293c7 0xd4a194c3850651 0x179c16049e785fe 0x153c421835293d3)) (q (w 0x180a421c48b064e 0xc9c49649df93be 0x18541e2492d8916 0x27b628e874493d7) (w 0x27c60b189ef8e86 0x154c33584d50789 0x27d63f582c093e7 0x18041a949f781ae)))))))) (q (q (q (q (q (q (q (w 0x4342c449f9896a 0xda421a86870b13 0x122c19389f906b6 0x14dc23387410e7e) (w 0xe8c4c583b305fe 0x1cdc20083ff0e8e 0xbf41d489f107da 0x1d0a4fdc7350e7a)) (q (w 0x279c1d949fd8a3a 0x28064fd843093ff 0x1732501c5f30c71 0x28161e783d3006a) (w 0x2544da4a078712 0x42c34386c70dca 0x2022504c0df021a 0x7ea249c4950926))) (q (q (w 0x125616982cf0336 0x282e0f5829505a1 0x1622506c48b0969 0x1d041bf88e30916) (w 0x1cf417e89fb085a 0x280439485898e6a 0x159c25e89109403 0x28043a3850f0ac6)) (q (w 0xbf44f889fb085a 0x1cdc39f87350e7a 0x24464898562897b 0x24c1ea4a018a1e) (w 0x27ec50384bc941f 0x12f639a873d05fa 0x27ec21885890e7d 0x284611b845e8b13)))) (q (q (q (w 0x10f4509c46f0a7a 0x1cd42b781630b12 0xf222c4c9f1097a 0x173c42b825f09b6) (w 0x25c13e82c10bbe 0x43436386e50e62 0x58c3a1837f11c6 0x27ec218842d01be)) (q (w 0x1cfc19385430e5e 0x1d1c287853b047a 0x1cd439e82fd0b12 0x143c4c589f1097a) (w 0x1cf417e85890e8e 0x261a2c4c9f10e6a 0x2744f94a1589ee 0x160c25d49f387c6))) (q (q (w 0x13442a84a17858a 0x166442e867304be 0x1cc404a828f01ae 0x122c08686c70dca) (w 0x1d0c3a0837f11c6 0x1cbc06f842d02c6 0x1cf417e84310a92 0x15043a389fb0e6a)) (q (w 0x12f42c487370e7e 0x10f42b789f11426 0x12f639a8163097a 0xf122c4c2510a79) (w 0x1a9a4f8c09707c6 0x42c39887e30d0a 0x8c428b468581be 0x1a16084868493f7))))) (q (q (q (q (w 0x15a250cc08d01a5 0x26b24fdc56313f6 0xbf428583d91226 0x272a489c7350e7a) (w 0x5d403f83870022 0x1cbc1e183c706aa 0x83c193848706a6 0x13b4278873f0872)) (q (w 0x225c42b863d0716 0x142c48984210c3e 0x1cf439a82fd0726 0xd943a187010e66) (w 0x26444aa41758e82 0x244e1b283b305fe 0x24c4b48041019d 0x187c42b83c90b9a))) (q (q (w 0xe043728967084e 0xf641f086c71226 0x1cdc193874106ca 0xc0417383869227) (w 0x1fc2be85fd0c22 0xf0c1e380110042 0x225c42b86118fca 0x244c21089330c3e)) (q (w 0xd943808733064e 0x1cfc39b81750e82 0xbfc1c083b282eb 0x265416149138786) (w 0x131426181c106e2 0x12040c6849a92ab 0x2114405449b890e 0x25541b885e50d0e)))) (q (q (q (w 0x1cf44e6480b8986 0x130c1ad880a92ab 0xac4398895508e6 0x15a42868277055a) (w 0xf64256849d135a 0x27a2405c3e10d8e 0x1a9c3228103048e 0xab421c84810e62)) (q (w 0x159c276848904ee 0xbf4285838b135a 0xf641f086c71016 0x2432405c73d0e6a) (w 0x2554153873101fa 0x1b1c23981c10336 0x102c13b84c3098e 0x12b44a48565068a))) (q (q (w 0x244c1a94969893a 0x108430f889710ae 0x11cc0cd8954932b 0x26541ad84c3098e) (w 0x25143974995895a 0x1cc407e890d04fa 0x11cc0e0895503d6 0x102c26184c70d8e)) (q (w 0x14344ca8569068a 0x12b4193849d12d2 0x26564ca856492d3 0xd74305c60b070d) (w 0xf1c210807f06c2 0x190c30c88450786 0x82c4ca84890902 0xe2c27684f10872)))))) (q (q (q (q (q (w 0x25a417e83930a16 0x1cf439a83271016 0x1cfc3a187330e76 0xc9c1e146198e8a) (w 0x1cdc30c81749017 0x25ac2b441758e8e 0x44180461987b2 0xd941aa87e512d3)) (q (w 0x2656422842092d7 0xd6c26389a90dc9 0x5d24d4c4210846 0x17f20bac73913da) (w 0xe1401080110afa 0xf1c3f2835512d6 0xbf22fec3650786 0x25aa4d6c4090816))) (q (q (w 0x1cfc193852912ea 0x18224bac3b90912 0x14b44b582c10bce 0xab4398873f064e) (w 0x1d044ba856904ee 0x1b1c20d841d07b2 0xf742d385f907c2 0xee41da87330e76)) (q (w 0xd544b48352883b 0x272e1de86a692eb 0x5d63a2873902ea 0x18c44b5814513bd) (w 0x25ae2d385f30bf2 0x25a24e6c1ed12a9 0x169c1aa83530bf2 0xb024b4c3b90836)))) (q (q (q (w 0x14fc4fe49df8206 0x5d63a2874702ea 0x1f924f4c1030d4d 0xe441d949fd9226) (w 0x12b4238845c9437 0x7d41684a1d8606 0x2886181845c943f 0x1cfa511c9cb0e89)) (q (w 0x1fc1c34a258916 0x131c18b84c4944f 0xe1c30786309453 0xf0c240807f028a) (w 0x19c442b863d129a 0xb14398460f8a9e 0xf0a515c1c103ea 0x1a1a513c94d144e))) (q (q (w 0x107c1b384c71456 0x179c302897506b6 0x1834513861b0c2e 0x123c2d382e90bf2) (w 0x12b4399873b0c1e 0x1844499441f864e 0x225c42b873f064e 0x1ccc1b284210c3e)) (q (w 0x123e51189ed0e02 0x1d1a308c1f50991 0xe5c17e854f093a 0x122439e87350726) (w 0x4403f89c29267 0xf1c1e184810042 0x18f41a989c386aa 0x108430f889710ae))))) (q (q (q (q (w 0x2943724a27864e 0x120421c89210e5e 0x182c49986710c7a 0xf1c1e1807f0702) (w 0x12243a187330e76 0x17cc27f854e9267 0x51406f863102ea 0x188433884810846)) (q (w 0x185c44d88570c82 0x1d14399873b1266 0x12241df873f0832 0x11c433688d29267) (w 0xd841ae893305e2 0x1ccc2448a2706b6 0xc9c2568a230e02 0x1d0c24787410e7e))) (q (q (w 0xb9c4ba493393da 0x15dc30685f9070e 0x84008807f000e 0xd4c1aa83c70786) (w 0x108430f889710ae 0x7d43f68532800f 0x1d1426184c708ce 0x26a43118669095a)) (q (w 0xf0c03f860b072e 0x12b4399873b078e 0x1cc2008c73f064e 0x1fe26381f513d2) (w 0x108c30f88570021 0xd741b3868700fe 0x24cc003835b06c2 0x1d04256873f064e)))) (q (q (q (w 0x1c043998a23091e 0x14fc20e401193da 0x1fe3a183df0e8e 0x25a430188e10935) (w 0x1fc259873f064e 0x17cc3248631028a 0x1ccc39d83b90bde 0xf7c1ee89ed0e8a)) (q (w 0x1d1a03fc01107b6 0x12b400883df0cda 0x1cfa173c9ed0e86 0x1076399873b12d6) (w 0x1072247c50d09dd 0x1076244830513a6 0x211421380df02e9 0x25ac23484b50cae))) (q (q (w 0x122420e873f064e 0xefc20c87330e76 0xf7c1ed83dd13da 0xd943a2807f0022) (w 0x25d220ec2e70e82 0x27a419384271132 0xc1415687310e7e 0xc142d385f90ad2)) (q (w 0xd9429f87330e76 0x18a416044698e82 0x109c398862b0bce 0x15a406f8277055a) (w 0xefc20c874502ea 0x1b1c1ef874707b2 0xd9420e846907c2 0x14fc03f82e70e82))))))) (q (q (q (q (q (q (w 0xf6c1f087470d8e 0x441ec83dd07be 0x1732008c9ed0e86 0x2203fc3d5015a) (w 0x7d41694175854a 0x8c19642e7820e 0x2812011c35706a6 0x1d0c196c545071e)) (q (w 0xf6420ec7450a3a 0x18ea234c0110e6e 0x1514394449b8afe 0x15de18183b28a1b) (w 0x17be16088470845 0x18a628e850d0e85 0x122c25a85230a9d 0x188446186730e7e))) (q (q (w 0x1d041b284210c4a 0x1cdc3a284690c52 0xc7c4ff46298022 0x15dc4074657879e) (w 0x108430f88970cae 0x1d1c286874106ca 0x1d0c2a2838f0c52 0x1d1439e87350a3a)) (q (w 0x272c23480110e6e 0xc7c1aa40118e8a 0x1194189845e88d3 0x195e48289448c53) (w 0x146a44cc29904e5 0x214406b49058462 0x25a605582729267 0x1a9c36388af1341)))) (q (q (q (w 0x289425c496b8e62 0x58c1ad83750fc6 0x9140e982be9343 0x154c28084ff0926) (w 0x1a144b542458aaa 0xdcc1b684bc8927 0xc4450d44ff885a 0xc0c50d468585e6)) (q (w 0x3fc353496b85e6 0x1f8c3f685e7058a 0x26841ba86590d0e 0x265a3f6c1630e62) (w 0x27c406d86c7009e 0xc0c1d983810dca 0x124c2ef87e910ae 0x1d043f6842f01be))) (q (q (w 0x1d1419684ff0e6e 0x1ce44f781630e8e 0x1fb421a442f8022 0x1d1c3a2884d0e82) (w 0x4439c89ef02c6 0x1fb61c785768927 0xbc4256847111a5 0x10ac4f78163109b)) (q (w 0x4439c842f0926 0x10545128652932f 0x124c4cb87410fda 0x58c17882f3085e) (w 0x1ce43a3874513de 0x26641aa442f8022 0xc9c1e186170c0a 0xe041c787370e7e))))) (q (q (q (q (w 0xdd418886870766 0x10c421a83d906b6 0x4439c89ef02c6 0x166444d89f08927) (w 0x25c1d989b50702 0xcb421687370622 0x1fb420a465382c6 0x1b1c37286870ca6)) (q (w 0x124c06f810b021a 0x27bc0b182f105e6 0x4439c8747085e 0x194e107823a885f) (w 0x25624cbc8a106a9 0x1b9439f804f064e 0x10b41ad83750d0e 0x4439c89ef02c6))) (q (q (w 0x107439b849301be 0x25c4f580d6883b 0xc0c1d983810dca 0xf6406f89ef02c6) (w 0x1cdc20386c70926 0x4439c841d07e2 0x15fc32d4011885e 0xfec1fb82fc883b)) (q (w 0x124e501846c885f 0x25661aa86010971 0x15524ccc2510599 0xa1c21289a19082) (w 0x12b44ed49a987d2 0xd6c1b287411397 0x10bc36349d38e7a 0x11b40bb83051352)))) (q (q (q (w 0x120c31d85b90656 0x133c2bf85a3126a 0x15540ac818f09fa 0x122c25a84b90a9e) (w 0x1c0439d873d0e6a 0x1894461861f0c7a 0xf6421286210ce6 0xcae11e82c482ef)) (q (w 0x130c0b289cd06f9 0x11ec17e45b9898a 0x273623a8a2088f7 0x23e2195c5e70655) (w 0x11bc4c589db8752 0x27ae23a88f893d3 0x39c36383f7085e 0x27fa4f6c73d0e6a))) (q (q (w 0x284a1e5c31f0796 0xcbc2e649ef895a 0x23e423a82fd13ff 0x1cf439a8a0700fe) (w 0x281602780da9407 0x1cc416781070d0e 0x13dc2a8827704fe 0x196440880110a76)) (q (w 0xb02509c6510ce6 0x9443988a2184fe 0x19642f38a13047a 0x5642494a138022) (w 0x284c25a84b9061e 0x1b1c50185490e5e 0x109c1f483e507ce 0x1484399873b084a)))))) (q (q (q (q (q (w 0x124e008874706ca 0x281c501c56f1421 0x12d423388f90a7a 0x259c24986251186) (w 0x1cf44f7874106ca 0x27fc03f44938022 0x1d04245849280ff 0x124e008874713de)) (q (w 0x124a509c27f0585 0x1cdc39f8735087a 0x1ca2249c6e50e72 0x8dc2304a238a82) (w 0x27fe4ff83ce944b 0x1f8c089801d00e1 0x14444aa82ab0342 0x12240e085630ad2))) (q (q (w 0xd9400884b50976 0x20444a14a278e72 0x289c05886590e5e 0x173419783d5005a) (w 0x11dc17e807f0d8e 0x1cf439a846708ea 0x1ce44b38541140e 0xec44ff407f8022)) (q (w 0x14f4512830305fa 0x281c394874100fe 0x1cd421e86e50e7a 0x1cdc24985410022) (w 0x1444126853880ff 0x27b40bb87408927 0x4429089d313de 0x1cfc39a843d0e86)))) (q (q (q (w 0x289429e41778e8e 0x11d44f6c30312cf 0x1fc0bb880f13df 0x4439e8735087a) (w 0x1fe37287390e6e 0x5de179831711f1 0x196440889b50dc9 0xf542338093096a)) (q (w 0xdbc19f88f90d0e 0x1cf40bb84bd05ee 0x10b41ad843101be 0x1d1c39f848b0022) (w 0x1fc39b84ff0e82 0x1cc43f18a1293ff 0x19642f388111412 0xdbc47c8467096a))) (q (q (w 0x5dc39784bd05ee 0x1cfc24589ff0a92 0x10b406f874106b6 0x4439e843109fe) (w 0x1cbe3a3873700fe 0xfb41f789eb0979 0x4403f87370e5e 0x11dc4aa472f8e7a)) (q (w 0x43c12882ab0a7a 0x15a41ea85110186 0xdbc1a3833f0ac6 0x4421684310a82) (w 0x1fc39b872f07e2 0xc5c18889668187 0x10b421e80c3097a 0x4439a872f07e2))))) (q (q (q (q (w 0x117203fc73700fe 0x7fc25a40c388ce 0x19cc31288c30a9e 0x93429d41ff8c42) (w 0x27fe11885188e5f 0x25ea503c50f0a6d 0xbdc25e4a0988ee 0x235c25d4a2785e6)) (q (w 0x25464a8873091af 0x193c267863d1269 0xd9424584b5130e 0x44233846f0e82) (w 0xf7c39f83270e86 0xd6c44144cf80fe 0x153c25684c90cf2 0x220e244847f033e))) (q (q (w 0x10922dcc4ad0b71 0x1d041b2848b03fe 0x1cc408188830b72 0x282412889550d4e) (w 0xbcc17b84f70a26 0x1cf447c85370a7a 0x1fc1ef873f0022 0x133e39c8747099e)) (q (w 0x25522dcc5430c31 0x12a2157c2af0562 0xbdc2e680d1007e 0x24c1d98a1b074e) (w 0x18f424084d70792 0x12d417f864f10ae 0xc9c1df848912ee 0x1d041b287430e7e)))) (q (q (q (w 0x115c091823a874f 0x15b428785351436 0xabc1d385b90ad2 0xefc1ec83e10d8e) (w 0xe9e23b846f08ce 0xc1c44b88570bf9 0x25dc25a89730c9e 0x109226bc365064e)) (q (w 0x16e630286251322 0x17e42d383931435 0x1884210830712ea 0x1f9417f89fd1136) (w 0xe9c26b848d0b72 0x119c237874106ca 0xefc38087330e76 0x1fc39f83270e86))) (q (q (w 0xe4e00884cf0e72 0x130c22e835b13cd 0x280c2b443a7895a 0x25544b582fd0946) (w 0x143c2888a09055e 0xf8436385370a7a 0x1fc1df873d07b2 0x133c39c8735087a)) (q (w 0x16e226bc3930022 0x12b426183a706b6 0x144450489550946 0x1cf429b850f05fa) (w 0x215c4fe43a78e6a 0x10942dc861f0bf3 0x40c1d3874106ca 0x25ac12886a70e62))))))))) (q (q (q (q (q (q (q (q (w 0x1cd421e83bf0a7a 0x1ce403f873f064e 0x135c1c98011099e 0xf641f1899c8727) (w 0xbfc1ad89f8874f 0x122c4d98a1b085a 0x12f4233846f0e82 0xefc39e89eb11f2)) (q (w 0x4403f873f064e 0x133e3a38393144e 0x12ec3f187250dc9 0xbfc1a988970c9e) (w 0x10c450d835b06de 0x1d0425e8865085a 0x1cd4233846f08ea 0x1cfc19383bf0e7a))) (q (q (w 0x133c1c98a2700fe 0x1fdc30444d78022 0xdbc3a083530fc6 0x10b427f80df06b6) (w 0x219439882ff1206 0x25ac1288a25097a 0x1cf426b853d047a 0xc9c39a843d077e)) (q (w 0x441c9807f0e7e 0xe0c194407f899e 0xe0e13f890c8653 0x131a1c9c859078d) (w 0xc4c1d944cf86b6 0x16e6284872e89af 0x1424315832b0a71 0x7cc08189550846)))) (q (q (q (w 0x132439881c103da 0x1d0434384ad0c22 0x1c1ad836506ce 0x1fc26687010e66) (w 0xabc36340078022 0xcae1ec83e10ace 0x17e22fec1a30acd 0x184632785f9912e)) (q (w 0xc9c1b2848b096a 0x11bc3a0461987be 0x1cfc00886190e4b 0x189c212461988ce) (w 0x215c1ca83c28e5f 0x153c21086710c1e 0xc9c1b2848b03fe 0x1c353439587be))) (q (q (w 0x1d1c1ef873f064e 0x183c244841e800f 0x1fc26683bb076e 0x1c35383df064e) (w 0xe543a0853d047a 0x1d1c30c853709ee 0x4403f84cd0e7e 0xe562fc861e800f)) (q (w 0x1b1c15580fd0e61 0xabe11582af12aa 0xbf432789bf0e1d 0x1594244834b096a) (w 0xe5421282af0ace 0x1cf439a836508ea 0x245429d853f064e 0x1fc282853708ce))))) (q (q (q (q (w 0x14dc39f87250022 0x4403f80070a0a 0x141429f89150656 0x1ce4008807f000e) (w 0xd2c1a183ce800f 0x13b42458a14855f 0x274c23784510e82 0xf643a3873f08ce)) (q (w 0x39c372432b8766 0xf2c47480ad0d8e 0x153c2e68671112e 0x14dc0ff84f7084a) (w 0x122c1b2832d07b2 0xd1417e43cb8e8e 0x14dc28383031396 0xecc19583cb0e82))) (q (q (w 0x1cf439a832d071e 0x9c2195c5450e7e 0xcac03f43cb841e 0x135c407432b8022) (w 0x1cf439a832d071e 0x1cdc19585050a6e 0x1ce4008807f000e 0xcae1b28a0c800f)) (q (w 0x58a20fc49f0ac9 0x4403f800708ea 0x135e14a82cc896b 0x270a2e6c60906ad) (w 0x19c444b88570c7a 0x122c19388430a9e 0x133438087330e7e 0x12d429b84f70e8e)))) (q (q (q (w 0x183e39b801100fe 0x186639888af1199 0x183c03f87ed02c5 0x43430c460f800e) (w 0x1a1c21a80df0212 0x1d1c307835b06d2 0x14f411e853709ee 0x12d60088007096a)) (q (w 0x183e06f810b12a1 0x1d0430cc8ff1099 0x289c39e8735096a 0x12d6003807f02c6) (w 0x1fc0b183170859 0xdd430746e5800e 0x26f2307c42d0862 0xdd408585e30fc6))) (q (q (w 0x122c21684310c1e 0x1b9429e823d0e7e 0x1b1c1ec8011074e 0x1fc003816307c6) (w 0xcb425a87470e6e 0x12d41ec84ff0e82 0x15e2196c00700fe 0x11d429b43a78bd2)) (q (w 0x58c1968505096b 0x1e008807f000e 0xbf2008c28713e5 0x280417e407f8a1e) (w 0x13fe31384b8865b 0x15fa2f4c42f07a9 0x362307c1d103a6 0x8542e246c78126)))))) (q (q (q (q (q (w 0x119c0e084b6842b 0xb3a372c539059a 0x9441674701820e 0x1cd640887f28e4b) (w 0x132220ec41d0a05 0x11cc498473b82ca 0xbdc24e89fa8e7b 0x1d0617b84a88e7f)) (q (w 0x9823f6c6270975 0x144429d47f790b6 0x21361d482fc9087 0xb3242dc54511f1) (w 0x13fc20948838382 0x1fb4213441386d6 0x1fb60b7848289ff 0x12ea457c8fb0975))) (q (q (w 0xf7c1c1495188ce 0xb0429385528707 0xce41cf821c92e7 0x30405f81570322) (w 0x87601981208323 0xce61ef88491425 0x17ba1cfc58311d5 0x6b2424c3bd048e)) (q (w 0x28c2be45bb8b76 0xa241604991813e 0x87c2a942418482 0xbf210fc2890582) (w 0x10b44cec4050802 0x26f62a387289367 0x26fe13c823f0581 0x4b60e181c70259)))) (q (q (q (w 0x6ea061c4390185 0xe4c21049c383ce 0x22f40df4393814a 0x7a44dd48bd837a) (w 0x279e15282ce93a7 0x1e40b6831b1295 0x83428484ee82db 0xc6e297854e841b)) (q (w 0x19f2297c1490371 0x25c06c49eb813a 0x19f42eb88e693e7 0x203c1e945d7850e) (w 0x50c0d749f98a82 0x276e4ed853693fb 0x1742500c5c3035d 0xb0a2e8c8eb02e6))) (q (q (w 0xe3c27a48339066 0x7541cf8a129407 0x48408f81be873f 0x236e46d8260942b) (w 0xbf231fc63f0909 0x189c2144a278606 0xd2c207442991d6 0x1a22515c5670aca)) (q (w 0x271c25b4a2d839e 0x14f429d846709ee 0x28be46087c0938f 0x27fa2dbc5b70af1) (w 0x11bc22f49ff8abe 0x28ce25185689463 0x21e04d8087017d 0x26e2a1850512a5))))) (q (q (q (q (w 0x1a0a51ac369136d 0x12ea51bc05100b2 0x7344594a3986d2 0x1ba4078868a9477) (w 0xe3c2764a3d8ece 0x1be404a86d8947f 0xd941aa4a418eb2 0x291602c86e89487)) (q (w 0x291e34d81e30ee1 0x192a4f0c54313c1 0x75c524c7bd0012 0x75c3374a4b83ba) (w 0x65c0c24a4d83ba 0x243834a4f8372 0x199c1aa4a518eaa 0x277619389dc94a7))) (q (q (w 0x24090811f0371 0x2430e4a558282 0x18041aa4a578dea 0x296e1938a5991d6) (w 0x243854a5d86d2 0x1c644144a5f8ed6 0x12bc0dc4a6189de 0x13241a388d094c7)) (q (w 0x8ac13748d1898a 0x5940af81b894cb 0xf5c48f833294cf 0x204e40985168667) (w 0x6da112c22514c9 0x1452532c16502be 0xf8436f48139026 0x1cbc25d4a6987be)))) (q (q (q (w 0x1b741de86a08e5f 0x1e841de86b094d7 0x29be44b835494db 0x18ce2bf86330289) (w 0xd52538c32706a5 0xd240694a73864e 0x1e8a53ac4050866 0x29a653486d107d2)) (q (w 0x29de21889030829 0xb3a53cc5050ac9 0xd2c2544a7b8526 0x15bc1348a6694fb) (w 0x273e27b89ce94ff 0x2a0617882f30829 0x10c2462ca691189 0x9541694a699502))) (q (q (w 0x2a1624586f69507 0x159453eca7d0acd 0x2a2602d861c950f 0x2a2e2a3843d08bd) (w 0x2a361b7837505f9 0x2a3e0f081db14ad 0x9c2548c2f706f9 0xd942124a938066)) (q (w 0x6f40178184952b 0x7b40f98a56952f 0x2a6e14c82cc9533 0xbae17982eb0c31) (w 0x186623784ad0989 0x2ca54ec4ad098d 0x11f44bd40b3806a 0x2a7e47f842c92f7))))))) (q (q (q (q (q (q (w 0x1ca2550c1f11535 0x16140d74aa38a86 0x15b411585388b0b 0xc9c1e34aa58a22) (w 0x2aa61bb82fc954f 0x2aae057854907a5 0x172408b812b040d 0x3c03e857b0b66)) (q (w 0x6ac0d6825d04c2 0xafc2ef87fd0b9e 0x84130412b82e6 0x177c3fe85cf035a) (w 0x860b982bf0256 0x1bba095c1730905 0x11dc22f448387be 0x17261ec85688b67))) (q (q (w 0x135a556c47505f9 0xac42b64aaf84a2 0x14fc4494ab1935a 0x2ace128823a9127) (w 0x1a8a55ac3170661 0x93c1694ab7877a 0x10c418b884c9573 0x842426c4351206)) (q (w 0x28e2272c22909ca 0xbdc1bf4abb9186 0x23e455ec42d05e6 0xc9c3e648f993b6) (w 0x2b06114823a957f 0xb32454c4b11151 0x6e2561c1d70556 0x84411d4ac5805e)))) (q (q (q (w 0xaa41528a56958f 0x2b1656281bc9593 0x2b2e0f881eb14ad 0x8ea566c379146d) (w 0xce2567cac704ce 0xc4c29e4ad181fa 0x14fc53c4ad38766 0x2b560c0882494f3)) (q (w 0x45a56bc27104e6 0x18dc2d785a7000a 0x11040aa846d0c6a 0x2b6614b82ce800b) (w 0x208c34181050de1 0x23fc54681fa820b 0x2b6e1b284269047 0xd3c02282b30ad1))) (q (q (w 0x10f6172843c808b 0x47a21dc19f0875 0xea44ff4add85c6 0x12ae22584aa93ff) (w 0x28f24d8c4ad1361 0x12b439e4105820a 0x280e2a28a028e7b 0x2a2a106c5470419)) (q (w 0x21cc4924a3d8ade 0x267e45b899e9517 0x2132305c2db0c15 0x4f4558484d8892) (w 0x24a629f89289563 0x19ba022c0470089 0x150c44c40478282 0x216e2a0885a8cdf))))) (q (q (q (q (w 0x112424c1031091 0x6642544045869a 0x1c6428d84ee9133 0x2b86422842295bf) (w 0x2b8e12582a70599 0x612572c3670d3d 0x2b9e0dc8ac50332 0xf52574c24b0599)) (q (w 0x92c4aa4aeb8a82 0x112c2624955849e 0x50408f4aed8892 0x18a41984aef8012) (w 0x4343414af188be 0xd941b48af38de2 0x2bde2a2857095eb 0x11b2025c04b00cd))) (q (q (w 0x116c277449b8936 0x2bee237853895f3 0x285257ec3690d25 0x75c0ee81410012) (w 0x2bfe004865c942b 0xc9c2434b018f82 0x123e29f848e9607 0x2c160de8ac500b9)) (q (w 0x265a583c4af100d 0x35606a8997864e 0x4ec45f86c504e1 0x151c13748bf8526) (w 0x2c2e1078a609613 0x107a586c14b0ca5 0x285220fc49f1026 0x49250ac1e300ba)))) (q (q (q (w 0x11a587c4470012 0x75c26b4b118412 0x2c561d285189627 0x2c5e36e83e30f41) (w 0xf522ecc5a50bb1 0x23aa58cc549015e 0x270a2bac8e70aea 0xa7c58849c3895e)) (q (w 0x2c4258dc27504e6 0x2c2258ec1e903de 0x41c0fd4b09841e 0x15962a18564963f) (w 0x1592590c02d0c39 0x119c51c48139026 0x2c961b488ea9647 0x29f62a18a7d0ac9))) (q (q (w 0x150c40987410a2d 0xabc254474194fa 0x2c9e18b853c855f 0x2ca610782090a31) (w 0x2cae3a0819f1025 0x8ea596c1cf0d05 0x52c52b4b2f829a 0x154a598c2950526)) (q (w 0xd5a4e7c3c5139e 0x2cc411d4b3386b6 0xa541498a57049e 0x147450486fc9663) (w 0xa541498a570df6 0x14f2598cb31041e 0x2cde12a8b3588ee 0x2ce61128a67161d)))))) (q (q (q (q (q (w 0x2cee1268253161d 0x2cf60cc84b10305 0x2cfe2a1829d04e1 0x2d06019803711d1) (w 0x1a9246dc8db0359 0x159a5a1c6b70012 0x15042f58b458a82 0x1ed4004865e8bd7)) (q (w 0x93c5878ade968f 0x2543684b4984a2 0x2d3606c881d1697 0x18fc40f459f8b3e) (w 0x150c137463f82e6 0x2d4608f823a969f 0x11c00481eb0282 0x25e457d844d0a22))) (q (q (w 0x2d424bcc2cd03d6 0x14845178009008e 0xa9c1558afb8282 0x25436b4b5392f2) (w 0x217412e825f02e6 0x1cf25aacb4d0b32 0x25e423e85390aba 0x141429c455d96a6)) (q (w 0x174e0b985d28e7b 0x2d2a4bcc3270f29 0xb7c1d94b4b814a 0x9442ae4b5385c6) (w 0x2d5e19389228abb 0x6e25acc299169d 0x147432e4b5b82de 0x113411780090c96)))) (q (q (q (w 0x24c4262856d03d6 0x2d7629f856f0aba 0x29225afc24b15fd 0x2d7c1258b618a3a) (w 0x1c5c1f0871296bf 0x1c5a5b1c0090caa 0x3e433f4b658012 0x57c22f40fb81f6)) (q (w 0x1af20afc43d16be 0x14743d74b5f8a3a 0x57a5b4c7ad16cf 0x1b0a0afc44b0ade) (w 0x1e825b5c09d014a 0x2dbe3cf8b6d8a3a 0x57a5b8c0970d91 0x14fc2ae8b5d093e))) (q (q (w 0x15662ac84c482bf 0x24e25aec56f058e 0x1b542de8b739136 0x2b3443281ad0f32) (w 0x2dd61ec8373080e 0x2dde07480ed0d25 0x2de60d688191039 0x2de40268b610d39)) (q (w 0x2b2c5ba8b7716de 0x70429f85410aba 0x5cc5a1814103ea 0x7ac2a18a51168e) (w 0x36004800c96eb 0x25525b2c7a716c9 0x794498824b16ea 0x155c26184c503d6))))) (q (q (q (q (w 0x57e2b78b5d02be 0x57c2b785590599 0x156628e87ac898b 0xd52498c2a7059d) (w 0x1d72427c1ad109e 0x2d763ad89558a3a 0x2dd61ad8acd0b09 0x2dd426185570859)) (q (w 0x117c22e814305fe 0x70429f843d0ade 0x155e26281e5000e 0x1bc45bac04d16f1) (w 0x5cc15382cf01be 0x1ea43498b650e72 0x150c2ab87950ea2 0x7c40e0815f0a82))) (q (q (w 0x13140f281eb03ea 0x1f2428e87ca82bf 0x5cc0788b748aaf 0x1f2434d86fb0e73) (w 0x1a7439c86fc96f7 0x7045bd851d0f96 0x1c5b78b5d03ea 0x14fc26281e502be)) (q (w 0x57e2ae85430a82 0x1f6a262c4ad08bd 0xc443ed47398626 0x1c3c22887da96fb) (w 0x247c46c873905fa 0x1ce61c7854507a6 0x2a5448fc0591005 0x2e060e682c296ff)))) (q (q (q (w 0x22ea5c1c15508d9 0x39451d4b8580b2 0x72c02688b2970f 0x140c2e5865a9713) (w 0x14f210cc219040e 0x14da281c53b109a 0x1dba2e5c44d0892 0x1db232dc8e50fc6)) (q (w 0x7e2413c7cd104e 0x122c095484d82ca 0xb8c177899e91cb 0x5fc5844b8b85ca) (w 0x83c2784b8d852a 0x2e460f482d0971f 0xf1a47ac13b11e9 0x67c03a4b938fee))) (q (q (w 0x13406c4b95834a 0x2dd25ccc0a5172f 0xf942f94b9b82e6 0x2e7e12389de973b) (w 0x17d2495c2891255 0x25825d0c3e707ca 0xf9c5ce49618772 0x2e8e2668ac6973b)) (q (w 0x13e627c85010c65 0x45a25fc4bf05f9 0x3e0d581ad001e 0x23aa18dc31b0841) (w 0xb0c2f188c306ca 0x15e42d7800e8a03 0x126619d84988c67 0x2b825d2c5250aa5)))))))) (q (q (q (q (q (q (q (w 0x154c46686790a5a 0x149c29285ee919b 0x28c2b94525919a 0x16ce0a485b28147) (w 0x17be30c819911a1 0x233621884011519 0x75451c4ae1886a 0x2ea60b78918974f)) (q (w 0x273a5d5c9ab11fd 0x6f24e7c6731136 0x12bc2b84bad8092 0x2ec642f80dc975f) (w 0x7041614bb384c2 0x175444080d6976b 0x2ede143809504be 0x2ee605283df1265))) (q (q (w 0x12e421284890b91 0x178c2f288c3108a 0x2eee30a89388b93 0x159a5deca29101d) (w 0x174a5dfc53f0a0a 0x12240954bc1864e 0x27e04f80a29787 0x6ba051c3df0aa5)) (q (w 0x1645d94bc58382 0x2f263278a38978f 0x11825e5c8650861 0x20640d64bcd887a) (w 0xf7c05289ce979f 0x16a25e8c0a510ea 0x7342804bd385d2 0x128423d450184fe)))) (q (q (q (w 0x2aa223dc4c70992 0x11ee23d837186e2 0x852554c17304b9 0x1f6130825d00fa) (w 0x53411d8ac51049 0x9760b58984842b 0xdde23883770991 0x14f24c2c52b096d)) (q (w 0x8ac11d4bd588ea 0x148c25b4227844e 0x2f6602c881c97af 0x2b1a43fc32710fd) (w 0x14445634bdb828e 0x236e0b988da97bb 0x246e1ef891b1731 0x25a25efc803084d))) (q (q (w 0x2ac58d49698302 0x9d40cb82b897c3 0x20640d84be384e2 0x273c2cc4be581b6) (w 0x2fa602688ba97cf 0x3422ecc5d90521 0x13dc4f24beb8052 0x68c0cd861893cb)) (q (w 0xd9c1b2869897db 0x25b6049896c97df 0x2ca248ec0971239 0xd9c2134bf18752) (w 0x5ec0ec81ba97e7 0x28ee02c8a3a8377 0x36a5fac46f0a79 0x51c0de4bf780b2))))) (q (q (q (q (w 0x240904bf983be 0x112c2b24bfb8282 0x2405a4565889a 0xa8414e8b6497fb) (w 0x24761f0891c97ff 0x30060e5805111a9 0x2a524bec1cd12f9 0x2572601c97d0c4e)) (q (w 0x2912313ca950c4e 0xd943974c05839a 0x301e147883e8e5f 0x1a42604c3271299) (w 0x1bfa605c69f07be 0x25c3ce44838906 0x20443634c0d8db2 0x2eec4f946c784e6))) (q (q (w 0x1092608c3e1181f 0x20444f94c1387b2 0x305e28e87d6982b 0x1bea60cc51d0f3d) (w 0xbfc5994c1b8a3a 0x30760a58ac69667 0x11725e8c27f17a1 0x2cfa60fc2e505be)) (q (w 0x1b6a59fc0091622 0x143c29d4c2187d2 0x2d464128b509847 0x1c8246ec8dd0f95) (w 0xf0a612c2d705b2 0xca41e24c278c26 0xa6c52b4329878e 0x193c4a84c29853e)))) (q (q (q (w 0x30ae54a87d092a3 0x15a2616c0090ca9 0x5cc5814c2f87fa 0x30ce004864c9863) (w 0x1e5c38887771011 0x1f341ef879a9013 0x1c0e17f8702986b 0x1b2a61bc6671335)) (q (w 0x5cc4c94c3981ce 0x30ee1f086ca9327 0x24e261ec49d1361 0x6545fd4c3f87c2) (w 0x310e155841e9883 0x39c622c09501b1 0x305660a861a988f 0x275261fcc3f01ce))) (q (q (w 0x1a5a624c327012e 0x312e3ab86f71732 0x1bdc36b8059188d 0x39c5a64c478eae) (w 0x1d3c37786d100b2 0xf8442889f2989b 0xaac1538b00989f 0x2cb659686f898a3)) (q (w 0x1f6436e89eb0f41 0x19f24f5c75d0f96 0x1b7437e8c53812a 0x313262ac75d0fb2) (w 0x5cc3e34c5793e6 0x1442e84c598eb2 0x25ba62dc69315fa 0x4ec0fd4c15982a)))))) (q (q (q (q (q (w 0x2dec3ad4c5d826e 0x1643734b7b8a3a 0x1bfc2e886f898bf 0x28b43ac4c618dce) (w 0x318e1f48b7e945b 0x2a5262bcc570d91 0x2543404c6587d2 0x319e52081cf0d12)) (q (w 0x239a625cc4b0f35 0x2e6c34e4c698ce2 0x31b614a8b9098d7 0xb3248dc0f11235) (w 0xe6410c4c6f83d6 0x27c4008855300f6 0x226c33980bf0cd6 0x27cc2cc859510ba))) (q (q (w 0x1ee143804d01c6 0xe6607980ed0d55 0x19ae07981030d45 0x1ac43548bd90d45) (w 0x7bc1258b0093e3 0x31c616882cf03d2 0x1b72639c0090e25 0x1a8248ec7a1123a)) (q (w 0x1b0a63ac0ed01ce 0x3e663a86a301f2 0xb3c16681f50221 0x30ce3dc8c3298ef) (w 0x1641b280951281 0x250635086bb0d52 0x1d72639c79918e5 0x27c45ec8c79877a)))) (q (q (q (w 0xef458049f194da 0x1a741de867e98f7 0x31f6211842506ce 0x2d6263fc24d1085) (w 0x2d662b28b1117f6 0x1a02006c6950019 0x3ee07d86a10202 0x320636083bd0fb1)) (q (w 0x20445b58aa7188d 0x311e30f88570c56 0x315e3738c5f18ad 0xefc3158c471022) (w 0x31e663c86a8988f 0x2b92641c3e90db9 0x2b96213842307be 0x32163e983e90db1))) (q (q (w 0x321e63e83df1901 0x32260f481f51865 0x2b92641cc830fb1 0x306c37e4ae5990e) (w 0x1a8463286ba990f 0x7bc0838a8298cb 0x323608382d29917 0x59c2c44c8f83de)) (q (w 0x1b7c02c89f29923 0x10941b287f09927 0x1a8a64ac4190846 0x19fa64bc0f10202) (w 0x326664b868301da 0x6ba425c24f1095 0x89c5634c9b839e 0x36430a8aa6993b))))) (q (q (q (q (w 0x33c1d5808c993f 0x28bc02340cb8196 0x41c0f482ca8757 0x26ee08389ba9943) (w 0x328e15482a518e5 0x329651b8bef17bd 0x224a380c2ad0e01 0x30bc0884893808e)) (q (w 0xb3c16681e9033e 0x310e09d8c42985f 0x2c445a788bf17f5 0x15942a1855d1886) (w 0xabc2b44c438532 0x7bc272811107fa 0x4d416782cd150e 0x35c4008c94855f))) (q (q (w 0x20061e7809307b2 0x1f6a653c45b09e9 0x8ea654c58908a6 0x20041eb4ca7994e) (w 0xc0c22c84be9003 0x200419780350fb6 0x32a45c58ca7104a 0x151457b838f116e)) (q (w 0x32a607684bf8a1a 0x2984655c4590fb5 0xea45454cad8a8a 0x13c2657c82905ee) (w 0x9441c78caf046a 0x1742654c5451952 0x1341b58caf839e 0xb340f781109963)))) (q (q (q (w 0x4d409b82b7059e 0x315c3f98c4c9967 0x32de3158811196b 0x248a65cc3df16fd) (w 0x31cc3968a5107be 0x231465b8c949977 0x2b945364cb78832 0x3643f4861f084e)) (q (w 0x24c0838a3717de 0x162265ec0d101a6 0x33065598cbf88aa 0x15c466084e51371) (w 0x330e22983b289cb 0x15c42728cc58b12 0x2d1c1938cba89cb 0x29b45f94cbb98e6))) (q (q (w 0x2b9663e8ae51816 0x217430f896313d5 0x106446285990fd2 0x3134052894e93d7) (w 0x23144f589f118ae 0xb3a626c0ed0832 0x4ec1188ae9163e 0x8ec22d8adf09de)) (q (w 0xef44a74b1f895a 0x29441d583df014a 0x253e0768c730e5a 0x103406283410071) (w 0xb3465e805f032a 0x2424154803f020e 0x82c0468825129e 0xe2c5c58419163e))))))) (q (q (q (q (q (q (w 0x3b42728381189a 0x15c42568ca90352 0x1240f48916929f 0x20444f880db194a) (w 0x3254178862b003a 0xfc65e83d9081a 0x10645a482a90262 0x92c04684ad1716)) (q (w 0xe2c2b8894f046a 0x3b42728381189a 0x200c572494f9952 0x24240838b1f946e) (w 0x329c1058047196e 0x22dc65480ed09ca 0x24262b884ad129e 0x2d2612580471691))) (q (q (w 0x8d453084590765 0x253c27285711212 0xaa41528cba89cb 0x41c5c281c10596) (w 0xb2e11d8143163e 0x26e2484c2a91941 0xaa4441494f89be 0x125451b81111176)) (q (w 0x115c2c448838352 0x253e4a78ab30766 0x13864a784e11371 0xb2c4a7c9eb1969) (w 0xb9c4a742cb81da 0x3b411c8b1f15e2 0x32a427082cb09d2 0x1192165c4e50ade)))) (q (q (q (w 0x253e11b84e58762 0x16406d89bb13d5 0x3b458f8cbb03d2 0x32a4165824b04a2) (w 0x2c7c6478cb68597 0x26ee1278729166e 0x13846598c8f163d 0x26ee12784191376)) (q (w 0x27ae0f78c8d1965 0x32a407689bb0595 0x1d7c05287a28597 0x1f2c658869c9377) (w 0x31e464083bd0fe2 0xd0e1a184c694c3 0x41c16782a515dd 0xd142064c4d9212))) (q (q (w 0x274e08389d298af 0x2342647c14b1305 0x2943444ca188e6 0x36c06b804d0d22) (w 0x25141078cc09953 0x2c3c5c681249967 0x151c45f8cb315be 0x83c6478cb3841e)) (q (w 0x1622165c1a90596 0x32e43264cb588de 0x2ba265bc8630e26 0x12540fd8111054a) (w 0x32fc2b84cb98276 0x5cc02c8be49977 0x2265ec7070cbe 0x33060d48cb91106))))) (q (q (q (q (w 0x1f343e38c630dad 0x331e11889b898c7 0x31640b9832b0ebd 0x167446185bf0362) (w 0x1624233805901b6 0x32f46608c4d18c6 0x9444608419196a 0x175a660cab30286)) (q (w 0x3302664c3e9012a 0x8a44dc4cc181da 0x33061658cc10422 0x29b453580110fa9) (w 0x108c63c8c81077a 0x217444d86730c3e 0x231406d85990fd2 0x106458f82e700b2))) (q (q (w 0x2d84580401181da 0x5d2666c9d31997 0xb3416981110552 0x28dc45d81c115da) (w 0x333e62a87ca82eb 0x14742118c210fad 0x217430f8ccf077a 0xb9c5fb85990fd2)) (q (w 0x3b420c8cbd02ea 0x50c66084ad0596 0x32944418c7a82eb 0x3b420c81a91972) (w 0x14741b287ce9107 0x217430f8ccf084e 0x30865fb85990fd2 0x31ee517851d0f79)))) (q (q (q (w 0x16641de885d18a9 0x31566318bf71842 0x3b44418c7b189a 0x5d40a182cb1982) (w 0x24f426341758476 0x2140f5835b125e 0x14540488ccb084e 0x21420d8356810b)) (q (w 0x1124458846505fe 0xf6426284ad143a 0x164c302861f18fa 0x36c2cd859d0fd2) (w 0x10f466080ed146e 0x8dc125823d0596 0x147434e441b82ea 0x134631c69b1107))) (q (q (w 0xf640424cbd81b6 0x1fa42c9861f0846 0x2160768bf70b36 0x36c667c85f199d) (w 0xef457f805913a6 0x18a42328449010a 0x3b426284ad1162 0xb2c660841b087a)) (q (w 0x5d411b824b047a 0x329420c8a60810b 0x3334610441b81da 0x2dfc4e98c82898b) (w 0xef43f887c115fe 0x106c0768419098a 0xb2c0ba824b010a 0xc7c1e840859982)))))) (q (q (q (q (q (w 0xbfc1d880ad06b2 0x12b44588465104a 0x181430f8c7d07b2 0x28dc06d859d0fd2) (w 0x8e411a80ed0022 0xf42008c2cb087a 0x204465e4175815a 0x7d4008441b8c56)) (q (w 0x2ba411a841918ee 0xb2c1088239044e 0x41c0768c548023 0x89c16780111972) (w 0x21411a82390422 0xb2c20c81a91982 0x2161b3869a8023 0x1d743ec8bb70db9))) (q (q (w 0x1d6440e879c898b 0x2bfe28e87ce94c3 0x320a610c059035d 0x31562118adb15fe) (w 0x31f63af81730f99 0x2f7e02c836517bd 0x307265cc7d101da 0x93c1658c1d826e)) (q (w 0x93c60e40118022 0x1644018422997b 0x1f64668c3df1983 0xa4c5b04cd38f42) (w 0x33560fa84d7059a 0xf4497893d034d 0x4c4208808b02fe 0x22c4232829513a6)))) (q (q (q (w 0x92c11b85151996 0x28740fa8aed19aa 0x32d466984ad163e 0x152420c82cb087a) (w 0x145607680110e52 0x22fa497c0591821 0x2c7455748bf8412 0x2314660493d9622)) (q (w 0x2acc6268cbb0a92 0x230420c8ca5127a 0x2c7426b4b1f84a2 0x22345774cbb9622) (w 0x330645f8cbb0476 0x231428e8b7f0f9d 0x3134660854919a6 0x6a463d8cbb0476))) (q (q (w 0x25b462a4c7b8832 0xa544e9856f04e2 0x8dc11a8ccb15e2 0x2c7c6528c7b0496) (w 0x4421e851501da 0x2bfc3e845158596 0x230449e8ab292db 0x2b3c394493d84a2)) (q (w 0x7c416681370296 0xd944b64aff849e 0x315628e87d0963f 0x2cdc63dcbdf12d9) (w 0x3b4165851515fe 0xb9c20d8ae48a2b 0x29ba20dc7290a92 0x1a74537c61f06ce))))) (q (q (q (q (w 0x92c66589d315ca 0xc9c6088a6b0836 0x152453680ed00b2 0x32d41de87cb0e52) (w 0x106e16585150022 0x22fc28c83a51989 0x94429d81a90ae2 0x304622b8a1a95cb)) (q (w 0x2c440048ab30a26 0x94429d85891182 0x44405580d08a27 0x7a40ce83a9075a) (w 0xa5455785190e4a 0x152465b85130276 0x94429d841915ca 0x152423483d48a27))) (q (q (w 0x167453688550c0a 0x36c1ec83df1906 0x164640825916fe 0x144c234c7d106ca) (w 0xef400882cb01da 0x2bfa20dc41b0a2a 0x11a2165c41b0596 0xef420d82cb166e)) (q (w 0x4607680110a2a 0x19b2165c2ab18dd 0x2dd434e441b895a 0x247416687010382) (w 0x31443ae88dd0f42 0x2dec5b744698352 0x31dc16687010382 0x14562a0855d0832)))) (q (q (q (w 0x14541538aef159d 0x2bfc2ae82cb08d2 0x1ca40af84490a82 0x7ac267893e8597) (w 0x2c043d080a5093e 0x1c82234c55d0eba 0x1e7c02c8327014a 0x14743ad851d0f92)) (q (w 0x8dc23282ff08d2 0x12b421e82cb0496 0x1ca42a0841b15fe 0x2a82165c0ed0022) (w 0xb2c234cc43049e 0xb2e00881a90836 0xb3438081c118d5 0x29c2267c55d18ee))) (q (q (w 0xecc2ce82ff0c0a 0x131c1ad894f0fe6 0x92c580849f03d6 0x15046288a6d099e) (w 0x106439484ad15fe 0x106c21e855d0f96 0xef4551855d18f2 0xb2e00880ed0596)) (q (w 0x20041e980351049 0x133e439838f194e 0x133c28ac365102d 0x187c211842707b2) (w 0x32943808bf70fd2 0x133e336888b0a7e 0x20063368cab1405 0x187c2118515084d)))))))))) (q (w 0x2c3c4e98bf70fd2 0x119c5124817994a 0x13d427b83b10a66 0x8f429f88170ace) (w 0x108c1ec859b0cd2 0x13d65fb87e90c3e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,4427691501835755520039),(3,1425454),(4,1026919682631073931),(6,810742502202146832),(7,11143157505202449629224),(8,9298028261207164837913),(16,18943669321190374361728578988364128290),(17,100957481266341228285886534),(34,626473225306158197038409457805),(35,1026919683100868776),(37,82209907429036952849022983),(61,20771621551100221182406549306788233233),(62,6368958896100940945220405467365416),(63,76473745672681269380055234),(65,15532527832722422530067),(66,1089950282312065105),(67,703177750965524787600633831443),(77,1139547611231699131),(79,117570471193471488694116358),(81,14020088509750865256508),(89,111612913746075),(97,130855172120675),(101,6936786507619185672332),(106,32342123342418310018056206),(124,10469777441),(125,85771571437601),(130,123158188392481),(139,161630893957126),(143,13020487818),(144,13020520586),(145,138005152481459),(146,1859722),(149,13355929156955920621615),(150,122105197422654854925770786),(151,13020504202),(152,13020536970),(153,13020602506),(160,107214464712872),(162,23757471843),(175,1139548710609158337),(176,13423141001),(177,1094498417932353582),(182,8597119583838905966732),(186,8117553796212875042955),(187,9298280542513038762185),(188,10994736881380184383498),(193,95669055742090),(194,102266125508746),(200,212523165492200682788326650029407069528578917757329434),(221,8781492448434943303822),(254,1080969475564880016),(255,106696890622551815101317200),(259,1378164161628233746),(262,1121529913046163637),(264,133053390684339),(266,1071963376291545263),(268,4427745561524495081490),(270,13020520603),(271,114859759342597481028821024),(274,1126002723596443818),(275,12685058214),(281,619041957887140688031462580397),(288,11806479223652350337056),(290,4237577169922119083631047376055497164277121058),(292,74957828291418468139728920),(301,109411771653769707727052827),(302,130857051824297),(343,344407298567190971855774012694474385678505),(357,8892199891585554702361),(368,14631403723),(371,1085473625417687185),(372,14794739153262386675778),(373,1135039612551176393),(384,179225227747334),(394,13356040329),(397,7708187196958688130282974519984208),(404,7017998479299053705291418459914246),(405,13577366650333239771233),(406,5132068675008003042503825859084482),(408,1117024664621220008),(409,1126020317459988618),(412,309514329630138468605683433504),(417,8892402614602286325936),(440,8892357580805304238225),(443,1085498365570318481),(449,309514329630174497402702397472),(451,1522279351851835410),(456,133055538430163),(457,240188176272918691969226989599),(458,13023910276129325015114),(460,105559626096671),(463,309519165923712737481087778833),(467,13097638680886774136866),(469,6789212565475876470904),(485,1126033510123397274),(520,1135030266232520860),(521,34156139337730741036646417),(525,16980533489),(526,2434178864865468816020628893401122),(527,626473226892803397595906343085),(532,2535581007247682056356713288040480),(535,8412710713539151020189),(541,15906513073),(542,1982691),(564,9335142504910961467566),(566,1621361843598065704),(573,5050916750347700426093199841665169),(575,138554573168844),(577,1135026959375114270),(583,1139544311555596466),(585,139104932921525),(586,72542670448848202592682128),(587,13429734148749316948012),(588,2515288693821595332952751874785324),(589,297137347420929252496962289698),(594,138554573168812),(595,1080959577744744497),(596,131957301805228),(597,138554371711148),(602,16712106185),(606,1013422079767593006),(607,623995230123916447445967699999),(610,623996740063539188493866762271),(615,42041764586501208153113571943323533343),(619,869297544769175725),(624,138005421383873),(626,130857052037286),(634,12706343677697599817281780987190380271731728805845793172095007),(636,309521584144376938896866738210),(639,34155991763778153507848224),(640,309519165923789298674753200160),(641,1121520015294005408),(646,16309428443),(649,343046002986612170317757595760651892162591),(650,8855419025867768832081),(651,1117027414004367540),(652,1135041812513849524),(653,1135043461982617780),(655,26106331250),(658,37783396411922745173442592),(663,1071953480082866345),(664,1020099166546597742856454406176),(683,16644980842),(684,133055940337760),(686,139104932995265),(690,139103590383803),(697,14351864145614343323654),(698,37783101309053563100954672),(699,1720521),(700,14315123789751604543522),(701,14942159955973048975366),(702,15089733908562725388294),(703,15089887040847405711394),(704,1878104952422088730),(705,3023169),(706,2951794330158877687822),(707,3547451),(708,16712007873),(710,3481873),(711,3547409),(712,14499591230488700059682),(713,3449113),(714,3416349),(715,3023135),(719,4421951548721748129503201106059278),(720,238046415151118),(721,14647165183078376472610),(722,14794739135668052885538),(723,14499591248083033849922),(724,26844528754),(725,26307657842),(726,15973703867),(727,3186983),(729,1121527164266995881),(730,3350823),(731,11031603344631304355874),(732,16712097973),(733,1445681871819456526),(735,3481903),(737,1364652816480206896),(738,34458075442046894512341010),(740,6511279955996864819152294406127648),(741,2040037),(742,237499880882190),(743,3383611),(744,309519165923712734181814820878),(745,32644945066126123295170586),(747,309519165923766777377276010522),(748,2515266397298923014271456770277404),(749,3350845),(750,1130563),(755,3547457),(756,619038936494991912686215995546),(757,1139544860909068461),(758,27112964210),(759,76171514199768713013887147),(760,27381399666),(761,14942313105852063088706),(762,15052993570294320398402),(763,3187015),(764,15237519564974471209034),(765,3318087),(766,9335178535360200933549),(767,3219787),(768,3023183),(770,3481935),(771,1026926830597578927),(773,34458075586179676921987090),(775,123616834470152191827386402),(776,13614206086488030666826),(777,2842945),(778,2842911),(780,136905372827824),(782,1130526),(787,4169450606599229636640),(788,130857051955366),(790,3219811),(791,3285357),(793,6125535304028468298201679662481442),(798,3383659),(799,32644945066125572801159182),(800,3481963),(805,16241475698),(806,16107257968),(809,133603213639846),(810,10470113308),(811,133603213525146),(813,8855301942176215605295),(814,16644128888),(815,1130602),(816,1876106),(817,136355885244595),(818,136355885326525),(819,2842959),(820,3449209),(821,6510092321),(822,16980533486),(823,1139516821147566234),(825,3416445),(826,11806208973589243494429),(830,94905289007684416478355482),(834,133055538405577),(839,133605428519114),(850,1130520),(866,95669055742107),(867,1072131638821683270691806502926),(881,9224214307853307166858),(882,911199133549191299056666550380),(896,1139516820946133137),(897,233659576221710),(899,12483379258),(901,12886032448),(902,34156139261156903793066016),(903,1126033512673812693),(905,14630862938),(907,15033516128),(908,1126033512673747122),(910,2951812335760220307470),(912,2730433392477196206094),(914,136902151209120),(916,2048241),(918,1135006073687965820),(919,4169432588352093552672),(922,1950108670390173727),(924,1094502817858281626),(925,8892402627796627038377),(926,1139547611231748280),(927,76473782579687914745856205),(928,626472622208523625060424384684),(959,133605764063437),(961,1292583126337929242),(1005,16309248198),(1006,8264925050529462878257),(1007,13429788191944845393964),(1008,106114684551229),(1009,864786795631353905),(1010,1504264404458881094),(1011,1720391),(1012,3383583),(1013,2629919),(1014,1630397080600928354),(1015,1292568831210160160),(1016,1117024664016519257),(1017,1288079525166710815),(1018,86447346669393527331102785),(1019,1562782060006162458),(1020,1292568830941724704),(1021,8264979067335235330075),(1022,3383599),(1023,12986944725439260139551),(1024,139104530161842),(1025,194065950040078),(1026,2892091),(1027,16980492475),(1028,539769061058762446553242501160),(1029,1558304301117038674),(1030,1126033512271143114),(1031,9335079443522806939842),(1032,3547423),(1033,626473226892803394847127330996),(1034,11806425149669892284448),(1036,2482463),(1037,8855139778499468304443),(1038,10551947470165694996494),(1039,11142315338119512449038),(1040,91280762353385084899541006),(1041,4624946526731039330177480918401192),(1042,13020586122),(1043,96723363592932890121797680),(1044,1135043461982617785),(1045,14020088512500382261301),(1046,13577348635934796931113),(1047,1364608281359892494),(1048,1139548161054187691),(1049,19647258443765338347929626),(1050,8154325639884241059904),(1051,130857454813359),(1052,8338793078423386849326),(1053,16980492507),(1054,176473763995662),(1055,2398346971950310744078),(1056,3121505),(1057,139104932528309),(1058,3514721),(1059,2892097),(1060,4464548965583463874585),(1061,132504104542368),(1062,8855301948225745174700),(1063,2951812344557387202574),(1064,1292586425543950368),(1065,3121473),(1066,86322065391674),(1067,3383643),(1068,2892123),(1069,9261387048868061602004),(1070,3416379),(1071,2580767),(1072,3121499),(1073,16912564348),(1074,9335079445721964413122),(1075,1085498365033439402),(1076,1589806406616612896),(1077,1445681871819423758),(1078,9335178527110843547804),(1079,107214867234971),(1080,954875284611940490),(1081,137453719216323),(1082,1414228693312036890),(1083,139105000005852),(1084,106115020226720),(1085,3547439),(1086,2048175),(1087,13355929156955450859567),(1088,3514655),(1089,136349106462736),(1090,15570878639),(1091,14315123807345938333762),(1092,139105000005820),(1093,139104933011640),(1094,9224241334399545000109),(1095,137455262802098),(1096,136355683762240),(1097,626472924476817994559859818664),(1098,19647258394225192422604814),(1099,3383631),(1100,131957301805227),(1101,3416411),(1102,1135044010932404336),(1103,139104933011688),(1104,2744607),(1105,157785287868430),(1106,1085473625686253728),(1107,1139543209829310624),(1108,11745443982),(1109,1134992872366907451),(1110,8929061886975671803965),(1111,13577925135720098955312),(1112,15973507238),(1113,2398328957551801262094),(1114,8265123215508995563547),(1115,137455262802130),(1116,166578159345678),(1117,1771099121151472033806),(1118,8781487944834846146698),(1119,1126006022265544878),(1120,16711983288),(1121,3481969),(1122,1135030266030686301),(1123,11806208971939372072977),(1124,19647110820272602746191886),(1125,6494024117452704669832),(1126,68917073694226017743511697),(1127,9298010295746184970396),(1128,9298244511517264707756),(1129,9298244511517264969932),(1130,19647258394225192691040270),(1131,309519165813032273038830600224),(1132,137453651910810),(1133,32340979549718945017839630),(1134,1116994973847191595),(1135,14020088509751603503133),(1136,3416427),(1137,131956496572573),(1138,109412398870107956040917039),(1139,14020088508102268911676),(1140,133605361270938),(1141,13577366650333239574576),(1142,8412728729038447247554),(1143,7084252354570109820987),(1144,8855301946026721869968),(1145,7084401006900703273116),(1146,136352328261805),(1147,7084387452663326171179),(1148,623997044361407792359927455888),(1149,16711614569),(1150,136901547139241),(1151,8892357587952331268290),(1152,1135044011537268948),(1153,15101173920),(1154,1135043461982617789),(1155,8818412964777196601498),(1156,869295894763380881),(1157,1139548160517701693),(1158,29319845722916825407553568),(1159,13577348635934797078569),(1160,9335178535360402260172),(1161,1558296054712582215),(1162,16712106153),(1163,8154384215269987958920),(1164,8781519470032506200206),(1165,309514329630174494103362068497),(1167,194066956681247),(1168,133605831098555),(1169,3394610777814538125343),(1170,9224362949183415091394),(1171,11806479192865420607517),(1172,626471413319597518921848758476),(1173,123617277192009961460531234),(1174,37783101309053563839332412),(1175,32342344752895036838109213),(1176,1139516820946329760),(1177,3579082725447983947802),(1178,13356005721448725102666),(1179,1121528814340014256),(1180,12765628834750780399645),(1181,76171219038349435975999696),(1182,9187347846251052056721),(1183,3579064711049474465818),(1184,4868238865722701092873048129003544),(1185,1288061931168718877),(1186,16309403835),(1187,702640708921843736),(1188,1139544862452711644),(1189,62871522110316105037914252),(1190,12765709902292852490266),(1192,1855611147165237296),(1193,1126034063570518203),(1194,136351925035066),(1195,184170345390094),(1196,4169450593403546238990),(1197,1126002722589589565),(1198,1657386792527921249),(1199,132507124908201),(1200,1585333595798052896),(1201,12987052816778924392473),(1202,1139516820946157725),(1203,136904768766150),(1204,9224218816400803995787),(1205,16242131145),(1206,136355684155504),(1207,12765709907790410276893),(1208,4612172457219889520669),(1209,940931148534689183821508083744),(1210,1504381501306388552),(1211,4169450606599229489222),(1212,1008926170479853643),(1213,16712081577),(1214,13577312604388260847663),(1215,1562802403186180128),(1216,15906644173),(1217,106114818842790),(1218,13577348635934797013040),(1219,37783212016548400826384464),(1220,37783396483989137116569680),(1221,16712106225),(1222,1139547611231781084),(1223,1855536378965262368),(1224,123615100291544634567647238),(1225,94904624852840169098043423),(1226,1932097572630626384),(1227,1292591923034980366),(1228,136902151209136),(1229,12765561280205473407007),(1230,8412728729037172129949),(1231,76171551124784806201295058),(1232,1589839395187032124),(1233,1508759207657734176),(1234,3579082725450802528270),(1235,436899746356125713),(1236,37782916796570231252451357),(1237,136905507086549),(1238,9335079443521531822237),(1239,1418702609883824188),(1240,136905372827856),(1241,8412728721890346549405),(1242,1288047087694594065),(1243,2951794321361710825489),(1244,16712106177),(1245,9298140900131283918875),(1246,16309428411),(1247,11806208973589042167833),(1248,1126033504149856307),(1249,1085463728873414798),(1250,95669055742095),(1251,75262421235841874316984368),(1252,8117414157133615824923),(1253,9298280541963283046608),(1254,136905171419337),(1255,8458383848191200402402953375744026),(1256,2951812335760220307473),(1257,106114483200145),(1258,4169297444625050714129),(1259,4169297444074959347729),(1260,32342160285446053338234897),(1261,9298280542513307353309),(1262,4612194984015260246045),(1263,11806353092076122865689),(1264,1139540462862344379),(1265,106113609998385),(1266,1878135743177261116),(1267,869295895300276381),(1268,9298280542513911333085),(1269,76170591646363654898917521),(1270,136904768766153),(1271,16711958729),(1272,5801383230797183084556069084856351),(1273,10551947455322220896270),(1274,1292568831210225696),(1275,2398346976348357255194),(1276,76472970792326687394119834),(1277,76473782579687914410311892),(1278,1360178899908419598),(1279,134706416558269),(1280,34155991687194967395319822),(1281,133605831172274),(1282,157232310509585),(1283,139104932921557),(1284,2039977),(1285,1085473625619144864),(1286,13577366650333239771216),(1287,1126020867820175387),(1288,130857454813369),(1289,11806479192865622065184),(1290,71939498851661743459262602),(1291,34155991687204313848217632),(1292,66498742345067554189582476),(1293,133055538430150),(1294,16175087817),(1295,1085473625686147217),(1296,11806479192865622130720),(1297,16980517083),(1298,127558517047481),(1299,1026937276964856002),(1300,1085498367919333552),(1301,626473226745148367570164220060),(1302,8855274904080005603375),(1303,15369437304),(1304,1121528814340161702),(1305,9335178522163913654445),(1306,4169279430226541232145),(1307,9664061455),(1308,1657386792259026961),(1309,4169256925423617703967),(1310,1130531062839468198),(1311,1126034063570518235),(1312,1080966175620202523),(1313,1504264404458881038),(1314,105557411618831),(1315,8929021365024385925136),(1316,1089970077414260850),(1317,8929093425371431690354),(1318,68915929924028158407221423),(1319,71938059974096597565096074),(1320,837768498281513018),(1321,190770636734478),(1322,71939498793112749145948328),(1323,98967590600734),(1324,37783101309046965628436494),(1325,37783101309053013345042446),(1326,37783101309053011197304846),(1327,864790096045736000),(1328,708174246064032542235635736590),(1329,1085464278964977830),(1330,833262149740863630),(1331,1071958427885191337),(1332,9298172442926029996188),(1333,1116978476005138460),(1334,1117012560865607769),(1335,1589823999741927438),(1336,1504261105521393734),(1337,1504261105521393678),(1338,8301958174457740894356),(1339,9298172442926768193692),(1340,1139547611231781052),(1341,869297544769216672),(1342,9335151511560124850348),(1343,9261116808148521705641),(1344,1135028616763613340),(1345,1121502421899878560),(1346,68727060930590),(1347,9335178535360401997996),(1348,96216999387166),(1349,1126020867820241100),(1350,8412728724089973784721),(1351,1085466478122491934),(1352,1008923428546740368),(1353,9224218816401005437067),(1354,1585329197751697440),(1355,71937949248595609076981926),(1356,1085466478122246174),(1357,1139516821147680944),(1358,132506990543024),(1359,8892357587952868163778),(1361,16980517051),(1362,9335174027362191507637),(1363,1558304301117038618),(1364,11585037196439035723823),(1365,990912328639144093),(1366,9187528012779088347330),(1367,1121502422638133421),(1368,76473561164692741804105885),(1369,136902151127206),(1370,1117024664621293736),(1371,66526963769374),(1372,106114684625056),(1373,1914091971019145233),(1374,1080987620392738960),(1375,138546787344459),(1376,134702523916454),(1377,1139516820946280621),(1378,1071953480082833547),(1379,1089973376754548902),(1380,869298643206905886),(1381,1085473625149415454),(1382,1085491219280551951),(1384,309514329630138468605683433501),(1385,136903292166328),(1386,873801144060993707),(1387,9224245838549129486490),(1388,869297544769044637),(1389,1585329197751664672),(1390,14161338506),(1391,76171551124784806201032882),(1392,8412728714191080497297),(1393,139101174407344),(1395,8781717634463827353766),(1396,106115490029744),(1397,1139531666702287002),(1398,132507124932784),(1399,1026919682631073959),(1400,9150666055327558205606),(1401,869283245211238416),(1402,869283246352506910),(1403,16309403867),(1404,9224471048770557460647),(1405,1121497474366013608),(1406,1008885488952279121),(1407,133057081778345),(1408,1116991675178483832),(1409,1630361895557619754),(1410,1071953480082833552),(1411,139104395681967),(1412,133603280773290),(1413,76171551124784806201090233),(1414,133603213639849),(1415,124806650757288),(1416,1026923531391565992),(1417,869297544769167533),(1418,1135041812513841332),(1419,9150566931049000927325),(1420,990912328102273181),(1421,75566276283478535056892058),(1422,8412584595155989176465),(1423,1117025764601765969),(1424,10403045406),(1425,1657452763560673297),(1426,13577366650333239312401),(1427,136903225057464),(1428,1135041810500378803),(1429,5132068674705845428602065605001393),(1430,1080943078694838302),(1431,12349489327),(1432,106115557187614),(1433,183632469221390),(1434,16711614633),(1435,16711688361),(1436,619041959104621292196482875562),(1437,136904432885932),(1438,131407545720970),(1439,76472970648190606449524875),(1440,133605361016971),(1441,98967590600728),(1442,1139544860909068476),(1443,98967590600810),(1444,623997346629702119525748932776),(1445,981870484633411611),(1446,86446239585456102966550542),(1447,1139514072368562346),(1448,13020627082),(1449,195),(1450,4421951549024385426292226694307854),(1451,3948017612971300880415),(1452,76471679380617293550944424),(1453,1071953480082833451),(1454,136355683713082),(1455,16241336344),(1456,1089970077414260857),(1457,564568365803622983227350941789),(1458,1008905284121591904),(1459,136354475171936),(1460,136355684024416),(1461,85768014356507),(1462,136354072518746),(1464,6862891406993494630427),(1465,15385066493217536729117),(1466,225322920576877649162462814225),(1467,1008885483583037465),(1468,225322920576877649162462814222),(1470,133605361328329),(1471,4169401060402902859807),(1472,11806425149670160719904),(1473,1621361843598065703),(1474,216198623187435551),(1475,34154552733070276163772430),(1476,2398328957002045448209),(1477,1135044561695826115),(1478,1094480824873885835),(1479,1126034063570387131),(1480,869298093786661009),(1481,27808651491857247890653210),(1482,8744693534779314937998),(1483,10551749296938616569873),(1484,86441553675605619815735313),(1485,264946673646399610962649014289),(1486,122408351372412926619615298),(1487,11806461196059701379097),(1488,123315045737123898500644930),(1489,837770697841623155),(1490,14020088512499308765244),(1491,1657386792259166225),(1492,8781519470030828453931),(1493,75264598474123358590607554),(1494,1071953480082833423),(1495,16779190447),(1496,173175161962510),(1497,2213875024314985824270),(1498,1441249191900184608),(1499,4611951758295341195293),(1500,37782510941179011878092831),(1501,10588913034053053308957),(1502,5132046388762602327766608530391216),(1503,1139547611231649980),(1504,32644945142687316960469018),(1505,13356510121307851415599),(1506,1360184397399375886),(1507,2213875027064503132186),(1508,1855545175863328785),(1509,9335079445720555077792),(1510,133056477839526),(1511,1292559484488859662),(1512,69292378575947752997978706249326747679),(1513,36271980896493828345233474),(1514,16711753912),(1515,13577348638134156230704),(1516,10551947470166701637663),(1517,8929061902373264679081),(1518,76473745672688964753359014),(1519,4169401058203879604255),(1520,75566276283478535056892043),(1521,623997344747949569275357003930),(1522,1734183115005916078094),(1523,5821670599716483247289810708561946),(1524,1771099121151472033809),(1525,66497856824778177679360139),(1526,136905372442797),(1527,131951059804241),(1528,1135041811104358579),(1529,1585320401054203921),(1530,16712081592),(1531,157233317150751),(1532,1071952929924194446),(1533,1026919682631098536),(1534,68916815309192502525001883),(1535,9335061411529963667552),(1536,2398346971401226027025),(1537,34156139337732941200875552),(1538,864753254150823951),(1539,37781330155877120331718670),(1540,12765709907790813421594),(1541,9298140877039728304144),(1542,8855419025868774957083),(1543,32342160285446053338259470),(1544,1089999217559765159),(1545,1585388571379499040),(1546,37782879876034095910985742),(1547,138554706460793),(1548,133055537684570),(1549,16241336350),(1550,133053390717097),(1551,15973810371),(1552,1360113478899384351),(1553,139104932765880),(1554,301758769300455438),(1555,1445706064028385354),(1556,851283145185796126),(1557,106394622792077815088644128),(1558,8412526040113757782044),(1559,626473226007256072878139310253),(1560,13355924648408021164079),(1561,1080962878159519856),(1562,1135026959979126877),(1563,12359732910583863271455),(1564,7084252339176946802719),(1565,7084252339178893434944),(1566,1139547611097333965),(1567,3948040130967558660110),(1568,1026919682966642856),(1570,10551803340134145040398),(1571,874041888541911605080282751008),(1572,34156102417190208386867217),(1573,86446239720610825998032928),(1574,68915892990001016466546833),(1575,29319808793381737081315342),(1576,9335169500120178032760),(1577,94905289007684416478371869),(1578,136355548913776),(1579,9298167940976811344081),(1580,1080966172666880043),(1581,4543616315732389673539115950669871),(1582,1080963428250927248),(1583,102258474082319),(1584,5111761487558076504993050994655246),(1585,136355683368976),(1586,106394327265873015815274520),(1587,594267439663627308493114171419),(1588,15200680128819680215100),(1590,869297544030847121),(1592,9150454358652851724408),(1593,981883686357368922),(1594,85768416796703),(1596,1116994968679555130),(1597,614091408352509354341141053471),(1598,1135009369000632363),(1599,16980582581),(1601,9298275991627162722397),(1602,9298239962829606887517),(1603,16644980766),(1604,7121253957702868148336),(1605,1121502421430018193),(1606,869295894964707473),(1607,12953469097),(1608,136902151119017),(1609,708177870553815886262413033503),(1610,12987624852547017867296),(1611,6509830161),(1612,9664471073),(1613,11142342353119535570958),(1614,1089975026156241062),(1615,32342160285446053338234894),(1616,9298244511513506578601),(1617,8043649714780571410522),(1618,72540862276068524354175007),(1619,9224466542969960726706),(1620,86446239720610822038487071),(1622,76171477315288313732997298),(1623,309519165923712734181747466254),(1624,309519165923789295375412879377),(1625,9298253493974487908520),(1626,16712081601),(1628,614090799462380969336261304345),(1630,133053860495529),(1631,136905238257831),(1633,16040927442),(1635,136902151217333),(1636,309519165923789295375412879389),(1637,1117025760575848616),(1638,74962329909532379659346065),(1639,86749725833357765538414639),(1640,37782510941183409119297567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d415682ab16c5 0x187c21183d910ee 0x8d44008bf70fd2 0x93c125853f0832) (w 0x133c1288cb9099e 0x13d600882cb01da 0x25d2400c2ab185d 0x221c2fd86050646)) (q (w 0x36c28f85ed0b3a 0x1efc3e5805906ca 0x222c191c7f10f1a 0xc8a2fdc4cd0832) (w 0x3b420c85fb04a2 0xef41dd83b7099a 0xc8e165801109ea 0x162429d845517b9))) (q (q (w 0x145458f883b09eb 0x1fa430f8423084e 0x1456652870117ee 0x3b428a825118f5) (w 0x145619182cb0022 0x143c41d8c11158d 0x162429d84f50a22 0x17ee45c881e89eb)) (q (w 0x1f2c02c82cd0382 0x307427a8c7918a2 0x27c240bc3bd01da 0x21de02c8a6d132e) (w 0x145c25183a51515 0x22e62a085670ad2 0x21dc45c83d916fd 0x1fc462887cb06ca)))) (q (q (q (w 0x92c128824f1602 0xef40768419102e 0xc8c16580110a2a 0x66411a8b4e8a2b) (w 0x2cac3a088131536 0x2c6c06289e08fe3 0x2c440888195033e 0x162422a8ab3127a)) (q (w 0x150c4cc8725166e 0x1fc4409c2990aca 0x10640d48807117e 0xb2c40bc2990a86) (w 0x4619180110a2a 0x15ec02b87e706b1 0x29c1c081450c62 0x2a9c1e184870152))) (q (q (w 0x187c44b88570c7a 0x1bbc24183270846 0x1b8437587290a8a 0x1b9c37b8173099a) (w 0x32d437e8c1b0022 0x323436140578022 0x23ac4d481c1165a 0x1622053c6f90916)) (q (w 0x29c37b40a988ce 0xd9437f86e704a2 0xe9a053c0110df2 0x20ac4168145038a) (w 0x1bdc24588e511d6 0x19cc05386fd0a3a 0x1894310863d1186 0x1be41b284270c3e))))) (q (q (q (q (w 0x1bfc37986e100ae 0x2b2202bc0110dce 0x2b22165c7251916 0x4420c82cf13d6) (w 0x93c4e98a568647 0x1a0c00883230496 0x15c06f80f9192e 0x318437b40578022)) (q (w 0x1be41b28b2d146e 0x189446180a68647 0x162423786f9152a 0x4402b83bd0dfa) (w 0xb2e08382ca814f 0x29c1f486c30646 0x1bf42c4846f0dfe 0x29e0088057077a))) (q (q (w 0x3e464b82cb0d05 0x15c1de86fd014e 0x104c34140578022 0x3282053c6f9165a) (w 0x1bf2191c13503e2 0x94444543a78a3a 0x2cb451b88208827 0x104c27a45158352)) (q (w 0xaba27ac25100ae 0x82c5548a5704ee 0x20041c78ca70406 0x12b429f86f70dce) (w 0xf8462342af8cda 0x1b0c157857b8dde 0x21ec2c385150e02 0xef420c84270c56)))) (q (q (q (w 0xd9437b84f50dfa 0x15c33684ad0df2 0x259407c42af8022 0xabe02b82af01be) (w 0xf421c8bc3034d 0x8d430e8a031682 0x274c0f486c30af6 0x187c43d863d0a2a)) (q (w 0xef437384270c56 0xd9437b84f50dfa 0xaac33684ad0df2 0x92c008824f14ae) (w 0x1a0a01ec057055e 0xf407c8c9713a6 0xabc125824f14ae 0x13d437e8c1b0022))) (q (q (w 0x874137403d8022 0x151c1078b3104e2 0x32d41d340578dda 0x13dc13b86e4855f) (w 0x230c339854f11ce 0xfa421186250c42 0xe9c24582cb0d86 0xabc37c848b014e)) (q (w 0x1bdc02b86ff0df6 0x1462053c011007a 0x152455588bf0712 0x237c1ec84830d86) (w 0xabe27b86ff0a9e 0xabc33b88c30655 0x119c23786f90916 0xef437e85890a76)))))) (q (q (q (q (q (w 0x1bfc0d486f7014e 0x29e008803d00ae 0x29c06f8ad901f1 0x49458540a7807a) (w 0x147437d8547171a 0x1bf4127824b14ae 0x44053803d04a2 0x22fc4098b2a814f)) (q (w 0xa6454d8543100e 0xf4053805708d2 0x15e00881a90832 0x2a9c37781251405) (w 0x37c211861f10ae 0x24c4f082d107b2 0x2c241388b3d032a 0x1bdc14c820f171a))) (q (q (w 0x1bf460d8543100e 0x2e340908b08855f 0xef415742cb8532 0x94412786fd14ae) (w 0xf405380570496 0x13446d40118022 0x290436c8699050e 0xf63e987590f8e)) (q (w 0x3e202bc11f1565 0x1ac2053cb43054a 0x7d42a2867f1236 0x41c35040f98e52) (w 0x1aec6588cc90cfe 0x1ae416782cd01f2 0x108c402826081f3 0x1ac2157c3df014a)))) (q (q (q (w 0x3e413b82af097e 0x1aa436086b902e6 0x27ac05340f98022 0xb4c0cd84190cfe) (w 0x3c4053c0df059e 0x7ea07cc01101f2 0x25c3a742af833e 0x1afa27ac6c9097f)) (q (w 0x147435f451596be 0x4435e8cb50a33 0x2d0a318c0f90af7 0x1a84484810713ce) (w 0x1ae46588cc90cfe 0x1b9635486c10d76 0x3e460e80110c62 0x16642c082cc81f3))) (q (q (w 0x3c45cd8b990382 0x29aa318c0a502e6 0x29c33f82e7125e 0x1aa435c86b10c62) (w 0x32d439480110a8a 0x25403d40a781f2 0x1d7434e86dd0f42 0x29c2bd407b8fb2)) (q (w 0x31741188998814f 0x1ae4658867e81f3 0x15ee35486c10d76 0x15ec20c89eb0dc9) (w 0x2e4a053c011014e 0x1b965b58631864e 0x29c3f3c0110d45 0xc94040860a814f))))) (q (q (q (q (w 0x226c4c9894d078a 0xed41dc859910ba 0xf7c48d80a51732 0xc9428686b0864b) (w 0x1ae4168867f01be 0x1a8c35a81eb13a6 0x1aa436082510d7e 0x93c1258b430552)) (q (w 0x7ae2668011014e 0x2d0c35189d30af5 0x29c0f5824f0496 0x94435f8b5f0022) (w 0x108a0f5c011014e 0x173c4228671174a 0xa1c1f4867d0baa 0x31d435080950d72))) (q (q (w 0x1aa436086bf03d6 0x4405382510d46 0x1afc20d8b5e814f 0x7ae053855d0022) (w 0x1ae429485c3103d 0xb3c06f86a9099e 0x1a8c02682cd0382 0x1aec380867f06d6)) (q (w 0x4444586bf03d6 0x1622192c0a7055a 0xed60d787fd12a2 0xdac0268ac70286) (w 0x317419286bd0a32 0xb3438081c10cfe 0x7ac35d86a30352 0xc9600880a7055a)))) (q (q (q (w 0x1ac418f83fd1019 0x1ae40b98b9b109e 0x147435e853f009a 0x19fc07881cf06d6) (w 0x93c35f8b4313a6 0x1aec192824b04a2 0x4435186a903d6 0x104c0534325814e)) (q (w 0x167438187da8773 0x1641b280d910ee 0x31d426786b90abb 0x1a8c19286a1012a) (w 0x29c0f586bb0d52 0x26e21dcc0110772 0x7a45a184cf8a22 0x106416782cd0222))) (q (q (w 0x4460e8325014e 0xa9c5a1457b8772 0x29c60e857b0556 0x1af428c80110772) (w 0x2502053c0110772 0x25463a86b90aba 0x1aa435183250d42 0x29c12881eb0d76)) (q (w 0x94435f8b5f0022 0x1b42053c011014e 0x2d0a0f5c9430fe6 0x83c59b88bf111a) (w 0x144a192c2510a8e 0x94414b82cd1922 0x29c0d48325196a 0xd940ff43258022))))))) (q (q (q (q (q (q (w 0x32d435d848b18ca 0xc9435083e90d72 0x4435f80110d82 0x329c0048adc864b) (w 0x28bc4a2888d117e 0x194c0a5820f0a8e 0x1afc14b87248773 0x4419280df18ea)) (q (w 0x323c5a14325814e 0x151c10788bf111a 0xc9405381a916be 0x32cc5af45138022) (w 0x144c12783250352 0x2b7a192c011014e 0x194c4a288bf08b6 0x117a289c547041e))) (q (q (w 0x6b22aec14b02ce 0x1b54616457b905e 0x123c4468bfa8b87 0x83c3298b0908b6) (w 0xa642b285430cda 0x2784062866e891f 0x11a40fd82af032a 0xb3c0888a9b091e)) (q (w 0x205c19240c58532 0x5740f88653014e 0x2a6c20c81a9018a 0x2d0a062c0a7064a) (w 0x3140f481ef117e 0x150c00881a91536 0x15ea062c325014e 0x1abc1654111839e)))) (q (q (q (w 0x93c5a186bf16be 0xc94062824b04a2 0x463f380a70022 0x29e2b784e90ab9) (w 0x154a062c8e70f39 0xd1c5ca43258a46 0x1b5a234c4a508fe 0x2d2223fc6d110fe)) (q (w 0x93c1288b8b0262 0xc6400e448f8cc2 0x2292038c07100ea 0x14434d40758552) (w 0x15962a28a3e8633 0x196a330c547171d 0x112439c465b8352 0x1c06256895e8d6b))) (q (q (w 0x216a381c1ef1911 0xbd417547398b96 0x1f9e2a3895285d7 0xdda400c4b1106d) (w 0x12c459c4377895a 0x8562588214900b 0x5da406c3ff1251 0x151c585417785ea)) (q (w 0x126e220849a9027 0x13e220fc13b083d 0x110c24c44f9823a 0x205e0778b888933) (w 0x2cb2415c0e31891 0x23642f4482d98ce 0x11ee09e847a8bd3 0x2032417c5431655))))) (q (q (q (q (w 0x111427c480d8a16 0x11ee0f6847a89f3 0xd52073c0e7189d 0xbcc548483786ce) (w 0x21de0cc8bfa90b7 0x127c20f856f098d 0x1a2408086a8883f 0xa9c62e8ae8911b)) (q (w 0x237e0e7881e914b 0x24c20f7c1ef1571 0x122c3d449098496 0x27841f880b49237) (w 0x9c401981830332 0x14fc14c820f1612 0xf4c05983ce923b 0x31640e786968167))) (q (q (w 0x2174130892982e6 0x29ea497c2770b32 0x27436f49318496 0x1d3c1f186c8927b) (w 0x1ae407486969283 0x253e2008430929b 0x1bbc34880e90d61 0x254e074868092a3)) (q (w 0x38e02680e313e5 0x1bfc34f87a30dbe 0x1e7c07186da92bf 0x236a071c6fb0d36) (w 0x251c3514965814a 0x1bfc07086de928f 0x1be407086d892eb 0xa541498b0093c3)))) (q (q (q (w 0xa541498a4893d7 0x274c1528b0093e3 0x254a535c6dd147f 0x15a4a9c94701c2) (w 0x32440a083ab0012 0x94446085210526 0xc6440f40578336 0x29ee1b485d08633)) (q (w 0x2a462a28af915ed 0x175a550c0950af5 0x6545ac4aab813a 0x242414c8b0905a2) (w 0x5342588af09573 0x2b662cb88ea959f 0x53425888b10429 0x2b9612582ce95bb))) (q (q (w 0x2b3c2238b0f0c0e 0x1f82303c1d703ba 0x2b1452741e383c6 0x181c0a684b105a2) (w 0x27864f086ba8fc3 0x352527c9750d81 0x13437e4ae9812e 0x2c7e1bf84349617)) (q (w 0x1be452089b50d31 0x2cc64088bf69657 0x29a65348b7d0869 0x2cae06f810d1655) (w 0x156259cc13717b5 0x2b6406d4b3d8022 0x1f2437d81cf06d2 0x43451b851d18c6)))))) (q (q (q (q (q (w 0x305c00380df167a 0x157410a4ad992da 0x2b3c25888b1049e 0x2b6621e8ad9029a) (w 0x1d6c53dc1cf14f5 0x28dc28e8c630f92 0x10f45674b49982e 0x2c3c5c6848e969f)) (q (w 0x323c45f851315be 0x251410785470962 0x144e62d87a8891f 0x1ec43d58adf8ea2) (w 0x231418f868e96b3 0x122c2eb85d307b2 0x1bc43d48287012a 0x31822ebc6d30ea2))) (q (q (w 0x1bdc596868306d2 0x2cc432c4b5f946e 0x28b4344836911d6 0xf8c4e74b638eae) (w 0x2d5433e82030f36 0x166442e8287012a 0x122c23f4b6f969a 0x23845b78b7b8dae)) (q (w 0x97a5b7cb4d0b32 0x1a025bec287012a 0x16fc5be86d711be 0x2fdc2cc859d10ba) (w 0x2dbc1c78ca70406 0x15c451b8b5f16c6 0x1bbc1f18aaa91bf 0x2aae37386f70d86)))) (q (q (q (w 0x19cc4618bd70a9d 0x1344f985990b3a 0x1a244a0874f0916 0x25063648757145a) (w 0x19f40a18c9b0d2d 0x2545aa82030476 0x16fc2cc885d050e 0x23845bd8b4d0b3a)) (q (w 0x250451b8b4d0b32 0x43446f85451556 0x1c00880df0bae 0x2e5a46fcad9091e) (w 0x4342ea86991102 0x290437c87ab0cfa 0x17563ac86d90f8e 0x1c00880df11be))) (q (q (w 0x15ea46fcad9091e 0x43434f81cf009a 0x31f43d886ff012a 0x2d8e3e9875f0dbe) (w 0x1c00880df11be 0x32b246fcad9091e 0x15c44a08b7b846a 0x2e242a289409713)) (q (w 0x2e260038b5f01be 0x15c451b8b7b16dd 0x11fc416867c971b 0x2e3e51b848b103e) (w 0x73c51c83e30649 0x1b5c34b879b050e 0x19cc46185bf171e 0x16642ce885d11c2))))) (q (q (q (q (w 0x2e342a28a37169a 0x175c0868b5f1712 0x1c00888df01be 0x37c2ea8ad9091e) (w 0x2b6424780070022 0x37c003801116c6 0x2bc2192cad9091e 0x8ec10a84e903ba)) (q (w 0x13a6258814d1162 0x2b3c2eacac50249 0x12c4274824f0592 0x2b64192887d029a) (w 0x237e0088b68864b 0x11841818903163d 0xb4c24a814b02ce 0x2b640f78b6095b3))) (q (q (w 0xa4c169819b11be 0x1c21e8325059e 0x2d8e28e875a963f 0x1b6a5c4c87b1841) (w 0x14745c6c6bd01c2 0x50c0038c1b170a 0xb4c0e08b1f193a 0x1b1a58fc325059e)) (q (w 0x23ac3cf86590a92 0x1f2436d83691056 0x306c51b851d18c6 0x70416381fb032a) (w 0xb4414a8cca8d8f 0x305c60d89530d8e 0x1c127824b12da 0x332a14ac325163e)))) (q (q (q (w 0x92c192829518da 0x25b214acb1f049e 0x16446d46c79692 0x294414380951693) (w 0x7040f485c3168e 0x2e34574879e972b 0xf5c28e87c90db6 0x1240308031005a)) (q (w 0x1184038856f0762 0xd6c55a823715e2 0xb4446781a1086a 0x1c127824b172a) (w 0x1b1c60d8c17087a 0x4458f83250ab2 0x1be214ac295000e 0x175c3d546c79556))) (q (q (w 0x15bc57c45d78f62 0x1aa40708b849557 0x3845a486b895f3 0x2be657c8095170a) (w 0x191423f848b0db1 0x2be436486d71712 0x2545e3447f8d8e 0x1d7c36f8c7d0dfe)) (q (w 0x8c4548814308fe 0x66c15b820b044e 0xb3c16982770382 0x25451a42b7800e) (w 0x118c36b869705fe 0x23842df856f171e 0x16642ce8b6f10ba 0x1b1c51b8bf71282)))))))) (q (q (q (q (q (q (q (w 0x2d3223fc6c7007a 0x28b441682d1125e 0x50c2cf482d8382 0x20b401e847f1282) (w 0xf651b86c712a6 0x1bfc34f882b0f45 0xf43e987cd0dbe 0x11fe5bd8af6807b)) (q (w 0x1aa43a780e115d1 0x3722cfc6c90eae 0xbfc2cf88a31696 0x2c546838b0766) (w 0xd6c038804900c2 0x233c0d0813d086a 0x92c3638b9505a2 0x1c00885d7049e))) (q (q (w 0xb442c0859880c3 0x2540f489751926 0x1cb437f86c10f46 0x1843af86df18fa) (w 0x29a4198847f007a 0xadc125824f0bae 0xa5424780070022 0x65c467403d864a)) (q (w 0xb4c16881b904d2 0x53443e84b10c0e 0x1a01ec325007a 0x9a608581a1967a) (w 0x32c055851d0c95 0x93c12581fb033a 0xa5c13482cf05a2 0xb3c125824f199a)))) (q (q (q (w 0xf4247829704d2 0x1eac3ee851284d3 0x42c08387510f62 0x9a40038011007a) (w 0x5cc5bc8c18852b 0xc9428e87c8864b 0x122c193863e864b 0x2d8c1928951129a)) (q (w 0x73c34d4325946e 0x1f22192c3250a3a 0x14743ad869b195e 0xc941f9843306b6) (w 0x1c51b80110ab2 0xf460d896d182e 0x295a192c269052a 0x2d82289cac915ca))) (q (q (w 0x332a2c0c2cf054a 0xa5465e85810496 0xf419289d304d2 0x16065af86f8864b) (w 0x11841d888e3133d 0x116427583b28b3f 0x2de22cfcadf0b3e 0x1a7c3d185d781d2)) (q (w 0x181e3af8c7d0d82 0x1aec34c85d70f39 0x181c2cf875918b2 0xf4c1f98b588b3f) (w 0x16042cf838f015a 0x2e2c2b88b51146e 0x52c4c18167014e 0x1c16984950382))))) (q (q (q (q (w 0x1a2452e874e814f 0xf143cd44958eae 0xd6c2cc85d11136 0x34c21a80dd07b2) (w 0x32c04683810126 0x20a44a7823509e2 0xb1c0fd819d129e 0x93c23f8a370496)) (q (w 0x328c4b28b46833b 0xbf22cfc2770552 0x139c53a85778aee 0x8dc57888b1011a) (w 0x67409e894f0ade 0x12542cf82d103f6 0x11fc51b824b15be 0x44053824f0b02))) (q (q (w 0x2945e0419d800e 0x1a5c34882770916 0x70451681cf05a2 0x29c2c0847f033a) (w 0x181a0cec0070022 0x28dc0ce869f039e 0x44053858108fe 0x7045cd419d800e)) (q (w 0x1e7415480e905a2 0x1f1c61986bb0d32 0x11fc2c0819d0eb2 0x44053824b049e) (w 0xfcc50740a7800e 0x167c46d831f0a8a 0x2d1c24580590c7e 0x1c0c528872d16ca)))) (q (q (q (w 0xb4c13b82a50382 0x18fa0cec9d3059e 0x29419385d313c6 0x2d1c639848b00b2) (w 0x11fc5288c330e5a 0x274c289819d0496 0xa5419280a703de 0xf413480070022)) (q (w 0x93c0ee8214807b 0x5344588b4f014f 0x17520cec03d0962 0x123c27487e10592) (w 0x29c567819d03bb 0x53443e84b11162 0x2ec2ba403d807a 0x163c4da8065017a))) (q (q (w 0xda447586591022 0x1bf451b869d039e 0x37c085810d0dba 0x24c4838af0817b) (w 0x6540d789b50286 0x3a4168887b1022 0x1afc58089eb0cb2 0xda4125824f11d6)) (q (w 0x2f434e8ad9039e 0x1d1402c87d10f96 0x31c40f789ea833b 0x1f2c05e86fd033a) (w 0x2f63a287d1087a 0x73c58588dd0af5 0x1b7437e869d012a 0x1f4406f810b021a)))))) (q (q (q (q (q (w 0x443d780bd0eba 0x67601e87d90e8a 0x29ac0fdc0951765 0x29ec34e8c7104ee) (w 0x1f2c46e86fd00b2 0x1d7465e87450fa2 0x1ebc0ce87d9017a 0x2f601e87450022)) (q (w 0x1820cecb0b14f5 0x1a7408682b708fe 0x1f443e5875d033a 0x1d1400887af0fb2) (w 0x28fc05e848f007a 0x1a740868c7103de 0x123c3e5875d033a 0x1d1400887af017a))) (q (q (w 0x18601e87d10fb2 0x53405ec43d15e1 0x12c401e878f014e 0x29c57881dd00c2) (w 0x1840a6887d0962 0x1ec201ec03d0f1e 0x279a030c7470022 0x314c3e4419d8496)) (q (w 0x2c020eec6db0eb6 0x212c50589eb15ca 0x16641f18b7284d3 0x1bec071879f052b) (w 0x14743eb86db0f92 0x1ca42a48559021a 0x1562071c03d0022 0x4407182a58216)))) (q (q (q (w 0x21740ee40e3800e 0x1bec04a80d90b32 0x14743eb86db0eb6 0x6840868a3703bb) (w 0xa94071800701be 0x1e82071c0070022 0x1b742a487cb182a 0x25466780d8854b)) (q (w 0x28dc152875d0553 0x42c08686dd0dfa 0x1f643a280110f5e 0xf439480df01c6) (w 0x282c4988b6081c7 0x254c0ee42a595fe 0x7761528c1b146e 0x252c26381a5119d))) (q (q (w 0x7d41bb837905a6 0x7740d2c4ad143e 0x38c57f82a50342 0x2b3421a41a1807a) (w 0x1d40ce8b6083bb 0xf40718aff0342 0xfbc17582fc8343 0x69403d42a587da)) (q (w 0x10c415283d904d2 0x443d787c10f1e 0x674580407b807a 0x68437e807b00ea) (w 0xf457f80e3000e 0x1a2402689f280f7 0x267a071c74f0d92 0x25e45c941a18e1e))))) (q (q (q (q (w 0x231445a8173050e 0x1bc436987a90f2a 0x1c008875100c2 0x2dac1f1863080c3) (w 0x1bdc3778173050e 0x9a637386c30dfe 0x1b243ab829501c5 0x45a071c75f0e9e)) (q (w 0x16442e285b10002 0x110c09540018236 0x85c0a88001087e 0x264c13081b1031e) (w 0x171a08dc173103e 0x88c10384970c5e 0x15542a98171067a 0x98406080bf010e))) (q (q (w 0x1ae41438b7d07c6 0x46c043c7cd0dae 0x1e6c33e86d0817f 0x16fc5a580bf0f46) (w 0x165442e88e10ce6 0x38c5a685990b3a 0x43451b8269017f 0x1c26684b300c2)) (q (w 0x16fc08d40c181be 0x16642ce885d11c2 0x2940268b9901c7 0x1bc43d487950d26) (w 0x30408581070ea2 0x1c00884cd01be 0x9a44a980be8183 0x12cc03081a5146e)))) (q (q (q (w 0x3040038323099a 0x38a030c4ad15ee 0x29406e80bf814a 0x2d9463981dd01c7) (w 0x6745288513168e 0x44060806100ea 0x123c1918af7000e 0xf403d84cd095a)) (q (w 0x1ee1278b3880c3 0x2a74168806900b9 0x92c52a8877032e 0x6f456280a7042a) (w 0x2bb40a68a631162 0xf403081e5095e 0x150c45f87f0807b 0xfc445c40618532))) (q (q (w 0x30641086f6814f 0x15ea0a8c3f10165 0x1b7434e80951616 0x5420c7c00711ba) (w 0xd420a8c53f071e 0x73c0c740438086 0x63e00387d10d3a 0x251c36180f50d05)) (q (w 0x2a5c0dc40f592a6 0x2a5442c8aa6832f 0x1bba0d2c09d07c2 0x2caa0eecb6b1696) (w 0x18401e42078216 0x443be82ca842f 0x9c40198183000e 0x150c10b820f1612))))))) (q (q (q (q (q (q (w 0x1a10bc03d0532 0x2fc5ec422391be 0x215bc059052b 0x25413082630502) (w 0x1f740e281070da6 0x21742df81ad0392 0x36c5f285990b3a 0x88c26686f100b2)) (q (w 0x1ea43a887a502e6 0x85c00380110f56 0x93c55c400181be 0xa6416882cf105e) (w 0xaac5b242179212 0x7043ee82d103de 0x274c5b242239212 0x2ddc07081ef0da6))) (q (q (w 0x207c2e0888117ee 0x1bc435980590446 0x443d587a90ea2 0x44848217000e) (w 0x24740304001807a 0x186000810b007a 0x20ac15580a70e9d 0x1b9c364868914a2)) (q (w 0x2a82053c7590eae 0x147463186db039e 0x5cc643818f12da 0x155c0c7c007146e) (w 0x42c06f8cbd014e 0x401e810d114a 0xc7c4eb422380c2 0xfc41e983cf0126)))) (q (q (q (w 0x1a24415874f071e 0x1d5c37386c90d52 0xf3a127c53f0eb2 0xc9c377838f07e2) (w 0x2bd4596884f063e 0x43451b853f0df2 0x2d2c08886908503 0xf3c01a81248223)) (q (w 0x4443ce403587a6 0x37c0b98281056e 0x43451b84cd0216 0x45c2d786468223) (w 0x6bc00987df08d6 0x5c41908a390972 0x275c46185bf136e 0x73c1b48b750027))) (q (q (w 0x1ae434b80a50b3a 0x312c3e387cb0dee 0x93c0a881110f36 0x1840038223146e) (w 0x153406f810b021a 0x29a030c001007a 0xb4421881e9080e 0x63a053ca510556)) (q (w 0x101c218411181ea 0x5c61558b90822f 0x332c0b881110aad 0x465e80a7022e) (w 0xf403082171212 0x7bc0b88a50814f 0x4464848117049e 0x1bbc1b48327109d))))) (q (q (q (q (w 0x28dc37c8683165a 0x20b45a5857a822f 0x45e51b8173022e 0xda45ba80130b39) (w 0x1e6c625882d1696 0x1f2c37b86b90d2e 0x54407a81170f8e 0x1c51b81110a9a)) (q (w 0x29c0008061042e 0x10ec2b44013807a 0x101c156843305a2 0x38405f8b4c822f) (w 0x2d0c52b8c7300b2 0x7bc0b88b470b86 0x44408b81510026 0x1c05384cd0a7e))) (q (q (w 0x40308909042e 0x1ec5674001807a 0x12c43368807087a 0x2da2000c03d0002) (w 0x12b400380110cda 0x107a009c03d0002 0x50c66584651666 0x9840d88ae304ee)) (q (w 0x21742df86050382 0x2d2c2cc859d0af6 0x12b40b98c87169a 0x43451b855716ba) (w 0x20ec06f80130216 0x1c336843d15fe 0xf400084ad100e 0x2d940a08bca8027)))) (q (q (q (w 0x440098909114e 0x12b43368aff000e 0x1ca40af84710892 0x4c2009c001007a) (w 0x2b8c52a88b1158a 0x112400981e5029a 0x1ca4336815f15fe 0x601e8001095a)) (q (w 0x2932009c17b17f5 0x53411d82150412 0x1ee0a38ac480c3 0x29e1cc866b0dd1) (w 0x4460d58c050361 0x45e3a481030d51 0x2e2c092881316a1 0xa8459f41518a8e))) (q (q (w 0x2cfa0afc54304e6 0x15aa0afc15f02fe 0x9dc46a41718912 0x63e13a827102de) (w 0x18ac29585e71029 0x85e0e6842709fe 0x14b425d85831029 0x1ba2111c1cd0a52)) (q (w 0x14ac25d424f9872 0xe2c2784281858a 0x4bc09982568533 0x1d92156cb5316a2) (w 0x3cc36142c99876 0x2122127c24f01fa 0x20443fa42cb84fa 0x29c2168c4230c56)))))) (q (q (q (q (q (w 0xeb406843218cce 0xc9602d89c28647 0x149219ec1cb103d 0xeb61ef839984fe) (w 0x19fa03dc1e100f5 0x14ba19ec6b9067a 0x2ef220fc4af03c2 0xd9c344443b8ac2)) (q (w 0x1dd41f486ca887f 0x1bd4079876a88d7 0x123e42e8bd088ff 0x6f40df81650025) (w 0x12562a0873e8027 0xa6224bc18104e9 0x70456242998a16 0x142e19783ce89d3))) (q (q (w 0x43a0bbc17706fd 0x112c261451381a2 0x12ac263452f8892 0xcbc05883d48aaf) (w 0x20540e6886a8ab3 0x142e2858a8a8ac3 0xf422b5c1cd096d 0x30722c8c8bd0066)) (q (w 0x7045ad459f84ba 0xe7e1b4839e8b5f 0x2a2a2d8c05114f5 0xe362a282f7071a) (w 0x170e34c80ff0d75 0x4be08f812f15e1 0x239a2e2c1d50ae9 0x2d4c51345c7851e)))) (q (q (q (w 0xbfc50d45d38fb6 0x1d642e3875e8bab 0x13ca2ebc6c90eae 0x1712279c3a30752) (w 0x1e1c17e45c5851e 0x23b41c646078f72 0x18c645480068c5f 0x18fe35480f70d91)) (q (w 0x1d5c190c321154d 0x2a9c3d146478e9e 0x137c1d946678f9a 0x137e18b83110a6e) (w 0xb82381c93d0f45 0x14fc4e542e18682 0x1cfe2e5842b0683 0x213a062c0c50f35))) (q (q (w 0x3123a2c32702e6 0x19cc44d8667078a 0xecc273845c8e8f 0xdfc273c3170622) (w 0x1fc657384c68fc3 0x111430681570b49 0xe1c509821f0312 0xe1e1608553072e)) (q (w 0x1dd2222cbd90f35 0x1b2c3b2876d13ba 0x2a9c36b45a58ede 0x226c13082870da2) (w 0x2d2c0f5859910ba 0x1b0c4ee86f88c1b 0xe1a3fac6ef0dee 0x97c08c80818102))))) (q (q (q (q (w 0x217445582610e8e 0x16643f485df0ce6 0x15bc2978340870f 0x197c5ab87128683) (w 0x25cc37448218c3a 0x215c00085e70ce2 0x2dac55382870c36 0x1bbc37b86c30dfa)) (q (w 0x5cc043879a9053 0x43a043cb4b000e 0x19cc043832510ce 0x16640b7859510ba) (w 0x133441481eb0c1a 0x37c410853f0ade 0x2d5c3d140878966 0x21c192c6ff0f9a))) (q (q (w 0xf6406f853f0e7e 0xf641c381ea810f 0x1fd45a5853f099a 0x169427080008967) (w 0xc9406f853f0966 0x37c29f83d9010e 0x151c06b86e6810f 0x24e430d881101be)) (q (w 0x1d3c3ab86c9012e 0x151c1ec80870dce 0x9a44518ca8810f 0xd6c2a3853f159a) (w 0x2464003426986f2 0x16941ab804900b2 0x16741c3816f0c0a 0x1fd45a581eb0c1a)))) (q (q (q (w 0x27743584325864a 0x1fd407089e10d72 0x1b2404b8646870f 0x1db2259c6e70e9e) (w 0x794509876514e2 0x6e430285df0382 0x16743f4816f029a 0x9a40f5860d000e)) (q (w 0xd6c259856f1052 0x26dc34f42698a8e 0x3d413486ff0e06 0x12cc29f83791356) (w 0x1b5a134c54706b6 0x2d2c1c386d10642 0xdfc1928a4f0fea 0xecc17f84b304d2))) (q (q (w 0x240c53b835b0746 0xf645408087086a 0x151c29f856f099a 0x9a6175899c810f) (w 0xe7c37443258a5e 0xe1e37b86f90d06 0xf12259c3031339 0x275434f44e1814a)) (q (w 0x1a7a306c0df0212 0x2a341aa8647809e 0x1814306843506b6 0xc9c05283c70c2e) (w 0x1bfc3e687a30fa6 0x1d54134460d8f8a 0x1fcc30a84e084d3 0x13c5298aa68c2b))))))))) (q (q (q (q (q (q (q (q (w 0x1ed434a80a5064e 0x23fc1bc87990dea 0x10041ec832506b6 0x1a541cf876a864b) (w 0x1a564d986070f6a 0x1f2c3e3827f0489 0x177c38d87b30eda 0x1fa416d83270ce6)) (q (w 0x1fcc30a89230b32 0x1e741cf8764848b 0x9141cfc79b0d22 0x1a5c0ea8826848b) (w 0xc9c2ef876d0f8e 0x8f43f989230fd2 0xe0430a473f95a6 0x9141cf853f0e7e))) (q (q (w 0x4241c38695060a 0xf6406f842b0216 0x21c19284050802 0x1a8a122c56f0a7e) (w 0x41c386e901fe 0x267454684df0d06 0x1f82182c4010dea 0x9fc63443878ade)) (q (w 0x4553876b10ae 0x172c3da87b9014a 0xc141c38a8d0f32 0x10041ec8245086a) (w 0x14fc0438325080a 0xf64192860d0ade 0x21c200853f0ade 0x13c1b48a58848b)))) (q (q (q (w 0x4243a4868903aa 0x139c21a43058216 0xc9c1348759060a 0x1d3c3ab875f133a) (w 0x21c12287550dce 0x21e2a3853f0ade 0x1ae4122c27f1091 0x9a63d4876d0f96)) (q (w 0x155a182c85b18ad 0x29c2192c07503ea 0xc9c44b88571226 0xe7e0438114870f) (w 0xc141cf83410001 0x1a8a1a0c53f010e 0x1bc437486fd048a 0x1e841cc8764873f))) (q (q (w 0xe7c26fcb570f2a 0x1d92273c10504d2 0x139a2abc6ef1166 0xc1429783d91396) (w 0x139e29f856f010e 0x2d1c639817316f1 0x7c60f881c11596 0x32643598b770de1)) (q (w 0x18340ce81f08c1b 0x131c0f28007146e 0xd0427380750956 0x15bc04383050822) (w 0x30dc41b40758a7e 0x1e8c34f8327009e 0x1d43d886ff0f9a 0x1d6043853f07b2))))) (q (q (q (q (w 0x7965ab8bb90f51 0x7c63d480f30ed9 0xc82182c0f30ec9 0x272c1cf4321814a) (w 0x14fc2b7852f07b2 0x1d9412286b08683 0x9a2122c7950f42 0x14bc1ec89cb09be)) (q (w 0x21c1a0853f0ade 0x139e07586b289bf 0xd0426f80a70ece 0xc841224341810e) (w 0xbfc4c58269073e 0x10341d183a90766 0xf641a0835b068a 0x21c2122c0870a7e))) (q (q (w 0x28a4023834509e6 0x5ac1928b0f0012 0x2bb443c84ab11a2 0x7d44e982e7020e) (w 0x248a0fac53f0ade 0x1e8c3ba832701e6 0x9143d886ff0f9a 0x10441ec807503ea)) (q (w 0x263a03ac53f010e 0xe1c6344245870e 0x266c43088e684d3 0x1ea44bc86f104fe) (w 0xb9e3b387ab0f2a 0x9141b28b570df1 0x122c13f89a0864b 0xc943ce8765152a)))) (q (q (q (w 0xe7e1b289328683 0x1bdc3cd87c7014a 0x9a21a0c2e70682 0x3cc37c826986ca) (w 0xa0c24d44ab84fe 0x239c0c481590612 0x23ac19584850636 0x230c320861f0ce2)) (q (w 0x122c30b88570642 0x1dbc384899b06ca 0x62619384ab0dd2 0x1bda182c3050ddd) (w 0xc140c481f183e2 0x1d41ec82e70682 0x3cc37f4189810e 0x1f4c3ba8365048a))) (q (q (w 0x6243d887cd0f46 0x1d429f808707b2 0x122c0ff80008313 0xc8621282450f3a) (w 0x12140248ba9000d 0x1904349881d17b2 0x186c30b89d51022 0x1bc4245899b014a)) (q (w 0x1eac3ca87a912f2 0xc961ec83248683 0xc943ce83650641 0xd945dc432187b2) (w 0xc8437b879b0f8e 0xc862b783d90682 0x19c425c89e311cd 0x1ae2192c48b0c9e)))))) (q (q (q (q (q (w 0x78c00343418202 0xc9443f88e715fa 0x185c42b86410ce2 0x25e4378848b1336) (w 0x78e3d587950f52 0x12ae37c80ed0d75 0x12ac1b283870649 0x3b435844ab81be)) (q (w 0x12ae25584df8dde 0x12ac37b80ed0d71 0xf6419080df03c6 0x1bfc07686c083c7) (w 0x1e8c3e98365048a 0x6240f187b10f9a 0x14fc04383d900ea 0x91c334853280eb))) (q (q (w 0x272c21182d10c46 0x28430583b7072e 0x1d4c2668aa70786 0x119c1b0835d064e) (w 0x3cc122835b1276 0x1d443a787570dce 0x15bc3aa83d9010e 0x151c03a86a90a7e)) (q (w 0x108c4e58c7881db 0xd6c07688570c3e 0x1d5437380f3048a 0xf643a8874f0eae) (w 0x14fc04380750a8e 0x3b603a85470e92 0x9120c4cb31000d 0x7d43448367111a)))) (q (q (q (w 0x1d3c20883d901da 0x1d404387510eae 0x1d22076c5470a7e 0xc9447588e7057a) (w 0xe1c06f864f0ce2 0x3b43ac8365048a 0x1d443a787570ebe 0x14fc1ec808700ea)) (q (w 0x1dac4ce40758a8e 0x38437440878b4a 0x1a82070c6cb0d56 0xa1c5c940ed81d6) (w 0x10a20f1c327013a 0x7d61c1876f06ca 0x1edc1cb84910839 0x28c2aa81570e3e))) (q (q (w 0x9fc10f8a2111ce 0x239c245825a843f 0xf0c0fa821f0ede 0x18ac2f38aa7064e) (w 0x19cc30f863d10ae 0x3120fac4230c42 0x19e210fc76504fe 0x87c1b28245932a)) (q (w 0xeb437442d18f3a 0x215c19381f51336 0x1bda0fac4230c3e 0x18ac40881f50fe6) (w 0x91447341f58846 0x9fc07986f906ca 0x1ba41b28392848b 0x7c419382450ede))))) (q (q (q (q (w 0x7c620c82d103ea 0x2a9a0fac051109d 0x18f442b832704b6 0x96e0ed8006848b) (w 0x1b242eb886112dd 0x1d8a190c75f0eae 0x2d4c03a432581d6 0x26ac47f89ca80eb)) (q (w 0xe1e03a87288707 0x1b921c1c5cb0705 0x80c5f3439382e6 0x3941cbcb5517b2) (w 0xe4c37b86d700b2 0x2d321c9c27f16d6 0x2d2c02c867d10be 0x107643a89ce875b))) (q (q (w 0xf0a214c0750ae1 0x5cc55484871382 0x18f442b85cf064e 0x14453784248923) (w 0x14244c544ab86ce 0x14be182879489e7 0x177c2f085cf0839 0x177c3f48bd8883b)) (q (w 0x21444da4533800e 0x2b14156460b86ce 0x2d5c3d44623829a 0x2943fb84e08cd3) (w 0x68621c81a08d2b 0xeca2bbc8b70aed 0x15da259c8b70966 0x101413f892d0702)))) (q (q (q (w 0x1be437486f70802 0xe1c03a83d90fea 0x1cfe43e80068dcb 0x18c21c9c3d90726) (w 0x166406e804900b2 0xe0434a874702de 0xe4c20084050aee 0xe1c03a83d904fe)) (q (w 0x53c5674393814a 0xa1421c84f9000e 0x24b4240887f0a9e 0x215c1c086410ce2) (w 0x122c55385770c2e 0x1db42008405064e 0xe4c2d2876f0ee6 0x1d41ec86e5014a))) (q (q (w 0x91c510414f870e 0x179c37786b101d6 0x1d9410f87a10cf6 0x53e1c383d9029e) (w 0x1bf424583651311 0x30aa1c9c6f70df2 0x123c07985250c42 0x9fc17381f10726)) (q (w 0xe4e1ec8075099a 0xd94245898903e1 0x1d9c3b787730eda 0x7c626683d90726) (w 0x19dc46185290655 0x87c3d0879b05a2 0x53c0f887950f3a 0x53e000838707b2))))))) (q (q (q (q (q (q (w 0x10d20f8c64110fd 0x2ab429b42d186ea 0xe4e20084050b96 0x1f1c36c8c5903c5) (w 0x37c28141e384b2 0x73415f8a13047a 0x140e13f841d03c6 0x1b6447384910ce1)) (q (w 0x9fc281809d0dae 0x21e1ec8a81010e 0x11d418184e312cd 0x10141c9899d0aee) (w 0x1c04384010a07 0x172c1c3807510fa 0xc3c24d4087829e 0x984040825e8a53))) (q (q (w 0x18ac31085870e8e 0x20654a8841152a 0x108419581590a51 0xd9430f864f11d6) (w 0x1db43b3848b048a 0xa0c14287090ede 0x16643f9415984fe 0x1dbc37c848f01e6)) (q (w 0x1074040424584d2 0x1db437b80a501e6 0x206266871b0f8e 0x120419582ff0185) (w 0x225c31e88c314e2 0x122c1b286710cee 0x202061c32711ce 0x21c0ac82e7048a)))) (q (q (q (w 0x14841c3807507b2 0x17c01c4081829e 0x239c4308aa68073 0x1c3c2278536810f) (w 0x138c51241598752 0x91623a8303164e 0x2a544e983410d2d 0x21143e387a9168e)) (q (w 0x154c33886790922 0x37c02c839684d3 0x21f40ac800714ee 0x2dac03a83d90ae2) (w 0x7c430b41598fea 0x78c36b8aa70916 0xf645b58159050e 0x53c43e8007070e))) (q (q (w 0x91421a415980ea 0x42c4ce83930aee 0x5640f1c401080a 0x53c04085cb00ea) (w 0xd141a6816c82b3 0x13dc284826882db 0x104459b83d91372 0x7c603a887d000e)) (q (w 0x91629b845109d9 0x7943e383650f51 0x20742cc889b154e 0x41c2c08a37014a) (w 0x96443e800701be 0xf640f882770e4a 0x1be20f2c41100ea 0x5640f241f1950a))))) (q (q (q (q (w 0x2060a78081070e 0x56612a88fd1505 0x1cfa0f1c5cb03c5 0x79606f8a13039a) (w 0xea412ac2450765 0x179c0f242698746 0xf6453b821f0cf6 0x9a428187650f3a)) (q (w 0x1e640a7838700ea 0xc1454a41e58102 0x1e5410f8679108a 0xe1c3ce83d903ca) (w 0xeb436341e58102 0x29dc003879b01be 0x78c134887d0da2 0x2041c3825900ea))) (q (q (w 0x2a520f2c14f03ca 0x1e6c24581ff09be 0x1e541b2814f07b2 0xe1c040879d03ca) (w 0x12406e86fe8103 0x5bc63e80071152 0xc9c30d8b931022 0x1c0c45587cd0cce)) (q (w 0x2043d1825907b2 0x1bfc075861481bb 0x10142bb83810d82 0x1d41ec80dd0802) (w 0x266a06ec0810f46 0xc9c37f80f312fe 0x3743d883650f9a 0x1f4c3ba87a307b2)))) (q (q (q (w 0x257a06ec3870102 0x10e43878a77021a 0x185c4088641090e 0x199c63e83270c36) (w 0x1e8c1ec87030f9a 0x53e12c887d000e 0x1d40a781e30001 0x1cfa06ec0dd0102)) (q (w 0x185c3028a4300b2 0x1f3419386ff1336 0x1d41ec80dd0f62 0x2041c387d30f46) (w 0x37607280ec8103 0x1bda076c91b0f55 0x12c4003414f9016 0x7961b2879c83c7))) (q (q (w 0x1bc20ffc3271269 0x2e0210fc79517b2 0x1ba437c85e704fa 0xf1430a861b0d86) (w 0x91c51d428596d6 0x1ac43b286ef0f3a 0x21f400382850f42 0x3d2142c5770702)) (q (w 0xe1c14280df05a2 0x21941ff840307b2 0x1d412c840710da 0x88c10b40f58102) (w 0x1b2c0d2876e842f 0x19a437842238eda 0x1f2c16586b8850b 0x187c42b8aa70dae)))))) (q (q (q (q (q (w 0x2dac1428223192a 0x1b4c07286f08447 0x88c127c24f0ece 0x1e745a5839e8447) (w 0x93c11187950dde 0x88e07a83d9070e 0x53a142c3d90509 0x187c64a414f89c2)) (q (w 0xe04142814f10ae 0x20420584090aee 0x1bc20a7c3d900ea 0xa16053876709ce) (w 0xe1c11180f5029e 0x1c2588622829f 0x230c14081c1039a 0x2a5431586250bce))) (q (q (w 0x1e543ce830506ca 0xe1c0a787a10eca 0x6f207ac3d901ea 0xd9437c414f83ce) (w 0xb2e23a88648447 0xb4628285370b96 0x21f40b680390261 0x66c418834d0226)) (q (w 0x103c515822b0566 0x222c17082550746 0xb4405b85050a6e 0x96403a808101ea) (w 0xe423a89ac8073 0x3d428285370b96 0x27d44a140398102 0x104c000803881eb)))) (q (q (q (w 0x1dba01cc0810072 0x85400340819036 0xe65a9803882db 0x18f44cf843903fd) (w 0x175c49686710702 0x1b243a48759051e 0x1782170c7570ebe 0x30341238927139e)) (q (w 0x1f4436c86bb0df2 0x7c402c818e85cf 0x19cc4e785550126 0xb9c0e682c30bc2) (w 0x1bfc5dd8c9285cf 0x21a1a0c6df0f9a 0x1db436586e9012e 0xb9e1a082e70ede))) (q (q (w 0xb9c13b8a931611 0x29dc06f820f02a2 0xe4170887d02c6 0x2a04208807507b2) (w 0x1a8c07b86c282a3 0x54206ec0e101ba 0x116421440e1870e 0xe8c38781518766)) (q (w 0x58a070c07501c2 0x10445408b8110fa 0xa3c062867b0bce 0xf643b287a30da2) (w 0x39437742e18f3a 0x1b4403a838705c2 0xf601e80e10eca 0x38601e83830821))))) (q (q (q (q (w 0xb863a483210dcd 0x7d2173c3690b89 0x1dbc345832706d2 0x14da0fac65b0eda) (w 0x13dc34b87c71646 0x230c1e18553064e 0x17842f188570ce6 0xc8614782c30bbe)) (q (w 0x17821c1cc271029 0xe04161825513ca 0x1a0212ac321051e 0xc8636b86d914ba) (w 0x1ba43b7882b0d15 0x28dc19082550eda 0x2c2212ac3410cb6 0xb401989170336))) (q (q (w 0x2f8c00e80b517fa 0x95450485b9041e 0xf6443e816305c2 0x3842e58a810072) (w 0xf4134841501be 0x2e0212ac0750822 0xa3c2e3816310a6 0x1d943cd879d10fa)) (q (w 0xf6412a87a30da2 0x3842088a8100ea 0x20ac344425581be 0x1d5c36487590dce) (w 0xb8412883b885c3 0x2ec03243218a42 0x1964408858f01b2 0xda40e784b90aea)))) (q (q (q (w 0x1e7437786910916 0xc843d186d10f36 0x37c43e8163146e 0x9a453b8255021a) (w 0xe403a83d901c2 0xf6208803d1502 0x3282032c3270955 0x276205dc4ad026a)) (q (w 0x72c107818f0126 0x1ea43b386930de2 0x19434540e1946e 0x7cc52840658eda) (w 0x2094371416383da 0x2c2410e83ca831f 0x7b413b852483db 0x13e210ec74f0f42))) (q (q (w 0x19c40ff854f121e 0x185c42b88c30c82 0xc9c49683c3051a 0xc6c19542558916) (w 0x18f4422864f0ce2 0x9a61b2848b0c86 0x1d4413481a103fd 0x1d7412a83810966)) (q (w 0x1d5c3af87490eb2 0xafc0fa41a187b2 0x28dc0d687fd0bbe 0x21340b488cb0cb6) (w 0x240b78b0d047a 0xa7c064800704ea 0x7b405582770536 0x111c25984eb024a)))))))) (q (q (q (q (q (q (w 0x19940f641f590fa 0x7d60fa82558fce 0x28dc07088d500c9 0x232c003865b020a) (w 0x2c3c426816902de 0x32409286530cae 0x9dc063829b053e 0xf644a281ed08b6)) (q (w 0xe1c0d081f510fa 0x32603a8039007a 0x952070c3650f8d 0xe403a81a10192) (w 0x2672064c387007a 0x15dc2e584e313de 0x68620084050726 0x193c54a82bd11d5))) (q (q (w 0xd94321863d108a 0x2094090826e83eb 0x12c42d9426992d2 0xc6e03a887c857b) (w 0x7341b281f50ae9 0x1d643a8800703fe 0x7d63ab875f0e92 0x382190c0ab0249)) (q (w 0x3861ac8357064e 0x1bfc37b81ff0df1 0xc8619082708657 0xc821a0c0ed0f61) (w 0x10e40fa815109d6 0xf406481a10636 0xf6401c838700ea 0x2cec0a5823a82a3)))) (q (q (q (w 0x10e40fa8321841e 0xa6c58783d90072 0x10e40fa8151053e 0xe1c03a803d0342) (w 0xc6c06483d90072 0xd9430888ea82a3 0x1d440038327039a 0x1d5c3af87490eb2)) (q (w 0xf640d081ed03eb 0x109443480648727 0x63c504800880cb 0xe4c063829f041a) (w 0xf640d081f505f2 0xc6c0a8870f081a 0xe403a80c90342 0xc72063c387007a))) (q (q (w 0xda423c86910036 0xa7c2ba8c7306b6 0x7340f682770536 0x2674181887d0e6e) (w 0x1d943d1879907b2 0x87200dc79d0f36 0xf6400d8795060a 0x6e3b2874f0f46)) (q (w 0x18f40dc84390fd9 0x19c40e08149057a 0xa7c062857518e6 0x12c413482770536) (w 0x1e741b2879b0916 0x1cdc1828c02818b 0x6c0d08795018a 0x1d943cd879d0916))))) (q (q (q (q (w 0xf6406387a30e9e 0xe1c01e803900ea 0x31600880068037 0x312063c0010035) (w 0x7b2062c75110fa 0x31c0d080c5052e 0xf401c80750036 0xf60c081208037)) (q (w 0x1032062ca370359 0x1982063c2f905f6 0x30fa064c3a30752 0x26b20a4c6e718be) (w 0x303c3b64151896a 0x2e1c3e3418f8d96 0x75445941a18dae 0x3cc37e41f5809e))) (q (q (w 0xc9c4d3420d8f5e 0x1a4c41586f0843b 0x1e5436987a90f56 0x2434032876484d3) (w 0x3ee32d80fb17de 0x224a14bc5051229 0xe041c1431b961e 0x91c43e8577000e)) (q (w 0x1d24193863f0d52 0x1ca43ac87570eba 0xe0e1ec840307fe 0x1ca43ac83951529) (w 0x1d4407e832707b2 0x1d436483830e92 0xe43ab874f0036 0x187c08b84248707)))) (q (q (q (w 0x1ca43ac83650bf2 0x101c3ab83270ea2 0x1d41ec874f0706 0xf0a1c1c01b0072) (w 0x1bda1c3c32714a6 0x155a0d0c76d0342 0x28dc32d81a1070e 0x5a418e835b151a)) (q (w 0x37453e829d161e 0x194c003823d11ea 0x116c227838109c6 0x12b443283030aee) (w 0x100c12a84470962 0x32400d807507b2 0x2c220d0c383128a 0x29b212ac3cb0066))) (q (q (w 0x2fbc32d80fb00ca 0x93c089807904d2 0x24329816502d2 0x157c14e82a11556) (w 0xab4003825504ee 0x83c00d83d910fa 0xd341a282f9128a 0x6844de80c9081e)) (q (w 0x7b2032c0750706 0x1d41c180650546 0x1a032c0010036 0x1d3c03a887d0292) (w 0x1d5c01c87510d92 0xe400d806505a2 0x6c032850502a2 0x2c3a01cc0390eaa)))))) (q (w 0x95414e82a10642 0x19401c809b024a 0x6e5a980750036 0x1bf201cc96b1339) (w 0x65898a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031809),(2,4427691501835755520039),(3,1425454),(4,1026919682631073931),(6,810742502202146832),(7,11143157505202449629224),(8,12952805423),(9,589328374371474593181169139854),(13,16309264602),(16,18943669321190374361728578988364128290),(17,100957481266341228285886534),(26,1126024716178120914),(28,73148424815414103449813149),(30,106665178685611),(33,71334740861516989502693515),(34,626473225306158197038409457805),(35,1026919683100868776),(37,82209907429036952849022983),(43,1121502422772441265),(48,8412589102054688358575),(50,76171477058537498595442720),(56,6494010606653822582924),(61,1085498363825430667),(62,6368958896100940945220405467365416),(63,76473745672681269380055234),(64,8855301932278463569979),(65,15532527832722422530067),(66,1089950282312065105),(67,37783101309053563839152154),(77,1139547611231699131),(79,117570471193471488694116358),(81,14020088509750865256508),(83,12885696545),(84,16711688297),(89,9224362949183414943900),(93,138554639777961),(94,9150675063627129880742),(95,710612040883680386502258581518),(96,11142671185711993176078),(97,589297241801150067164668715068),(98,1360166255524700202),(99,1135033015212941530),(101,6936786507619185672332),(106,32342123342418310018056206),(110,12886179873),(112,12323505958480970825742),(113,34458333872108710161276942),(115,3579078221848289452046),(118,1080987064260730976),(122,19647258443769735723343901),(124,75264672256576809394880656),(130,123158188392481),(136,11142698173774585741350),(139,864793389546553377),(141,492781045625923436016862688574027442896910),(143,13020487818),(144,13020520586),(145,138005152481459),(146,1859722),(149,13355929156955920621615),(150,122105197422654854925770786),(151,9150666055327558418570),(152,13020536970),(153,13020602506),(160,107214464712872),(162,23757471843),(167,8892402596457726746766),(172,136902151053472),(175,9335079424827686338699),(176,13423141001),(177,8892168412026620747834),(182,106664977367086),(184,9335178535359059820653),(186,8117553796212875042955),(187,76171514204273410609610896),(188,10994736881380184383498),(193,95669055742090),(194,102266125508746),(196,238055944618015),(199,475416126587161768414245281806),(200,212523165492200682788326650029407069528578917757329434),(203,8781487945385206186150),(206,106115020095645),(210,34156102444244243623182365),(221,8781492448434943303822),(238,119857236893723),(241,1957934),(242,1080983763846643793),(245,10552519480646496944159),(246,1126033510526058683),(247,106114214789265),(248,131949784834078),(250,4169256925422611062801),(253,2213875024314985848846),(254,1080969475564880016),(255,13356005721448725102683),(259,86447051553017398090276976),(262,1117015860943790113),(264,133053390684339),(266,106664977367215),(267,36574175444396339576037408),(268,4427745561524495081490),(270,3948040131521341022225),(271,86446461225628507155324960),(273,131947905556510),(274,1126002723596443818),(275,12685058214),(281,619041957887140688031462580397),(288,11806479223652350337056),(290,9224493567318718824647),(292,74957828291418468139728920),(298,1126033510123397259),(301,132503030833198),(302,130857051824297),(320,911220587444230069240163860512),(322,15033958433),(330,282282671080314553641247957006),(331,139104933011625),(332,1139548160987406514),(338,76171218993309590941819074),(340,343045835697089763404560875736398035132430),(343,8855504605810728960144),(347,34458333872108710161285151),(350,136904365695145),(356,8043645193034236928064),(357,76473745618638075261067458),(368,8855274910682847076410),(371,37783101309053562094067729),(372,14794739153262386675778),(373,138554640179401),(384,179225227747334),(386,981890278393331745),(394,13356040329),(396,747788929053632133517843759151),(397,76473745663674068514472104),(401,74054823978158554413744268),(402,878307482668359705),(404,7017998479299053705291418459914246),(405,13356577748419785482270),(406,5132068675008003042503825859084482),(408,1117024664621220008),(409,1126020317459988618),(412,309514329630138468605683433504),(414,91279212335964145567596558),(416,1135039062525976672),(417,8892402614602286325936),(440,8892357580805304238225),(443,132504641470609),(454,133605428519125),(456,133055538430163),(460,37783396411922745173434400),(467,16643940382),(469,6789212565475876470904),(474,616552474404240257777425235982),(525,16980533489),(527,132502896591017),(535,8412710713539151020189),(541,5132046388762307148335130596581552),(542,1982691),(543,837748702038335546),(546,86446239360276122604666911),(564,9298240007363049431182),(565,9298023790046486437952),(566,1621361843598065704),(573,75264524673627466696597649),(575,125906967076897),(577,1135026959375114270),(585,139104932921525),(586,76473708765689470978318541),(587,9224214307853374275723),(588,307042076882487431396084695084),(589,36271648728982117673140258),(594,138554573168812),(595,1080959577744744497),(596,131957301805228),(606,1013422079767593006),(607,8043618117555973234715),(615,139104932602037),(619,869297544769175725),(624,12765561280206010277919),(626,130857052037286),(628,1071952929722818609),(633,136905507086517),(634,8043618171433854951451),(639,34155991763778153507848224),(640,309519165923789298674753200160),(645,1126020867820241035),(646,16309428443),(649,544751652661609759083127242892),(650,16644980760),(651,1117027414004367540),(652,16643940376),(653,1135043461982617780),(655,26106331250),(658,37783396411922745173442592),(663,1008926176184057889),(664,1020099166546597742856454406176),(665,11843593371688433352735),(684,9224362949183079407755),(686,130857051758761),(688,34154552733070276633559054),(690,134156727894235),(693,13577312604388730609711),(697,14351864145614343323654),(700,14315123789751604543522),(701,14508844018487257410519054),(702,15089733908562725388294),(703,15089887040847405711394),(705,3023169),(706,2951794330158877687822),(707,3547451),(708,16712007873),(710,3481873),(712,39548995546995263852230228404205830286),(713,3449113),(714,3416349),(715,3023135),(719,1090001966875492521),(720,238046415151118),(721,14647165183078376472610),(723,14499591248083033849922),(724,26844528754),(725,26307657842),(726,15973703867),(727,1071952929722081323),(728,4612194984013112664081),(730,3350823),(731,11031603344631304355874),(732,16712097973),(733,1445681871819456526),(735,3481903),(737,1080943082922844193),(739,114852565058373786924490781),(740,6511279955996864819152294406127648),(741,2040037),(742,237499880882190),(743,3383611),(744,309519165923712734181814820878),(745,1094500068475175116),(746,133055538430023),(748,2515266397298923014271456770277404),(749,3350845),(750,1130563),(755,3547457),(756,75566276427611317466275994),(757,1139544860909068461),(758,27112964210),(759,76171514199768713013887147),(760,27381399666),(761,14942313105852063088706),(762,15052993570294320398402),(763,3187015),(765,32340942606690650935255054),(766,9335178535360200933549),(767,3219787),(768,3023183),(770,3481935),(771,1080980472493310064),(773,3579082699059637731345),(774,15033565217),(775,123616834470152191827386402),(777,2842945),(780,136905372827824),(782,1130526),(787,4169450606599229636640),(788,130857051955366),(790,3219811),(791,73450656270316660896366786),(792,11409670190),(793,6125535304028468298201679662481442),(798,3383659),(803,1134986279256317967),(805,16241475698),(806,16107257968),(809,133603213639846),(810,10470113308),(811,133603213525146),(813,1080969473349263407),(814,16644128888),(815,1130602),(816,134156727763131),(817,136355885244595),(818,136355885326525),(821,6510092321),(822,16980533486),(823,1139516821147566234),(825,3416445),(826,11806208973589243494429),(830,94905289007684416478355482),(834,133055538405577),(839,133605428519114),(850,1130520),(858,133606300934298),(866,95669055742107),(896,16175087785),(899,12483379258),(901,12886032448),(902,34156139261156903793066016),(905,14630862938),(907,15033516128),(908,1126033512673747122),(910,2951812335760220307470),(912,2730433392477196206094),(914,136902151209120),(916,2048241),(918,1135006073687965820),(919,4169432588352093552672),(922,1950108670390173727),(924,1130540411238703316),(925,8892402627796627038377),(926,1139547611231748280),(927,2048046),(928,626472622208523625060424384684),(930,32342123342433154566053902),(959,133605764063437),(961,1292583126337929242),(1005,16309248198),(1006,8264925050529462878257),(1007,13429788191944845393964),(1009,864786795631353905),(1010,1504264404458881094),(1011,134156727894203),(1012,3383583),(1013,2629919),(1015,1292568831210160160),(1016,72846562218811482409656486),(1017,1288079525166710815),(1020,1292568830941724704),(1021,8264979067335235330075),(1022,3383599),(1023,12986944725439260139551),(1024,15571108015),(1025,194065950040078),(1026,75566239389998634444882090),(1027,16980492475),(1028,539769061058762446553242501160),(1030,9335147007962980720844),(1031,9335079443522806939842),(1032,3547423),(1033,9298276039463032807609),(1034,11806425149669892284448),(1035,292764765259030545),(1036,2482463),(1038,10551947470165694996494),(1039,11142315338119512449038),(1041,4624946526731039330177480918401192),(1042,13020586122),(1049,19647258443765338347929626),(1050,8154325639884241059904),(1052,8338793078423386849326),(1053,16980492507),(1054,176473763995662),(1055,2398346971950310744078),(1057,139104932528309),(1058,3514721),(1059,2892097),(1064,1292586425543950368),(1066,86322065391674),(1067,3383643),(1068,2892123),(1070,3416379),(1071,2580767),(1073,16912564348),(1074,9335079445721964413122),(1079,107214867234971),(1081,137453719216323),(1085,3547439),(1086,2048175),(1087,13355929156955450859567),(1088,3514655),(1089,136349106462736),(1090,15570878639),(1091,14315123807345938333762),(1092,139105000005820),(1093,139104933011640),(1095,137455262802098),(1096,136355683762240),(1098,19647258394225192422604814),(1099,3383631),(1100,131957301805227),(1101,3416411),(1102,1135044010932404336),(1103,139104933011688),(1104,2744607),(1106,9335133471322622247056),(1108,11745443982),(1109,1134992872366907451),(1110,8929061886975671803965),(1111,13577925135720098955312),(1112,15973507238),(1113,2398328957551801262094),(1114,8265123215508995563547),(1117,1771099121151472033806),(1118,8781487944834846146698),(1120,16711983288),(1121,3481969),(1122,1135030266030686301),(1123,11806208971939372072977),(1124,19647110820272602746191886),(1125,6494024117452704669832),(1126,68917073694226017743511697),(1129,9298244511517264969932),(1130,19647258394225192691040270),(1131,309519165813032273038830600224),(1132,137453651910810),(1133,32340979549718945017839630),(1134,1116994973847191595),(1136,3416427),(1137,131956496572573),(1138,109412398870107956040917039),(1139,14020088508102268911676),(1140,133605361270938),(1141,13577366650333239574576),(1142,8412728729038447247554),(1143,7084252354570109820987),(1144,8855301946026721869968),(1145,7084401006900703273116),(1146,136352328261805),(1147,7084387452663326171179),(1148,623997044361407792359927455888),(1149,16711614569),(1151,8892357587952331268290),(1152,1135044011537268948),(1154,1135043461982617789),(1156,139101174407328),(1157,1139548160517701693),(1160,9335178535360402260172),(1162,16712106153),(1167,194066956681247),(1168,133605831098555),(1170,9224362949183415091394),(1171,11806479192865420607517),(1172,72542412014223955658661931),(1173,123617277192009961460531234),(1177,3579082725447983947802),(1178,13356005721448725102666),(1179,1121528814340014256),(1183,3579064711049474465818),(1185,1288061931168718877),(1186,16309403835),(1188,1139544862452711644),(1189,62871522110316105037914252),(1194,136351925035066),(1195,184170345390094),(1196,4169450593403546238990),(1197,1126002722589589565),(1198,1657386792527921249),(1200,1585333595798052896),(1201,12987052816778924392473),(1203,136904768766150),(1205,16242131145),(1207,12765709907790410276893),(1208,4612172457219889520669),(1211,4169450606599229489222),(1212,1008926170479853643),(1213,16712081577),(1214,13577312604388260847663),(1215,1562802403186180128),(1216,15906644173),(1218,13577348635934797013040),(1219,37783212016548400826384464),(1221,16712106225),(1222,1139547611231781084),(1224,123615100291544634567647238),(1225,94904624852840169098043423),(1227,1292591923034980366),(1228,136902151209136),(1230,8412728729037172129949),(1231,76171551124784806201295058),(1233,1508759207657734176),(1234,3579082725450802528270),(1236,37782916796570231252451357),(1237,136905507086549),(1238,9335079443521531822237),(1239,1418702609883824188),(1240,136905372827856),(1241,8412728721890346549405),(1242,1288047087694594065),(1243,2951794321361710825489),(1244,16712106177),(1245,9298140900131283918875),(1246,16309428411),(1247,11806208973589042167833),(1249,1085463728873414798),(1250,95669055742095),(1251,75262421235841874316984368),(1252,8117414157133615824923),(1254,136905171419337),(1256,2951812335760220307473),(1258,4169297444625050714129),(1259,4169297444074959347729),(1261,9298280542513307353309),(1263,11806353092076122865689),(1268,9298280542513911333085),(1270,136904768766153),(1271,16711958729),(1272,8929093430319905046642),(1273,10551947455322220896270),(1274,1292568831210225696),(1275,2398346976348357255194),(1276,76472970792326687394119834),(1277,76473782579687914410311892),(1278,1360178899908419598),(1279,134706416558269),(1280,34155991687194967395319822),(1281,133605831172274),(1282,157232310509585),(1283,139104932921557),(1284,2039977),(1286,13577366650333239771216),(1288,130857454813369),(1289,11806479192865622065184),(1290,71939498851661743459262602),(1291,34155991687204313848217632),(1292,66498742345067554189582476),(1293,133055538430150),(1294,16175087817),(1296,11806479192865622130720),(1297,16980517083),(1302,8855274904080005603375),(1303,15369437304),(1304,1121528814340161702),(1305,9335178522163913654445),(1307,9664061455),(1308,1657386792259026961),(1310,1130531062839468198),(1312,1080966175620202523),(1314,105557411618831),(1315,8929021365024385925136),(1316,1089970077414260850),(1317,8929093425371431690354),(1318,68915929924028158407221423),(1322,71939498793112749145948328),(1323,98967590600734),(1325,37783101309053013345042446),(1327,864790096045736000),(1328,708174246064032542235635736590),(1329,1085464278964977830),(1330,833262149740863630),(1331,1071958427885191337),(1334,1117012560865607769),(1336,1504261105521393734),(1337,1504261105521393678),(1340,1139547611231781052),(1343,9261116808148521705641),(1347,9335178535360401997996),(1348,96216999387166),(1349,1126020867820241100),(1350,8412728724089973784721),(1351,1085466478122491934),(1354,1585329197751697440),(1356,1085466478122246174),(1357,1139516821147680944),(1359,8892357587952868163778),(1361,16980517051),(1362,9335174027362191507637),(1364,11585037196439035723823),(1365,1099011915781652647),(1366,9187528012779088347330),(1367,1121502422638133421),(1368,76473561164692741804105885),(1369,136902151127206),(1370,1117024664621293736),(1371,66526963769374),(1373,1914091971019145233),(1374,1080987620392738960),(1375,138546787344459),(1376,134702523916454),(1377,1139516820946280621),(1378,1071953480082833547),(1379,1089973376754548902),(1382,1085491219280551951),(1383,1117024664151253160),(1384,309514329630138468605683433501),(1386,873801144060993707),(1387,9224245838549129486490),(1389,1585329197751664672),(1390,12349472943),(1392,8412728714191080497297),(1393,139101174407344),(1395,8781717634463827353766),(1396,32342123342418310018080782),(1397,1139531666702287002),(1398,132507124932784),(1399,1026919682631073959),(1400,9150666055327558205606),(1401,869283245211238416),(1405,1121497474366013608),(1406,1008885488952279121),(1409,1630361895557619754),(1410,1071953480082833552),(1411,139104395681967),(1412,133603280773290),(1415,124806650757288),(1416,1026923531391565992),(1417,869297544769167533),(1418,1135041812513841332),(1419,9150566931049000927325),(1420,990912328102273181),(1421,75566276283478535056892058),(1422,8412584595155989176465),(1424,10403045406),(1426,13577366650333239312401),(1428,1135041810500378803),(1431,12349489327),(1432,238047421792287),(1434,16711614633),(1436,1089973376754507945),(1440,133605361016971),(1441,98967590600728),(1442,1139544860909068476),(1445,981870484633411611),(1446,86446239585456102966550542),(1449,195),(1451,3948017612971300880415),(1458,1008905284121591904),(1459,136354475171936),(1462,136354072518746),(1464,6862891406993494630427),(1468,225322920576877649162462814222),(1470,11585118260681968443421),(1471,4169401060402902859807),(1472,11806425149670160719904),(1473,1621361843598065703),(1474,216198623187435551),(1478,1089956879381307423),(1481,27808651491857247890653210),(1485,264946673646399610962649014289),(1486,122408351372412926619615298),(1487,11806461196059701379097),(1488,123315045737123898500644930),(1489,837770697841623155),(1491,1657386792259166225),(1493,75264598474123358590607554),(1494,1071953480082833423),(1495,16779190447),(1496,173175161962510),(1497,2213875024314985824270),(1498,1441249191900184608),(1499,4611951758295341195293),(1500,37782510941179011878092831),(1503,1139547611231649980),(1506,1360184397399375886),(1508,1855545175863328785),(1510,133056477839526),(1511,1292559484488859662),(1513,36271980896493828345233474),(1514,16711753912),(1515,13577348638134156230704),(1516,10551947470166701637663),(1519,4169401058203879604255),(1520,75566276283478535056892043),(1521,623997344747949569275357003930),(1522,1734183115005916078094),(1524,1771099121151472033809),(1525,66497856824778177679360139),(1526,136905372442797),(1527,131951059804241),(1528,1135041811104358579),(1529,1585320401054203921),(1530,16712081592),(1531,157233317150751),(1532,1071952929924194446),(1533,1026919682631098536),(1535,9335061411529963667552),(1536,2398346971401226027025),(1537,34156139337732941200875552),(1539,37781330155877120331718670),(1540,12765709907790813421594),(1541,9298140877039728304144),(1542,8855419025868774957083),(1545,1585388571379499040),(1546,37782879876034095910985742),(1551,15973810371),(1553,139104932765880),(1554,301758769300455438),(1556,851283145185796126),(1560,13355924648408021164079),(1561,1080962878159519856),(1562,1135026959979126877),(1566,1139547611097333965),(1567,3948040130967558660110),(1568,1026919682966642856),(1570,10551803340134145040398),(1574,68915892990001016466546833),(1578,136355548913776),(1580,1080966172666880043),(1582,1080963428250927248),(1583,102258474082319),(1585,136355683368976),(1593,981883686357368922),(1596,1116994968679555130),(1599,16980582581),(1601,9298275991627162722397),(1602,9298239962829606887517),(1610,12987624852547017867296),(1614,1089975026156241062),(1615,32342160285446053338234894),(1626,16712081601),(1630,133053860495529),(1631,136905238257831),(1633,16040927442),(1635,136902151217333),(1640,37782510941183409119297567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236203ac20b0755 0x1fcc5b8407990de 0x73c18c40c981ae 0x12c43e787430f92) (w 0x1f5a07dc063095a 0x8bc58a41498a86 0x20fa0a8c98b17ea 0x1a120d0c04f03aa)) (q (w 0x10d4432824f87e2 0x9a63c587bd0862 0xe2156c54310f9 0x1e2c3de803987e6) (w 0xedc1dd85f485a3 0x70401380708633 0xc861688430863b 0x10f4508434d8db6))) (q (q (w 0xe0623784ad0a7a 0xe0e40e87eb1441 0xe1e11e81c102d9 0x5b60e081cf02d9) (w 0x27c464e89fd0e85 0x9443c58999042a 0x2e041c382c0839f 0x3941a643878586)) (q (w 0x301c36d434d81be 0x9a421887d705a2 0xe043e781cd00b2 0x15fa134c6fb069a) (w 0x22cc10d828b0486 0x1b6c35e8059107e 0x1c8c3dd82d10517 0x17c41c087cf039a)))) (q (q (q (w 0xe4e37d834d0a42 0x73439187bb0515 0x14842f883810f9e 0xb0a145c6fb069a) (w 0x21ec2bf800f0316 0x196411f82430bce 0x16d40e68ba7142e 0x14f411e88168317)) (q (w 0x1af434d818b08ce 0x10b41ad828b0212 0x17c41a682690726 0x1f3c29087230f76) (w 0x20020c5c6fb0702 0x20445024269887a 0x119c5d3828b8cb2 0xe043e7869b04d2))) (q (q (w 0x9a60c580070df6 0x8ec0ec8b110245 0x28240a682150a76 0xd36562864a8247) (w 0x48c0ec824d1491 0x21f4504834d04d2 0x534258878b0f7a 0x14ea091c18b000e)) (q (w 0x1af20c5c24d1582 0x48e37d812301d6 0x36c2338abb0b39 0x8a402780e90a72) (w 0x2b1c55981c1148e 0x1ef4030814d042a 0x8a63b882510f16 0x14e43fe84671791))))) (q (q (q (q (w 0x5b462e80f9039e 0x9443e7878b00c6 0x2e345c240f9826e 0x67411381c10286) (w 0x1a6c086872505a6 0x1d0c02c825101f2 0x48c3b886bd0452 0x3e637d83810f9e)) (q (w 0x1c94169819b1491 0x676128810d03de 0x2a6054828b1471 0x67434d816d01d2) (w 0x1dc412886bd01f2 0xe043e7878b0246 0x12445940f98df6 0x2b140c081c11152))) (q (q (w 0x1c258814d0c96 0x1f5435e8247102e 0x3e4000877101de 0x48e07c8c630df6) (w 0x5340cec8f5032d 0x231c0e08007042a 0x16fc2ef80fb058a 0x3bc3c5859d0fd2)) (q (w 0x1af4123875b0df6 0x3e43ea80010ee2 0x318c0778123140a 0x1bec07c80010ee2) (w 0x9c13688ac81f7 0x9dc03b80730212 0x9b408488ac80ef 0x9dc03b802d086a)))) (q (q (q (w 0xddc1bc82c102c2 0x1fa40b787cf0bbe 0x36c5f281c1039a 0x8e432580591192) (w 0x3ec0a1814d0e86 0x1af412386fb01d6 0x3e43ea80010ee2 0x249c0a488ac80ef)) (q (w 0x1d6a091c6db0582 0x27cc04a879f0a92 0x48c2ef87e901b2 0x91c37d80eb0db6) (w 0x3e43ea80010ee2 0x48c08483208247 0x52635e80fb0e52 0x3ec08482d10865))) (q (q (w 0x3ac40a873e82c3 0x43b882470df6 0x36a0e7c0f90faa 0x20f40e742298fd2) (w 0x1af407581610246 0x3e400087710df6 0xd32091c1490f9e 0x177c40a80070962)) (q (w 0x1f3c091806b0452 0x3ac07d80490292 0x1dc435e82470df6 0x1dc07c87d50002) (w 0x1c25881bc80d7 0x177c16288150382 0x3ac0a487cf0452 0x1dc435e82470df6)))))) (q (q (q (q (q (w 0x1dc07c87d50002 0x79c05e412380d6 0x1c2588bf9037a 0x1dc035812300b2) (w 0x1ae07d86fb01f2 0x29240be8237036d 0x1641ab4077849a 0x10e2508042817b)) (q (w 0x3e61ae83dd0849 0x1c3c58a4b0429 0x94403587ad0022 0x48e0a6818a81f7) (w 0x1eb4008800701f6 0x1dc207dc77100d6 0x109a07dc0fb0002 0x163430f8067011e))) (q (q (w 0x16743f481d503ea 0x16c06d869b010a 0x3ec03587ad0092 0x52619f837a811f) (w 0x22a40c0818b0421 0x8ec5fa87cf011e 0x3ec37d80f3029a 0x192c35e806b0f5a)) (q (w 0x5862e482c4811f 0xa842a184b10465 0x94c1268a490f16 0x16c03b41b7811e) (w 0x5840e081d50d36 0x8f425787cf06ca 0x1ac3d686bd0206 0x23c129864b01f6)))) (q (q (q (w 0x39c06586da80ef 0x16c0128085022a 0xaec03587ad0092 0x1bec047824d01f6) (w 0x1de03b8570810b 0x1e7c454802d0109 0x192c0be80770a82 0x23c129824d1492)) (q (w 0x12462286fa80ef 0x1b6c2ef87e91152 0x1dc13b82b113be 0x192c0be81b70eb6) (w 0x94c1268a49047a 0x1eb404786bd0206 0x22a203bc0fb00d6 0x94c1268a4902fa))) (q (q (w 0x9dc0654085811e 0x40c49382c10db6 0x3ec03587ad0d7a 0x5f63f48a0482c3) (w 0x45437d81610bbe 0x16c01680250d36 0x93411e82bb010a 0x1eb404786bd0206)) (q (w 0x1dc3eb80fb00d6 0x2bc58d40778c96 0x23e0b28b38810b 0x29c35e82471165) (w 0xaec03587ad0df6 0x22a402487d501f6 0x53425881b90382 0x29c45940af80ee))))) (q (q (q (q (w 0xaec03587ad0df6 0x79c34d416181f6 0x91c4598acf009e 0x29c047843d0382) (w 0x60456286fb0d7a 0x12c40a680af0c96 0x1ac3d680770faa 0x36a03bc0fb0576)) (q (w 0x3cc37d40a7979e 0x2be07d806b0f5a 0x1d0a0dbc1530355 0x73e37d807700b2) (w 0xeec108c3b717a5 0x109c2128337077a 0xef4108422986aa 0x244110812c8423))) (q (q (w 0x17b41238b9f02c2 0x1dc3a180fb0e46 0x8442ef859b0b26 0x187c114836106ba) (w 0x36c2ce86050fd2 0x1af405781cf0df6 0x1eec3c4806b0f5a 0x91c5fa87d480ef)) (q (w 0x17cc1d08091047a 0x1f3c108842300ee 0x8a41b2836106ba 0x1ac3d687890f76) (w 0x166c2c986bd01f6 0x1fa430f859d0c0a 0x1bec05781cf01b6 0x1de256893680d7)))) (q (q (q (w 0x262a048c7e917ed 0x67c03b40af8a1e 0x284c3ef40fb9362 0x147c2bc416182e6) (w 0x8460ad849a839f 0x18ca110c5430ad1 0x162400041b7836e 0x25f413b81708453)) (q (w 0x18942f388c30586 0xd940e684270c56 0x8ce1478b8082e3 0x6ea134c3df0785) (w 0x18041ab42bb80b6 0xc86258846485a3 0x1a19bc2ff0179 0x1504545434d835e))) (q (q (w 0x11bc2568c1e86f7 0xe5608484308727 0x23fa1cbc535158d 0xd621cfc9b1089a) (w 0x1e0c40e43a19142 0x2bc1cf43ab814a 0xd6c1aa439f9316 0x16741ec8605085a)) (q (w 0xeb619380d9193e 0x9821dcc80f1689 0x3243a743c390be 0x73450b40c983d6) (w 0xf1617f8bcc83d7 0x13221e5c5df1029 0x1bda1ffc473095a 0x1bc437c86ef034a))))))) (q (q (q (q (q (q (w 0x16ea0d2c6c30dce 0x10160e6881500b2 0x2a1a204c3df1529 0x9ba205c13b0a22) (w 0x2952138c2710d8a 0x28b214dc29f0536 0x10360d781b11252 0x103e1b1835f0be9)) (q (w 0x1f1c5f7832713a1 0xa8461944118d32 0x2ac3264413853a 0x299c0cd8c32882b) (w 0x12c420ec22b0372 0x15bc01682748843 0x5940c08ac514ca 0x12c40908a668853))) (q (q (w 0x8dc11a84290f0e 0x16c10044299866 0x113e0c08ac5037e 0x4cc0c0802d04d9) (w 0x4ce11582350f0e 0x604227856f0449 0x15bc0df4451826e 0x4cc2288121044a)) (q (w 0x8dc3c384290496 0x105401680b48267 0x1524009841d04da 0x8d411b87b90ade) (w 0x4e099817b0276 0x5ec009842104dd 0x4e11b82350266 0x170c19383a11409)))) (q (q (q (w 0x16c17f879d0d32 0x11942d6876f0092 0x10f425880611152 0x6043dc87870f8e) (w 0x4c32986f90c9a 0x2943ac4013829a 0x7340d540618f3a 0x1c9402b82d2816b)) (q (w 0x2545d8405784a2 0x12043c0413396fa 0x25f20d5c2d905ba 0x2b6a112cb810b06) (w 0x1641ac424b98f2 0x7543f789b48743 0x68607781a0882b 0x135c5898b1d00bd))) (q (q (w 0x23041048a09008e 0xb9c341405f846a 0x1ba437f86c30dee 0x12ec5f78afc85cf) (w 0xb9c06d859d1186 0x15240658467118a 0x4c56b8115147a 0x2fd422781c10336)) (q (w 0x2c02484b1042a 0x16c0828025005a 0x8e411a82091412 0x76c023405f80be) (w 0x82420f8a630197 0x2fc455e8b28842b 0x8d446082150a76 0x16c02f82390302))))) (q (q (q (q (w 0xb9e5a9882480bf 0xb4a062c65b0189 0x37c3068285163a 0x107e0e688ea883b) (w 0x1b0c1f181f1130d 0x108637786f90dfe 0x12da1cac99d0729 0x10a637c86ff03e2)) (q (w 0x100c2a182a11465 0x8560c082148807 0x2fd2227c4ad1461 0xc8c5944451846a) (w 0x604454432397e2 0x57a22dc2e708b3 0x116c016805f057a 0x8d446082e7087a))) (q (q (w 0xe941c8405f841e 0x17e02f8006857b 0x33c139834f1131 0x37420380ab0442) (w 0xb3c22882e70a86 0x10da1a7c23501be 0x33c020803b02ee 0x37400580ab133a)) (q (w 0x83c1a7853d08ea 0xb3c22888c105ce 0x230420e823501be 0x28240af4041846a) (w 0x128c5048046819f 0x2ab411a88c10412 0x14f429d850f0016 0x88411a82e71182)))) (q (q (q (w 0x1f1c64f879c859f 0x327c3ca434f8df2 0xd3c39786f10f52 0x1be439786f08723) (w 0x7041c8c39100b2 0x9c5048047034e 0x10413980930162 0x156c1ec853d08ce)) (q (w 0x17c16788c10a76 0x150c104823508a2 0x9ac06743a585ce 0x8d446082e7074a) (w 0x69e0bf81a6819f 0x2cd2135c3230a75 0x2dfc45a4323846a 0x88c21043a5981a))) (q (q (w 0xb343b6441d8de2 0x7040e68b7f12f2 0xe941c8834f0e42 0x13dc462841d00b2) (w 0xbfc229853b0b5a 0x11a432d434f88ce 0x70416681a70226 0x2c401388c50722)) (q (w 0x15bc1398093005a 0x5fc233834f08ca 0x9aa0d3c43d0a7a 0x11c0d380ab007e) (w 0x8e4104820f0646 0x8d4460845105ce 0xfe067804100be 0x11e3e981cd0ee9)))))) (q (q (q (q (q (w 0x10b41d9835b066d 0x2c545fb859d0c0a 0x5dc21640cf8a76 0x230422882cd163a) (w 0x14ec59482f717e2 0x69e11a820f007e 0xa3c0e681f1138d 0x1be437486c30dfe)) (q (w 0x104228805f019e 0x82401f853b17e2 0x238c0d38235041e 0x114411a853b1652) (w 0x17e1678041807e 0x10402f8bd510c9 0x2304173800b007e 0x27fc29d403f846a))) (q (q (w 0x14ec0af8b148083 0x17e46083d31412 0x14f466182bd0a75 0x99c020805f0ae2) (w 0x824173803f04ca 0x1bc201fc235041e 0x22841d040418906 0x11fc3d3405f97ee)) (q (w 0x2fbc57e87aa819f 0x52618b8148834f 0x872104c0d50f51 0x2eac07d421d87be) (w 0xda41ab4239827a 0x99e186821084cb 0x1d2135c18b1499 0x1c941698c9d0336)))) (q (q (q (w 0x2acc128852103de 0xaac0f4899880eb 0x2acc1018bb683d3 0x20445a680c083df) (w 0x135405142cf90f6 0x226c339825f09c2 0x2074052859910ba 0xfc55940a387be)) (q (w 0x494171892085cf 0x8ea171cb090242 0xe244fc423b807e 0x12bc03d430d85e6) (w 0x9562a3825480f7 0xa62191c2f71019 0xfe424a42998a7e 0xd3e2a48558866f))) (q (q (w 0xb8a11cc3930471 0x151c0f642e384aa 0xe461c9839e83db 0x1d2042c5490109) (w 0xbec186407580ae 0xe7e2e589da861b 0x1fc2078c0f10c15 0x6340b043a5895e)) (q (w 0x7d607781f482c3 0x46a061c3df0185 0x164003411b814a 0xa8414e8b0e87f3) (w 0x10860588496883b 0xbf42b3834b14f1 0x141423b8475083a 0x10760e08bac8697))))) (q (q (q (q (w 0x10c221bc4e30765 0x2541e144518216 0x13745814453988a 0x25bc3e5445b8792) (w 0x11a63ec86dd0f42 0x112c3de801b1291 0x2d2c25f4473889a 0x11dc39e8cbc88f3)) (q (w 0x2bea23fc00104a2 0x20ea240c00104a2 0x2b1c22b8a1b08aa 0x308c29e8c7f1116) (w 0x1a241c00104a2 0x94456181e9146e 0x191c37f448f8002 0x125623f84808923))) (q (q (w 0x303424bccbf0b59 0x94410380d90476 0x1a6402780df0002 0x29e224dc6f9021a) (w 0x7a456382cd055e 0x4ec09a82ab1586 0x125400082e704a2 0x2157c00105ce)) (q (w 0x331c24042cd899e 0x1c9412882d30336 0x56600081590002 0x21740038c5904c1) (w 0xa1c0f78599029a 0x81c3e986f91482 0x37c00086d90eb2 0x1542103c1590216)))) (q (q (q (w 0x1b0c37f828703e2 0x19444088673140a 0x13dc2338a390cb2 0x2d4c4dc853d02da) (w 0x42c06f800104a2 0x21f2169c20702b2 0x37c05444a18a8a 0x944103874d02da)) (q (w 0x2a60ac86e70002 0x2a20b6c26b15b9 0x16fc20640a985a6 0x1c51b8c450b3a) (w 0x2bcc0f78143029a 0x2a434086890d3e 0x43406f80010832 0x14f2054c1590216))) (q (q (w 0x1a442d681ef88aa 0x94411d8697182a 0x1a1c51b869f0002 0x37c20c868115e6) (w 0x5340ac810b021a 0x412880a90476 0x193c51c849a840f 0x6bc2e087fd1102)) (q (w 0x119c10381430216 0x5340038a370452 0x412880a90476 0x1202085c159021a) (w 0x455789990526 0x4340e0810a821b 0x944054823b0296 0x7bc40340a98002)))))))) (q (q (q (q (q (q (q (w 0x42e00082510476 0x120c05441598152 0xaac24a40a982b2 0x9444cc8ae31536) (w 0xb3424041598002 0x11fc00082511586 0x2de40b987a8840f 0xee4579879500b2)) (q (w 0x229423a80df00c6 0x14442498909054e 0x41288521145e 0x1d443be81590382) (w 0x2a410380070022 0x2bf424783b480c7 0x120415781e90286 0x1c00887ab00c6))) (q (q (w 0x2a4000847f040e 0x18e08581590382 0x16c4349810700e9 0x16409986d30f52) (w 0xb9c10187510de2 0x1ec43d580011566 0x18c05480070022 0x1c008871680eb)) (q (w 0x22c441241078152 0x9440a684b1165e 0x122c4d4410b8002 0x41e08581068267) (w 0x1e544bc80a513a1 0x2acc0b680748217 0x41288521145e 0xed203ac1070016)))) (q (q (q (w 0x1f743498afd00a2 0x443d581430002 0x2a403a814d000e 0xfac2698218820f) (w 0x239447385510132 0x2384339867d1552 0x1bc204cc28710ba 0x16f40d8815980b2)) (q (w 0x3b43d481730132 0x1d440838c4d0da6 0x41288521145e 0x1ec43d5814b0286) (w 0x1d40a680070022 0x1e5204cc0630152 0x1ec402c8c15092e 0x443d4805701be))) (q (q (w 0x2a4031814d000e 0x15e04c800100ea 0x31343278afd11d5 0x15c0d786d30ffa) (w 0x1ea40e086f100b2 0x1eac3d88099021a 0x52c0a680070022 0x2a403180750286)) (q (w 0x41288521145e 0x1a4a000c001196a 0x141c12240118216 0x1d9c164818e80af) (w 0x258c37e40638eca 0x53419040758de2 0x37c06680dc8133 0x2dc01380d28153))))) (q (q (q (q (w 0xadc3af40b78172 0x33637f87cd0f46 0x34e35482470eb9 0x1a42076c1bb000d) (w 0x1a24345869f0672 0x42e208879c820f 0x2d32086c5fd0ac5 0x3620b6cb4b0786)) (q (w 0x2a20c7cb4d09ea 0x2e2054c0df016e 0x443a840b7805a 0x6fa008c6f10f52) (w 0x12451b800702f6 0x6ee55f87a28173 0x12405c805901d9 0x3b610687728173))) (q (q (w 0x7a65ec859712f9 0x81e37882090f29 0x82651b865b0af5 0x8365df81a31319) (w 0x41e3498bef020d 0x1bda10cc7350c89 0x8a637786e71862 0x9163a78c7919a1)) (q (w 0x25ba128c0590df1 0x1d7a135c9270c26 0xa4e45586c9051e 0x9601280b701a1) (w 0x1ca05bc1e10195 0xd943b740cb862a 0xaae1b28758854f 0x108c21383611741)))) (q (q (q (w 0x1a8c12386fc855f 0x64618581908593 0xb3612a81831611 0x179c4618985057d) (w 0x174a15fc67b0cee 0x1bd400d83ef07da 0x19cc47386f685a7 0x1be406e83870bc2)) (q (w 0xa3c1ec82d313d2 0x267436180010dd2 0x1bd437688650dfe 0xe9c00d86fa85cf) (w 0x1bd437688ed05ce 0xc2e476801a85cf 0x219218ac9810951 0xe54159432196a6))) (q (q (w 0x8ac2a182010282 0x14d42b68563058e 0x2852163c1670892 0x2a3441182010962) (w 0x59c22480090282 0xb1c4218c23085a 0x11d423784490642 0x28dc16785cc8283)) (q (w 0x11e44db42c785c2 0xb1c37786d10d22 0x70422881d7000e 0x10c403780df06b6) (w 0xe5c40041d7885a 0xbdc28b843d029a 0x88403781fd0276 0x10b429f856d0862)))))) (q (q (q (q (q (w 0xb1e0cd819f0ad2 0xbdc16385d503ad 0x15a429f85410442 0x2ad20ebc19b033e) (w 0x4f409a831700fe 0x440081fc80ff 0x10f42b681d700fe 0x10b4218806f0a7e)) (q (w 0x1fe0cd819f0ad2 0xbfc0a18a370b09 0x76c003845d08be 0x15bc0e0807f0982) (w 0x1bc1ad853f087a 0x67c2b4842d0862 0x25aa03fcb530336 0x4f45a9886507e2))) (q (q (w 0xfc400d807f033f 0x1b3c432407f80fe 0x13d20ebc4070daa 0x3bc20a41fd9696) (w 0x1a6407785a0858f 0x145c48842cf8ede 0x9ba170c2f105e6 0xa842b48199007e)) (q (w 0x100c49243178a86 0x15a40cc826f0cc6 0xc5c28b82ef0542 0xc8609d8543021a) (w 0x2ba21cac1cd0971 0x1e843e586dd00b2 0x12f4035851d0dfa 0x15c40988be10962)))) (q (q (q (w 0x10c41ad80df0642 0x145c17082ef085a 0x4f409a813b062e 0x66424f810d0806) (w 0x43615085430ad2 0x432170c96b10c9 0x43615082e3033e 0x1dbc345865b1649)) (q (w 0x10940c88422833f 0x177c30f82c30582 0x9f42cc87e90b2a 0xc5e474801a8323) (w 0xc8630c834700ed 0xa5c2e5822b0635 0x98214bcbbf1116 0x14743b9431b935e))) (q (q (w 0xa5e1068296868f 0x16821cbc0a50791 0x1fac3f943b5809a 0x73427f43b99442) (w 0xf2600080dc8787 0x2bc21f5c13711e1 0x2b6a201c45f02d6 0x1aa206c815108e)) (q (w 0x1445394411937a 0x10b40d3405186d2 0xa5c035441586b6 0x1a5c0ea876c88a3) (w 0xc4421b8a1c88bb 0x227c25688d305fa 0x2bb419089ab1316 0xc462378393095a))))) (q (q (q (q (w 0x10de5778b0f089d 0x24ca23cc41b00d5 0x1cec29e447f812a 0x1404385447d88fa) (w 0x1206431864d0cbe 0x15e17e80570765 0x1240d983c506ad 0xf163008a388367)) (q (w 0x1c6a00ac0150095 0x12e08c811d1606 0x2b8208cc2a31611 0x2334219411d8212) (w 0xf644d24433880e 0xf5e1eb83d3063e 0xc7c30f8c13079d 0x24c06c871d0fd2))) (q (q (w 0x200c21243cf87ae 0x53a1ebc04d07be 0x217c622414f895e 0x123e23785ee8907) (w 0x25ac18a81410661 0x20120a0c54100fe 0xe3454643318336 0x1e3c1ec87c1162e)) (q (w 0x8f4293853b092b 0x283432c85e7124e 0xa3c245855109ee 0x171c1ec843101be) (w 0x148c29b8494892f 0x154427b849708ce 0x1256147848b0b8e 0x10ac164838d08d1)))) (q (q (q (w 0x10ae3c787c1151a 0x249c215830b0861 0x1e3c42b83750a9a 0xb9c218442b8f82) (w 0x10ac072c0df01ca 0x2d4c54642e786ea 0x10ae29b85cb0a0e 0xb9c29580e5124d)) (q (w 0x230c50684670856 0x19ec33886770bce 0xe1a072c375092a 0x14ac233853d0f1e) (w 0x230c1608a0d047a 0x171c33d86770bce 0x10b421a83d901be 0x9ba072c28f01ca))) (q (q (w 0x5340dc8b2f0662 0xb438542e78962 0x28e423381b28663 0x61609881848367) (w 0xdd60008763005e 0x48e00081230e61 0x2242215c0e91409 0xdd40de8c410246)) (q (w 0x12c40a6876b0b3e 0x2b540008731087a 0x48e00087310ec6 0x4821bac0011121) (w 0x9346208469958a 0x9740a6876b0ec6 0x12c421e8123165e 0x48e1ba80010e62))))))) (q (q (q (q (q (q (w 0x1a2c12ec3c504c9 0x148441c870b00b6 0xbfc400846706ea 0x22a4024843d0132) (w 0x53409181b90382 0x48e00087310962 0x1d940128c150d95 0x19b435a83170eea)) (q (w 0x89c11686ab01d2 0xc40ed86570012 0x1ba402e8ac5005e 0x4198868b0ed6) (w 0x48c3b684b102d6 0xcc60008731029a 0xebc0128a9f00c5 0x3a41d8831711d2))) (q (q (w 0x89c117822d0d56 0xb40ed86570012 0x1ec562802f0062 0x1d8c198888500ba) (w 0x48c37484b10ed6 0x43458731029a 0x2b7410580b6805f 0x1dac017805d965e)) (q (w 0xbe00081230e62 0x534031cac50e15 0x1ee00087310962 0x225c53987db0ec9) (w 0x28e412e864f05fe 0x1a2c3b7836908ce 0x23ac3368774816f 0xbfc13288970c9e)))) (q (q (q (w 0x12c40e080b7110a 0xda439881230eda 0x4345802f0ede 0x23a43b2402f80f6) (w 0x99430188e11606 0x2094019803705fe 0x59421c8885165e 0x1dbc100855d02ce)) (q (w 0x1a2c091876d0ec6 0x6f4454819502de 0x1cc4258814d005e 0x36c374407b8002) (w 0x404213862b1022 0x2de0008367077a 0x418b85130861 0xa401b80b70ece))) (q (q (w 0x8b4113868b0066 0x17435584f30ee6 0x1ec0f08a5f0ed6 0xbc0de88a9032a) (w 0x1cc409184b1029a 0xbc45481210002 0xbe00087310ec6 0x1a2c017804f0dd1)) (q (w 0x864581402f8002 0x2d0418b87650152 0x22a40b78033006e 0xb8c374805b0e92) (w 0x8b4113876d024a 0x9340a684030872 0x297c091820b165e 0x79c25881d903be))))) (q (q (q (q (w 0x18c01780010e62 0x4398814d0962 0x1d944cb8bf6805f 0xd6c5a086e9148a) (w 0x4465807301be 0x2ea014c029005e 0x29c32d84ad0cda 0xbc3748a4501d2)) (q (w 0x271401480010d16 0x1aac0d4816f0306 0x43b68169026a 0x46c3b24029805e) (w 0x198427887490a8a 0x18e01784cd0002 0x12b43b7836914e5 0xec41c784630eca))) (q (q (w 0x2a8c3b7407b8eda 0x2ac19382b913ae 0x1d2458486570126 0x4dc2668001017e) (w 0x2a6017804d026a 0x1d2440f87290cb5 0x1514285866505c6 0x1ec03180a90eca)) (q (w 0x217447085bf0c0a 0x13406d85990b3a 0x52c3b6868b01d2 0x13600086e9005e) (w 0x3741bb82a708fd 0xff440788350d96 0xb8c28d87490a9a 0x13c41ec86650752)))) (q (q (q (w 0xefc2a2838f0a16 0x4374876b0ec6 0x3741ad8ae880c7 0x2ac01380730d96) (w 0x38c3a48657005a 0x437484cd005e 0x1c2c02680630eca 0x5a43b68029148a)) (q (w 0x1aac017823502d6 0x7ea014c001026e 0x10bc3ba86cb050e 0x1363b58763101e) (w 0x13417882f30ba5 0x1d942a2838f0a16 0x1dac3b6817301c6 0x52c3298749099a))) (q (q (w 0x4385802f0dd2 0xbc5228029009b 0x291402640298002 0xa4129802f0002) (w 0x13608e867e8053 0x186c26385e71769 0x25c404e83c70912 0x6a031c27f07c6)) (q (w 0xa9450d407b8fb6 0x10b41d983a300f6 0x1ac4f4851880f7 0x1ec18188ed0036) (w 0x1ee35786b7085a 0x145204ec203165d 0x281435140a98702 0x10c430480df1022)))))) (q (q (q (q (q (w 0x18bc358801b14e2 0xbfc35786b70d72 0x19fc054838b0766 0xd6c1bc88ff06e6) (w 0x1ee35786b700f6 0xe2454540a98836 0xfc42168a9f06da 0x1ec35786b70a82)) (q (w 0x2a7c05785188157 0x1abc35b896b10ca 0x2a4055806b00f6 0xa5c165889e80f7) (w 0x37401c84308153 0x2ae35786b701be 0xd6c46b846711f1 0xe433f842d03aa))) (q (q (w 0x1fa44a186a1023a 0x1b0413f83870bbe 0x1ec35d86af0d6e 0x147435f86a30d56) (w 0x1ac205bc06b0156 0x15a439c86a71736 0x119c2448a071002 0x75435184bb0972)) (q (w 0x2ee355807b0d76 0xb14003823d15b9 0x2ec32c85e7076a 0x7541ad86b9087a) (w 0x101c158867f085a 0x1aec35786b7023a 0x2ac35186ab00f6 0x282463f8b4300fe)))) (q (q (q (w 0x177c3f4894280ff 0x1a8405dc27d070e 0x1afc05580b700fe 0x1ec35d86af0a3a) (w 0x1aa403586a30d56 0x374077804c80ff 0x1a8c35586af0d6e 0x12dc24586b8809b)) (q (w 0x178c56288c30382 0x9fc1c3814d0d4a 0x12c435d86ab0d5e 0x19b436040ab88ce) (w 0x1fc026807b0156 0x1fa05bc4b10d52 0x1ac205fc4b10cda 0x24d40ff831f0d1e))) (q (q (w 0x177c21c863d0d72 0x1b0413f83871002 0x1aac35780b7017e 0x1aec03f804d0d52) (w 0xc0c18540b780f6 0x1abc35b80ab110a 0x1aa403f804d00f6 0xfc400d40ab816e)) (q (w 0x2dc05586c1017f 0x1ff419e40ab80fe 0xed432c82810bbe 0xd6c546867f146e) (w 0xc8c35f80bf085a 0x13435786b70152 0x73435186a900fe 0x1aec35580ab0d4e))))) (q (q (q (q (w 0x2442ef407f80f6 0x1fc3608a130153 0x1aac05586a7039a 0x1aec02686a90d46) (w 0x239c35c404d80f6 0x35c2cc807f8ce6 0x1aec04386b88157 0x1b0435883d900f6)) (q (w 0xfcc06e80aa810f 0x1a8c03d86bb010e 0x1782043c6c107b2 0x1aec357838700fe) (w 0xfcc06e86c107b2 0x1afa03fc6ab00f6 0x286c189851d1202 0x25c350899d0802))) (q (q (w 0x1adc035807f0d62 0x1fe04386a30d5e 0x151c10784210d49 0xbfc18f805f000e) (w 0x25c35887db11d2 0x13435186a101ba 0xfcc00d40ab8126 0x21c03f80ab016f)) (q (w 0xa3c05b86a080ff 0xe436086ab00fe 0x1b0403f828f0d42 0x1fe35586af0d6e) (w 0xfc435b86af05c1 0x1fc1f8801b00fe 0x15a44c0889880ff 0x2a3408782a30232)))) (q (q (q (w 0x1abc35b820f0532 0x10b4026854300f6 0x15a2043c07f0862 0x2a3408782a3062a) (w 0x150c03d86af0d6e 0x43403f8431085a 0xcb428c40ab809a 0x150c03d86af0d6e)) (q (w 0x134043806b00fe 0x21e05582f705e6 0x1adc08e80e50d41 0x1aac03d86bb0d5e) (w 0x10b41ad80870d82 0x1ac2055c6b900fe 0x256418f83271632 0x19fc08781d5009e))) (q (q (w 0x1aec35c848b0156 0x13435186ab00f6 0x10b41ad84310d82 0x8ea055c07f010e) (w 0xb14003823d029a 0x23ac32c85e7076a 0x116400340b783aa 0xa3c352870d039a)) (q (w 0x19fc08e80690d42 0x1afc35c848b016e 0x37c055806b0a3a 0x1adc216843106b6) (w 0x13435186ab0d5e 0x21c360807b0d76 0x230c5eb404d80fe 0xb0c15f85e30aa2))))))))) (q (q (q (q (q (q (q (q (w 0x5dc127837e80f7 0x4026407f868a 0xf6c1ee8886810f 0x2de33586b28157) (w 0x2fe1fd83f70ba5 0x1aca071ca0300d5 0x13c34e40e5810e 0x100447f84348203)) (q (w 0x46e2a3806a8233 0x1aa091c66d00d5 0xb4454413589de 0x18140d941678cba) (w 0xda406d859d1186 0x5343e082150fa2 0x1a7407781c10092 0x6a401786fd00b6))) (q (q (w 0x89c53f825682d3 0x5a41368275165e 0x195c454814d0372 0x12c432e81670002) (w 0x10da0b3c78f007a 0x1bfa0b4c0fb09e6 0x3ac33f416b83e2 0x3bc35141778d06)) (q (w 0x97a0bbc17701fe 0x9820c1c0a504fe 0x2144502419584fe 0x2adc37e41b386ce) (w 0x7861c7806a83bf 0x10f20fdc54500d5 0x14fc035420b899a 0x866282806a842b)))) (q (q (q (w 0x152a117c38b00d5 0x83c0354235899a 0x93e283806a841f 0x240212bc8e900d5) (w 0x267c035425f899a 0xa064a2806a84eb 0x1aa143c98d00d5 0x1dfc03542979292)) (q (w 0xa9626689fa8547 0x1aa15cc4cd1435 0x1c6403542bf9356 0xb8626689e88597) (w 0x1aa185c7db00d5 0x26c03543138b72 0xc56266839e8137 0x1aa18bc81300d5))) (q (q (w 0x1f9c03543238aca 0xcf6329806a8663 0x1d021b6ca7900d5 0x2d040354373899a) (w 0xdfe5df806a86eb 0x2ce21c0caab00d5 0xa64035438b899a 0xcde26683368533)) (q (w 0x1aa1c7c4cd0b3d 0xe34035401b8036 0xe7e347806a871b 0x1aa12ac25500d5) (w 0x174c03541ed83da 0x54626681508753 0x1aa1dec4cd1799 0x133404743c58cae))))) (q (q (q (q (w 0xf1e44f806a811f 0x1aa1edc4f300d5 0x8e403543e38942 0xd2e1a5806a8473) (w 0x1aa171c2e300d5 0x133415e43f3911e 0xb4e169806a857b 0x1aa106c20d00d5)) (q (w 0x143403542cd859a 0x15e02b806a87ef 0x502188c31100d5 0x133401c4141899a) (w 0x17602e806a8073 0x1fa014c02900d5 0x2fc035407f899a 0x1ae0b4806a817f))) (q (q (w 0x1d620b4c7e30699 0x5cc05a40818102 0x2d63a7879d0f36 0xcca1a6c32708b5) (w 0xcc5f5433383c2 0x100622b82b887f7 0x5343b280b5000d 0x85205ac1430002)) (q (w 0x12da203c54116da 0x1a42133c4b904ce 0x3fc3ca86d115c2 0x1e6406f830501ee) (w 0x3de35887650ef2 0x1de42b784690371 0x5040d38a1681ff 0x119c07f81c103b2)))) (q (q (q (w 0x93463980f708be 0x1d9411e838f080e 0x82c2a1879d0002 0x3fe2a0856f042a) (w 0x1c0b984050ddd 0x1e743a7879b01fe 0x3dc2a1823d0eca 0x1a07fc5410002)) (q (w 0x2d40a687fd0796 0x150c11e80f701fe 0x150400087650f3a 0x143c200853c81ff) (w 0x1b4424489ad0ada 0x9dc13d827d04ce 0x3dc40a8b81137e 0x193c0e689cd0d62))) (q (q (w 0x5343fe80070bbe 0x854105856f016a 0x1e743bc87110f32 0x101c29085430e9e) (w 0x3fc2a080010eca 0x2d40c58ba2816b 0x8542a1840701fe 0x2d9408180b6816b)) (q (w 0xcfc54540b794be 0x22ba07bc39f03c2 0x19cc2a840ff847a 0x10ea0a0c5e10207) (w 0x4f4106836d0336 0x75c2b641d9893e 0x56c10d85d883af 0x20545c083c30326)))))) (q (q (q (q (q (w 0x18ac2f3836512fa 0x83656d86251186 0xc1614988ef0ee9 0x1134223851d0661) (w 0xf2e2e587c0867f 0x75c3e2433f867e 0xbd413b827f04fa 0x320ebc44b089a)) (q (w 0x7040e584cb06f2 0x112409e8139027e 0x360e687b90896 0x75c05288db0f69) (w 0x1474198875500b2 0x1e6422684470f82 0x200400385cb001a 0x295c52f8449088e))) (q (q (w 0x3609f813d0272 0xc8a0bcc18d02f1 0x111c006844d0a3a 0x1f02006c5cb0f82) (w 0x112417d851d04be 0x1134223833103af 0x2bb40f3837c84bf 0xbe417a84af0986)) (q (w 0xbd6006844b0892 0x5cc5c989c90da9 0x1ed41ef8ad1064e 0x75c0fd8799018e) (w 0x297c13f800d0f4e 0x4fc09e81390e5a 0x177c0678a12818f 0xfcc1018aa90b9e)))) (q (q (q (w 0x4e452f827f001a 0x75c003813d027e 0x1bc03680c70f6a 0x2bb41ad81c103ee) (w 0xad422584490986 0x4e4396825f0eaa 0xbd4003813f027a 0x262c3e0406d895a)) (q (w 0x11ca037c44d0a3a 0xa5c44482b307fa 0x9640378215018f 0x112c09e844d027e) (w 0x2a8c3aa406f80da 0x31a036c06d00de 0x112c09e844d027e 0xf6454a406f842a))) (q (q (w 0x1bc28e83ca818f 0x1124223880080df 0x1c067850083af 0x1bc39687b503ae) (w 0x4fc09c8a5f0eaa 0x1ee400687a7027a 0x36000833f00da 0x1d22036c1c11165)) (q (w 0x1092037c3050526 0x26ca067c6931816 0x3408e4139801a 0x4f600682fc823b) (w 0x203a09fc00d10c9 0x3447f41d7801a 0x26006800883ef 0xcb2101c00d05c1))))) (q (q (q (q (w 0x34217425f801a 0xa5e00689ac8527 0x2c42159c00d1519 0x345fd42b5801a) (w 0xbd600685e885c3 0xea20afc00d02bd 0x3447642f9801a 0xbf6006899c85f7)) (q (w 0x212182c00d06e1 0x3414d4085801a 0xc8e0068c408537 0xd2a196c00d15dd) (w 0x3402b4331801a 0xcfe006843680af 0x2fa1a5c00d0865 0x3401c40bf801a))) (q (q (w 0x176006805c8073 0x462035c00d00d5 0x24ac160400d801a 0x1d844ad8b808233) (w 0x5cc3a585430cde 0x1e44049848702de 0x22042ef893501b2 0x16f42e087fd11c2)) (q (w 0x20fa1b8c2dd05b2 0x150c337876112b6 0xea628e878c86fb 0x1d2c1be80931849) (w 0xdc40d6816f103e 0x24d42d0864486e3 0xb7416c83710f22 0xb6c16c839686e3)))) (q (q (q (w 0xb6c16c826886fb 0xd9407e89a284d3 0xff43bd86cd0fca 0xb6416b83d907e2) (w 0xb6e10a887c81fb 0xc0c2ee82fb0a15 0x7ec16a81e10616 0xf2e1fa825e872f)) (q (w 0x1e4407e850b0bb9 0x43b08781126a 0x1f9430188e103f6 0xb5c16c83970ef6) (w 0x3f60f082dd0f0a 0x1641f9c9c30e65 0xb4078868d0e42 0x3f416c82d70126))) (q (q (w 0x43b086eb01e6 0xfca1fac3970ef6 0xc40d9868d00be 0x1bac07983f504ae) (w 0x43b082d905ae 0xdd407e83970ef6 0x3f41ec850a81fb 0x3f62ee81e103f6)) (q (w 0x41413483df12fd 0x8e423d835b0ef6 0x25ec3c8833f00d6 0x11bc1ed82bf078e) (w 0x3f43bb800105aa 0xb5c1a94105895a 0xdf437541b385b2 0x6cc11cc6031136))))))) (q (q (q (q (q (q (w 0x3f43bb82810e96 0x1baa0d9c35b095a 0x1ddc1ef852501e6 0x43b0827f01fa) (w 0x37c03186cc84d3 0x10b421a82eb05fa 0x11e43c882690ef6 0xb5416c84110e96)) (q (w 0x3f43bb80010ec2 0x6cc082878d095a 0x16c01e88a880c7 0x68402f868d0e66) (w 0x1774375827701d6 0xb6416b82e30d5a 0x1e14000876105aa 0x5bc0ca406380c6))) (q (q (w 0x1d8416d88a90f22 0x186c2c380a50002 0x185c30283a10e66 0x1d2c07e877706fa) (w 0x1bac16c82d700c6 0x12411c8358820b 0x1ddc031874b020a 0x18e16c82d701fa)) (q (w 0x1bac07981cd06e1 0x3ce3bd80010ec2 0x12240a18bc50c31 0x23843c281ab089e) (w 0x180c079878d10f6 0xe8402c851d0c12 0xb6416b87810416 0x12ea079c6eb00c6)))) (q (q (q (w 0x238432784870b5e 0x1f941b28603112e 0x14743c6844f0f0a 0x1dec16e82d905ae) (w 0x200423384b1029a 0x3cc39980630416 0xb1420e80da81e7 0x1e0207ec5e71022)) (q (w 0xb5c02f40f381e6 0xf2202fc6eb05b2 0x18c16a84310072 0x17c082c0f301be) (w 0xea4031405f8e66 0x6f4034868c832b 0x8f450b81c103aa 0x62c1ad80df1746))) (q (q (w 0x4fc3c2842d0862 0x2004314844f08ce 0x43b082d50416 0x12c40a680f300c6) (w 0x4141c3406980be 0x1e1449a86450bce 0xb643c0820b089e 0x43b082dd05aa)) (q (w 0x37e02f814d00c6 0x1d84034879104fe 0x1a63a581950002 0x70401c841514b5) (w 0x1e1436680b90576 0x11bc1478009158a 0x1774504818b0eee 0x1e4451e878101be))))) (q (q (q (q (w 0xab443e86eb0b5a 0x1d8416a814d0962 0x17c07980630002 0x46a02fc069032a) (w 0xacc21640638416 0x2e600d845080d3 0x37e4a5819b03f1 0x4f2079c7f901b1)) (q (w 0xe2415941058712 0x65608e8176827f 0x1ba203ac0750d45 0x5dc355868b01d2) (w 0x1bb419286ae81d3 0x66e08e869e82ef 0xb0c160815700f9 0x1f1a03ec5e70b0e))) (q (q (w 0x17c2be41a194e6 0x6ce02f82e88357 0x221a0fcc05f0be5 0x17c2fa423980be) (w 0xaee02f85a684d3 0x264216ac05f0ae5 0x17c01042d780be 0xb6602f8b9c8043)) (q (w 0x27a16ec05f1741 0x17c24c409f80be 0xc6602f831885d3 0xaba192c05f081d) (w 0x17c0c842af80be 0x17e02f80aa8323 0xb8c5fb827713e9 0x8fc12381ce8157)))) (q (q (q (w 0x20fc05581570386 0x1be4128827701d6 0x4c17180070d76 0x1c7c3db80010ede) (w 0x55e256848e8027 0xcc2006c00d0861 0x72c06041cf842a 0x30600386e90d06)) (q (w 0x1ba437f82330d85 0x7ec0f083d28467 0xd4e129872c8663 0x1dd41acc0eb0d81) (w 0xf417343718002 0xf6107811b0f26 0x1bfc01e80ab000d 0xc5c11e80010eea))) (q (q (w 0x1ca4023403d8ebe 0x35c3f485df0586 0x4ec14f8be30126 0x43ba820f0236) (w 0xa02023c277000e 0x52c39682310702 0xd4a055c20f067a 0x11c055803d0456)) (q (w 0x2cba023c2e304b2 0x27da055c047041e 0x9bc1e282770126 0x934129872d02f6) (w 0x964055823d007a 0x43ba820f0236 0x1bfa01ec6ff008e 0x18e201ec03d06e2)))))) (q (q (q (q (q (w 0x332023c46d03f2 0xf4000877506b2 0x79c1d240ab8dfe 0x2ac00341f9829a) (w 0x2ae01e837903f2 0x1a7c24880ef0759 0x43ba87cd0156 0x1bfc01e89bb0f46)) (q (w 0x3be55480068157 0x4820fcc8f70ed9 0x14743c7412196a6 0x8c61b283ce8457) (w 0x2072140c48b0c4d 0xe7a1a9c3df10a2 0xff403c435987b2 0xc3c108437190e6))) (q (q (w 0xb0c1628adb0436 0x35a1bcc5df0c3e 0x124079437d8fd2 0x2e8c191823d1152) (w 0x23e0a6808f0382 0xffa1c0c20b1439 0xba44ae41f383e6 0x7460e981d108da)) (q (w 0x12ec25c819306f1 0xc2ef81d10586 0x18dc06c83010fd2 0xaec1ef83c10bee) (w 0x29cc07c84250472 0x18ac32c835706aa 0xeec1db85a10c12 0xba425c400386ca)))) (q (q (q (w 0x3e6304865914e2 0xb1411f87f30521 0x3e42f388110586 0x12ec2cb80d681f3) (w 0x4a40d5846d0142 0x18dc18080f9024e 0xc6415d85f70bb6 0xf7c1f083dd00be)) (q (w 0x14c1b283bb076e 0xca2050c00300aa 0x166a07cc42510b2 0x1a041c0890106) (w 0xeec174408995ba 0x2b6c212897d076e 0x1642d0862b0cb2 0x7941ab412786ca))) (q (q (w 0x2943a440e181c2 0x147407641298eca 0x6ae00d84308327 0x1a4a0e8c32f05e9) (w 0xda43a241d39816 0x45e08b87508473 0x3a606e811d01d1 0x6f40df81650645)) (q (w 0x6fe45080bc837b 0x4142817701d1 0x5de0ac820681d3 0x234039802d01a1) (w 0x7841e7408d803a 0x81e17982f881a3 0x5ec003405780ae 0x2c6058815e82f7))))) (q (q (q (q (w 0x11441e3847503ad 0xba613d82c28523 0x65a17ac847070d 0x120400343238382) (w 0xe5e23383c28653 0x2b3a1d2c7fb0f29 0xdf42ef438f871e 0x1b4c3d5827d070e)) (q (w 0x1240a7810086fb 0xc9c17f87208753 0xea410587cb0132 0xf0e05283c1829a) (w 0x1f2c46e834d1325 0x2384003875d014a 0x2f642cc885d1136 0x1d741e1834d800e))) (q (q (w 0xf0e28e87a101da 0x6e21e3c215175d 0x79c0c2cac5030a 0x5343ab821d0d12) (w 0xe9405289bb0e9a 0x1240a7421d895a 0x3c43ab8689193e 0x1d443af814d07be)) (q (w 0x3cc0e0818481e3 0x74c5ab43c9847a 0x124027814f0d2e 0xbc02e88b10792) (w 0xf1c10e80f1029a 0x3c61e184ad0352 0x26ea0a7c3c308f1 0x74e1d280a5048a)))) (q (q (q (w 0x8763a88c090ead 0x1db43e58c350731 0x33410e82b70f52 0x74c06c85991136) (w 0x3c40038059029e 0x36a078c0e90786 0xb5c4fb414f80aa 0x21144b082dd029e)) (q (w 0xb042ef85e50fd2 0x1e5c388805d047a 0x1e8c3a7827f0f42 0x2024054824083a7) (w 0x70c03e862b12c2 0x1e6c0b988d5038e 0xf9c0e9800700b2 0x1e8c13f852507ca))) (q (q (w 0x1e843a7879708f2 0x3c43ca852f0eca 0x14741e040a98786 0x2554052851d069a) (w 0x20fc274865c81e3 0x74e256814d0752 0x1b2078c0e901e1 0x23d43448197009e)) (q (w 0x5343a4874d023a 0x1b22036c4ad047a 0x17411e806d04d6 0x1a22036c7570e92) (w 0x1b2408e80d3102e 0x1b40038059182a 0x1d243ab84790ebe 0x1b605480f10e9a)))))))) (q (q (q (q (q (q (w 0x174055823d0771 0x2ae23c81a9005e 0x3341c18247010d 0xadc3b687cb08f2) (w 0x1b4055800700b2 0x172036c0a901e2 0x21e256814d033a 0x1ac2036c0e900d9)) (q (w 0x1a42055c76501d6 0x32408e86b10856 0x8f451085df0fd2 0x11e43d180ab00ba) (w 0x2a43d0851d0ef2 0x33603687650e9e 0x5b4600811d0d21 0x334003805902e6))) (q (q (w 0x1de423c87a304fe 0x1e6c05587650e9e 0x1b405487a10a3a 0x60c11e809c80db) (w 0x1fcc2cc885d0772 0x2b140908a62813b 0x2a60f384ad029a 0x27da055c09d000d)) (q (w 0xe3a066c1fd00de 0x6341bc40eb8416 0x230c2df84bb035a 0x1c9c1b281cd03d2) (w 0x147462a859d0fd2 0x3ac003805917b2 0xd940e6874481d7 0x16428e8c550f96)))) (q (q (q (w 0x2d9c07584b1000e 0x3ae036895516da 0x842078c1090695 0x9e44618ba70612) (w 0xb1c2ce80f304f6 0x20740ea8369136e 0x1c9c05281010d3a 0x177c3f480c882db)) (q (w 0x1e3c36e827d070e 0x1e3c3e8816d023a 0x3ac03689550a3a 0x3261a380e916da) (w 0x1c04e82db0fa5 0x1d643ce87c7056e 0x18aa075c0c900da 0x34c12580fd81fa))) (q (q (w 0x85c00384b1029a 0x5b63ae875106ca 0x60e1b283790975 0x9e40c1860f0be1) (w 0x230c2ef838704f6 0x1ebc3f9859d0fd2 0x65e3df87270f1e 0x2d4c258814d0309)) (q (w 0x85c29880070382 0x6163f987e906ca 0x21f400382b70f51 0xe1c13f87b1042a) (w 0x1fa42ef81850efa 0x5b60b681970fe6 0x29b412380fd15b5 0x53425887a10d62))))) (q (q (q (q (w 0x1e540f28217000e 0x324036816d0f42 0x474066406d81d6 0xb6c06981f50d12) (w 0x324036874d01d6 0x73406988b2819b 0x3ac066800718be 0x27540cd806e819b)) (q (w 0xb6c45881bb070e 0x3ac258814d013a 0x33405280c900da 0x1f2c12386b881a7) (w 0x34c00382b7102a 0x32407587e90bbe 0x33606687f3019a 0x122c56281c100f5))) (q (q (w 0xb6c3d1871304fe 0x1e843a784b1029a 0x3c434840d38f36 0x7f429587a31472) (w 0x15ec202865904fe 0x1640b985a111aa 0x1e6c0698007039a 0x3343bc874f0f42)) (q (w 0x1b6064806d01d6 0x3362208443096d 0x1d9401782b70ed9 0x3a403680c90e92) (w 0xd741f3842480db 0x34e18c82ae8193 0x3ae064823f0afe 0x193c0c140f18492)))) (q (q (q (w 0x75a07ec5df05d2 0xc6a0b6c20b143a 0x25426881d311ba 0x14743ec86dd00ca) (w 0x25540b6806f00cb 0x105a0b6c3d900da 0xbbc17680790a82 0x311404c83f880f3)) (q (w 0x1b7418180950322 0x14743df87270f5e 0x75c09987d88307 0x1ebc3e586dd06ca) (w 0x255428e8c550306 0x1e41ec820b02da 0xe643c9407980da 0x4ce3a6878f0efa))) (q (q (w 0x14040b6c099000d 0x1ebc3e587d90606 0x2554105851d18aa 0xff409982930702) (w 0x64c1ec806d00f2 0x4ce1c4806c80f3 0xdec0998a1d0279 0x1b42a08371066e)) (q (w 0x320c3d741338416 0x4cc037851d00ca 0x412032c07912aa 0xdc419b837b143a) (w 0x32a099c20b0a82 0x1c0404c81e700b6 0x74408240cb8076 0x19ea0c1c0ad07a6)))))) (q (q (q (q (q (w 0x131c24485551662 0x237402c88d50382 0x220c32e80cb000e 0x12b4212835b06ce) (w 0x4cc28e87d904fe 0x2b7407740cb8416 0x154c11e81c109a2 0x161c3398a211426)) (q (w 0x32c31586210bce 0x14743ec827f0f96 0x60c32e40cb8266 0x187c0758a2081df) (w 0xd5444b81858bbe 0x1afc00e807306b6 0x5d4018802b063e 0x1ffa015c7270f7e))) (q (q (w 0xd8435f83191006 0x84c096857f05b2 0x4f418280430012 0x19740158389079a) (w 0x7040e381c301de 0x16460088d51106 0xf9c0e9800711ba 0x1ebc3ec827f0196)) (q (w 0x4cc28e87bf0e4e 0x264aa820b0e02 0xae45480371179 0x1b403c800900c9) (w 0x261058a1d0456 0xdc419b81051515 0x2ec3ae40438a82 0x1e6258838e80cb)))) (q (q (q (w 0x73407e87fd0359 0x1ebc3e888dd00b2 0x2ee00387270eba 0x2410580790a3a) (w 0xfa40c889428013 0x3a400440cb812a 0xd9c1e74009868e 0x108a077c69d0202)) (q (w 0xb642a981b3073a 0x18ac33d85a90bda 0xd841ae81c300fa 0x237402c83cf11aa) (w 0x9fc07780a9000e 0x7ec0f084790fb2 0x243d7875d0f7e 0x2ea03ec0ed00da))) (q (q (w 0x24036807d07c6 0xfa4292407d81da 0x11e4364875f00de 0x2ee3a8807d0012) (w 0x108c45481890c55 0xf641ba803118f2 0x215412b83310666 0x2405d81fb077e)) (q (w 0x22f205dc75100da 0x12c40a688a906ea 0xf3c0248c5f000e 0xd94076c1fb03c2) (w 0x243a880bb0eb2 0xd0c54540bb80da 0x14b421183d9073e 0x7042ef861f0582))))) (q (w 0xf3c41f87e906b6 0x2ebc003805917ee 0x12b403e847900de 0x1b400481fb03c2) (w 0xfb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(1,163354313495972072638259193439534830526478),(2,4427691501835755520039),(3,1425454),(4,9150593972442068049951),(6,1085491218274844829),(7,11143157505202449629224),(8,67707889516584073119268896),(9,131953945624688),(10,82209907429036953385967623),(13,14832844914),(16,2312459633631955943478551856406562),(17,100957481266341228285886534),(18,544759510679549845812714528907),(20,96768365576256),(21,8781564512076429574286),(23,524334),(26,1126024716178120914),(28,1013431425213636723),(30,138551015473266),(31,16711639219),(32,1135030266030170142),(33,626472622171540081963760566387),(34,626473225306158197038409457805),(35,36271648855100501573304360),(37,24294154275),(38,15101067288),(40,12322934006825852723217),(43,75567051190866811582693490),(46,132503500611698),(47,14315123814493904920648),(48,8855419042361449373723),(49,16846184635),(50,5030517958660335332286020263862301),(52,1013430876666085521),(53,1121528812326420594),(54,1117012567241736223),(55,1135012671697158205),(56,6494010606653822582924),(58,12987624843750588809246),(59,136905372598448),(60,9150666048727804141683),(61,309521583996838996413585424416),(62,41210956484702045014673465803943444511),(63,75264487721597472930398323),(64,8855301948774091194429),(65,86743453062096001437999123),(66,986391134141218973),(67,74962293011543931684774002),(68,12349472814),(70,2453370565849502339234351908438441602134933643),(71,3772973898194777832075985170980890),(72,227052305514527),(76,15168225455),(77,1139547610090528882),(78,52895116704021757959602207),(79,14351832620417824284678),(80,1338198536159003224004984818300341417937199129),(81,2535585955985303143781221217329166),(83,1771099123350495289358),(84,16174669969),(85,37782289463144991307333663),(87,139104932995285),(88,1139531114798710923),(89,9224362949183414943900),(90,139105067204698),(91,8265006135117924859937),(92,139104932806770),(93,614085966415834465156928372767),(94,1504246260704862239),(95,121510732996722),(96,91280983768394005024587790),(97,71935698462054451558178876),(98,11142914389993918423082),(99,1585388572453380128),(100,1585335794821341216),(101,2535548817783165347163797824200733),(102,202317723639856),(103,871585958248666644077842006032),(104,619036212537608580349122830350),(105,1010265462141132823406598946841),(106,32342123342418310018056206),(110,12886179873),(111,39881059109979086861708983563801731212),(112,12323506025001826959374),(113,124259512238194),(114,786456),(115,3579078221848289452046),(116,33),(117,479138343840596636246881671159805177495577),(118,542273956463903182616430641183),(120,32155801483845605906637762598541033592600668684320),(121,19647110820264355939172366),(122,19647258443769735723343901),(123,1126020867820232818),(124,156546506101200544669018357662805964046342),(125,136905372598445),(126,8356649896469650071162231751720992),(127,13577925096685221388336),(129,1878069771875745852),(130,986404330562715842),(131,41875550200192757538778503187186057232),(133,594277110627318278956679159834),(134,139103321940141),(136,11142698173774585741350),(139,1008911882129981473),(140,8296297847301297351307029624668192),(141,16845856882),(142,123708078530705),(143,13020487818),(144,1400970),(145,16980492402),(146,1859722),(147,20605326109424015846681611465973293081),(148,8043645209524696244251),(149,13355929156955920621615),(151,9150666055327558418570),(152,13020536970),(154,1126034062429274226),(156,1013424278791012509),(158,116561924391106),(159,8302021237500196438161),(160,1445724207648178236),(162,23757471843),(164,1080992018707652811),(167,157232310509575),(168,1135044011469987955),(171,1135044011469701291),(172,123151745146895),(175,1139513521337483403),(176,60486364449180741304786930597185806368),(177,8892168412026620747834),(179,136351992635512),(180,91280983714334314741415950),(181,138554572120094),(182,15168225326),(184,42041906573280111658934322054656548896),(187,67707889111224918995107866),(188,10994750418568285085706),(189,102815948431406),(190,227051298873361),(193,75565981279705038199169163),(194,560806111901621867478165363919724386451481),(196,238055944618015),(197,16711590054),(199,86446239720617418101612558),(200,47688082829932397421023843468236267546),(202,1013416579322880033),(207,911196411547415071453704880175),(208,12323505966727308115982),(210,72543814300109756178890782),(211,131956428898385),(213,123709689167986),(219,6125535305539773151177804836323362),(221,138553095848011),(222,8781483443984602022030),(223,1292577078218448927),(231,626472924107878601790399668338),(233,614091103723081291249523884063),(235,1139532216458084546),(236,626472924403076050413944152178),(238,119857236893723),(239,136345952133150),(240,14698569842),(241,1957934),(242,1080983763846643793),(245,34155991687204313848209440),(246,106665245892722),(247,136905238184103),(248,131949784834078),(249,132505111175313),(251,1085491219483205826),(252,864793387331870763),(253,16846119026),(254,981886983817388059),(255,13356005721448725102683),(257,1135044011470069875),(259,120410215096434),(260,594269252609198019654694723610),(261,1859699),(262,168798831366707087146093347214982329401372),(263,12550824050),(267,36574175444396339576037408),(268,139104933027954),(271,86446461225628507155324960),(272,1139540462862303419),(273,131947905556510),(274,34156139337718097458356256),(275,12685058214),(276,13356424596345640575006),(279,14295916658),(280,619036216079455509441243504654),(281,792357794553531445545344958494),(282,1135045109437907059),(284,279806791001743793642212040718),(285,136901748523174),(295,136905641074802),(296,131948911910927),(298,103366643507314),(301,132503030833198),(302,4169432573505733533710),(303,626473226929687867000272519362),(306,1504264402646474766),(307,7464223873909382364845528995692578),(308,1837523629186318408),(312,9224218816401005461676),(314,76171551124775459412918386),(320,37783101309060161311834144),(322,15033958433),(323,1139547610761887858),(325,202862043062289),(328,1139547609620824178),(329,995415927595483293),(330,282282671080314553641247957006),(331,1139532215182966941),(332,139102516559986),(333,71938059978600197192482973),(337,123709756645490),(338,76473782579684614801621107),(339,1080969470195408960),(340,343045835697089763404560875736398035132430),(341,1080966171660525626),(342,16980074671),(343,123323420671525002857349152),(345,1013426478418247825),(346,102816351092904),(347,34458333872108710161285151),(348,119860996128883),(349,1769969634775760968),(350,134704805863539),(351,136905372639346),(355,4169256927621567168529),(356,136343804387358),(357,1126024165952209010),(358,846779545961201778),(359,130875075275209289555501070),(360,202865264607246),(361,123709890117662),(362,1751918947952836614),(363,15089702383366206349318),(365,16979976306),(368,98967590625448),(369,12617998450),(371,9224394456786472919210),(373,138554640179401),(378,13024275076493422854176),(380,120410751991922),(381,1013431426891710658),(382,1013431425616593053),(384,179225227747334),(386,1085484072456175761),(389,14698463346),(390,1139531116543754394),(392,136905372336242),(393,16711590002),(394,1135044010866090099),(395,9298276030114566709362),(396,15052993577442018426905),(398,50780788080055678760214577),(400,136905372573872),(401,8781487944835248996401),(402,1837530777085706321),(404,623994322433341962812083626016),(405,13356577748419785482270),(406,98967590600871),(408,120960977158258),(412,309514329630138468605683433504),(414,102816686588018),(415,1121528810447405224),(416,1135039062525976672),(419,136352327688256),(423,990912328303599755),(425,309514329630138465305336471566),(428,120410080165981),(438,1139547610761625714),(440,1139548159376646330),(441,626472622134502461034737270899),(443,132504641470609),(445,1139531666702352588),(446,39881383613666581053049321757125894170),(447,1139547609687883890),(451,11806789967628592447520),(453,837770697506103411),(454,120960977641586),(456,1139547611097563361),(457,16712081603),(458,13577312604387119996975),(459,576914214040456032428866527264),(463,120960977551474),(464,1504242962169978911),(466,8265123232001669980187),(467,16643940382),(469,27506087995559712257204238),(470,68006025366399825278615566),(474,1950084479322415121),(478,127556637737075),(482,102815746965618),(485,5132068675008003001967580922052802),(487,619036216079383442501356740622),(491,309514329630138458708266704913),(493,136905372377202),(497,14698274930),(501,1080969475833340048),(507,16175030386),(508,11677196303),(509,8117414163180929843339),(513,9150666055327558344870),(514,34154552733070276901994527),(516,12987070839973862924320),(517,9335178538109181067445),(518,34155733468816078933450784),(520,16174768242),(521,9335133469124001595504),(522,131956160462929),(527,111225787599529898595065903),(532,13577938677304702402590),(543,837748702038335546),(546,86446239360276122604666911),(551,136905372745894),(553,18136064199188913963900942),(558,864770300876505137),(565,9298023790046486437952),(566,1621361843598065704),(572,16980516978),(574,1121528814340014249),(577,11621714496409299034126),(585,139104932921525),(594,138554573168812),(595,1080959577744744497),(626,130857052037286),(640,309519165923789298674753200160),(645,1126020867820241035),(655,26106331250),(658,37783396411922745173442592),(665,11843593371688433352735),(686,130857051758761),(688,34154552733070276633559054),(693,13577312604388730609711),(701,14508844018487257410519054),(703,15089887040847405711394),(712,39548995546995263852230228404205830286),(720,238046415151118),(721,14647165183078376472610),(725,26307657842),(726,15973703867),(730,3350823),(731,11031603344631304355874),(735,3481903),(743,3383611),(744,309519165923712734181814820878),(755,3547457),(757,1139544860909068461),(763,3187015),(765,32340942606690650935255054),(767,3219787),(770,3481935),(771,1080980472493310064),(775,123616834470152191827386402),(782,1130526),(790,3219811),(792,11409670190),(798,3383659),(806,16107257968),(810,10470113308),(813,1080969473349263407),(815,1130602),(825,3416445),(826,11806208973589243494429),(830,94905289007684416478355482),(899,12483379258),(901,12886032448),(902,34156139261156903793066016),(907,15033516128),(910,2951812335760220307470),(916,2048241),(927,2048046),(1012,3383583),(1022,3383599),(1023,12986944725439260139551),(1024,15571108015),(1025,194065950040078),(1027,16980492475),(1032,3547423),(1034,11806425149669892284448),(1036,2482463),(1039,11142315338119512449038),(1042,13020586122),(1049,19647258443765338347929626),(1050,8154325639884241059904),(1053,16980492507),(1054,176473763995662),(1055,2398346971950310744078),(1057,139104932528309),(1058,3514721),(1070,3416379),(1073,16912564348),(1085,3547439),(1086,2048175),(1087,13355929156955450859567),(1088,3514655),(1089,136349106462736),(1098,19647258394225192422604814),(1099,3383631),(1102,1135044010932404336),(1108,11745443982),(1113,2398328957551801262094),(1117,1771099121151472033806),(1118,8781487944834846146698),(1121,3481969),(1123,11806208971939372072977),(1130,19647258394225192691040270),(1134,1116994973847191595),(1136,3416427),(1139,14020088508102268911676),(1145,7084401006900703273116),(1149,16711614569),(1154,1135043461982617789),(1157,1139548160517701693),(1162,16712106153),(1167,194066956681247),(1173,123617277192009961460531234),(1177,3579082725447983947802),(1178,13356005721448725102666),(1183,3579064711049474465818),(1195,184170345390094),(1203,136904768766150),(1211,4169450606599229489222),(1212,1008926170479853643),(1213,16712081577),(1214,13577312604388260847663),(1221,16712106225),(1225,94904624852840169098043423),(1243,2951794321361710825489),(1245,9298140900131283918875),(1254,136905171419337),(1256,2951812335760220307473),(1270,136904768766153),(1271,16711958729),(1280,34155991687194967395319822),(1282,157232310509585),(1284,2039977),(1286,13577366650333239771216),(1291,34155991687204313848217632),(1292,66498742345067554189582476),(1294,16175087817),(1297,16980517083),(1302,8855274904080005603375),(1307,9664061455),(1308,1657386792259026961),(1312,1080966175620202523),(1314,105557411618831),(1323,98967590600734),(1325,37783101309053013345042446),(1327,864790096045736000),(1328,708174246064032542235635736590),(1336,1504261105521393734),(1337,1504261105521393678),(1348,96216999387166),(1351,1085466478122491934),(1354,1585329197751697440),(1356,1085466478122246174),(1361,16980517051),(1362,9335174027362191507637),(1368,76473561164692741804105885),(1378,1071953480082833547),(1382,1085491219280551951),(1383,1117024664151253160),(1395,8781717634463827353766),(1397,1139531666702287002),(1410,1071953480082833552),(1411,139104395681967),(1420,990912328102273181),(1424,10403045406),(1432,238047421792287),(1449,195),(1458,1008905284121591904),(1472,11806425149670160719904),(1473,1621361843598065703),(1474,216198623187435551),(1489,837770697841623155),(1495,16779190447),(1497,2213875024314985824270),(1500,37782510941179011878092831),(1516,10551947470166701637663),(1519,4169401058203879604255),(1522,1734183115005916078094),(1524,1771099121151472033809),(1526,136905372442797),(1529,1585320401054203921),(1530,16712081592),(1531,157233317150751),(1535,9335061411529963667552),(1536,2398346971401226027025),(1537,34156139337732941200875552),(1546,37782879876034095910985742),(1556,851283145185796126),(1561,1080962878159519856),(1566,1139547611097333965),(1567,3948040130967558660110),(1570,10551803340134145040398),(1578,136355548913776),(1580,1080966172666880043),(1583,102258474082319),(1593,981883686357368922),(1599,16980582581),(1602,9298239962829606887517),(1610,12987624852547017867296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9d2077c1fb175d 0x7ec1c6850b024a 0x78423c80bf0203 0x24036807d025b) (w 0x564241867c80fb 0x1b4c04a8baf000e 0x5d60a18be48267 0x5cc238830308c6)) (q (w 0x404003829302b2 0x11e43d8813301de 0x78403e87a90efa 0x2ec004806d03f6) (w 0x2a4003407d895a 0x31141ec81908153 0x1edc36c8a410166 0x1641e783650e3e))) (q (q (w 0x209409280e28167 0x7840fd83fd0a16 0x7ec1b881e10166 0x2ce03683e3000e) (w 0x4041ec891f1929 0x2cc1f1800703c2 0x1f405d800900da 0x5cc0e680a68167)) (q (w 0xf8c00340ef82b2 0x1ea43d580ef0327 0x1b405d807d0166 0x1b2a03ec0e90012) (w 0x11e4096806f08a6 0x1d240b9806d0012 0x1f40178a450eda 0x2cc15380d08167)))) (q (q (q (w 0x1d9c036800903f6 0x3a403e802f148a 0x42415486dc8013 0x237402c8c011106) (w 0x1f6413f81d3000e 0x287417d80430862 0x14743ae878f0416 0x12242a082a48087)) (q (w 0x24c13387d9061a 0x196413d827f04f2 0xe42d088d50af6 0x1b7402c81cd080a) (w 0x1e4032800711ba 0x1e3c3ae80430fa2 0x1b4105851d0e4e 0x10b2021c3470012))) (q (q (w 0x1961f881fb01ee 0x1f603680430012 0x2ce1f683ef05f1 0x1f405dc1e10202) (w 0x2603680430012 0x22021c0650175 0x504160400981d2 0x24c575812880cb)) (q (w 0x20d42a0856880db 0x285a03ec7750eca 0x166205dc36b03aa 0x64406c40d18206) (w 0xe4c057813c81df 0x6bc40c818e81ef 0x1c08a8a371432 0x2a941968bed03b6))))) (q (q (q (q (w 0xd141a481c102ba 0xbdc1908c3d093a 0x11bc25689cd01ee 0x3de004844f0286) (w 0x3dc081c2350ae1 0xcfa07bc20b095a 0x11bc07d81f30926 0x3ec057830481f7)) (q (w 0x3dc08180af8726 0x1aa07bc009095a 0x24035c4ad08fa 0x211450280ce81f7) (w 0xb142ef85e50fd2 0x2fd411e83110382 0x3dc07d835b08f2 0x3dc03540cf8012))) (q (q (w 0xafc18240fb8012 0x3dc06780fb0207 0x42a067c0090726 0x115c5d140f780c2) (w 0x14ec421850f0572 0x5340de40fb8012 0x124085c4b118fe 0x1a4419380a50e3a)) (q (w 0x2ec253845d0d12 0x119c07d823d142e 0x22ca05dc0f70012 0x200400384a7146e) (w 0x2ec29e820b047a 0x2406781a70022 0x8f450b80608023 0x7041f58ba3011e)))) (q (q (q (w 0x1f4a05dc14d160a 0x12ea07bc79d07ae 0x129c08380f70516 0x3ee06781a7000e) (w 0x4406781a70176 0x9fc16340bb88ce 0xe9434987b10f56 0x12c407d41158ea2)) (q (w 0x4408a84670176 0x1445d40bb819e 0x109419d830f0736 0x18ac32c83950ffe) (w 0x28dc08385a101ee 0x148400384a701f6 0x2406781a7022a 0x3ee105880081ef))) (q (q (w 0x4600880bb01ee 0x42c02d83650c99 0x2ee63f814d1746 0xeac42e84db1325) (w 0x9445ec83270b32 0x1c1b287590f8e 0x33c05dc1e50176 0x2ac207bc0090022)) (q (w 0x23c5d18ae70a6a 0x11d4258814d06fa 0x23e23b8b650ea2 0x12dc2d1864902c1) (w 0x1964121823f0bbe 0x15ec2d080f30fd2 0x1c0ac821f039a 0x2d940728187011e)))))) (q (q (q (q (q (w 0x2d4c23b846718fe 0xe943d287150ea2 0x3dc3d5835f0f56 0x22047c0cf0012) (w 0x73407940bb8176 0x1eac07d800702b2 0x4406780bb074a 0x24047853d047a)) (q (w 0x4c419188b2811f 0x6f411e804900b6 0x2d4c258814d1746 0x1aa4001820c8177) (w 0x1643a987050eb2 0x8f40f581a081cb 0xbfc15c850f0a76 0x2f642ce860506ae))) (q (q (w 0x153429080e701ca 0x17ec09340e580b2 0x1ac43ce8187039a 0x164072874f18e6) (w 0x39663f8a090a9a 0x179c408881514c1 0xbfc02c80bd0c12 0x14dc11e850f0572)) (q (w 0x39607284670a7a 0x1c07283a502ed 0x20a072cc7f0176 0x35c3078385040a) (w 0xf7402f826905aa 0x14c02a80f90142 0xe1dd8003076e 0x33c008808f01c9)))) (q (q (q (w 0xfe405140118012 0x1f4c3ac827f013a 0xe1a029c1e506ca 0x1eac13f809d0a66) (w 0x1d443be87950f62 0x119c506875680ab 0x230c0c480fb0107 0xf7c212862b0c4a)) (q (w 0x23e3a7875f0eb2 0x1f4c1a9809d07f1 0xc36040a18f3a 0x2743e1872b127e) (w 0x3f2001c0a50a42 0x2f6419c87e90e56 0x14840018007039a 0x28e0a782d68007))) (q (q (w 0x1c44358831901ae 0x21143ff80c90f2e 0xe1c2ef85e50fd2 0xc3bc87a304fe) (w 0x154029808f0142 0xe06780090022 0x27400382b70f8d 0x79415583650fa6)) (q (w 0x18f40ff87568023 0x1094316861f028a 0x1d7c3ac83df0b56 0x17a029c0090a42) (w 0x24cc36087c30776 0x147c0528bb9127e 0x14e004852100a6 0xc1c1878a0d0045))))) (q (q (q (q (w 0xf942d585ff0576 0x21143ff84250192 0x178c2f288971186 0x1e7413f83870bbe) (w 0x1d3c3bc87970f46 0x148402a801100a6 0x2406780030172 0x113c11b853c8007)) (q (w 0x24008c46f0416 0x3b40b1843e8047 0xcfa029c3db0622 0x12b410c81d9122a) (w 0x8c029405587b6 0x119c4b340538012 0x196405e84bb05fe 0x317c0e685a10c12))) (q (q (w 0x17e2a0887d000e 0x26404182ff05a1 0x168432c40839002 0x20c003841f011f) (w 0xa041ec83d08107 0x22f423383b10066 0x200404c88a90056 0x317c00384b1029a)) (q (w 0x17c3af80830092 0x1d6400487570416 0x3b400180530556 0xce00180530556) (w 0xb401380710411 0x60c1ea8a410226 0x9e62c864d065e 0x30ca029c83b0005)))) (q (q (q (w 0x8f429a88150bd6 0x62c3f48ba30bbe 0x75c029845517ee 0x21f4003837108ea) (w 0x8c50480030a82 0x3bc36c40538012 0x37a038ca4100bf 0x128c2b482b10226)) (q (w 0xd94619825f008a 0x9a022c35b034e 0x128c2b482b111e6 0x124c50480071866) (w 0x21f44f681d704be 0x9e004854106e2 0xcb444a84a31215 0x7341d884610286))) (q (q (w 0x97c02283cf004e 0x14c24989ed03ae 0x1c02c820b1412 0xc2a0837110fa) (w 0xbd2013c0230012 0xf641498a9500de 0x73404784ba808b 0x124015405380b2)) (q (w 0x2b4149883f07a2 0x32c56286d90382 0x1edc44e864d04fe 0x53425884750e3e) (w 0xd944ab83568107 0x22a40158590811f 0x20c022808f0092 0x53404c82ff0762))))))) (q (q (q (q (q (q (w 0x2423a820b0962 0xf6414980708107 0x17a038c7b70e3e 0x1edc38f8a41190a) (w 0x68c09d808c80bf 0xe243038351094a 0x2b4039803107a2 0x139200ec01d0076)) (q (w 0x740a483d102ea 0x19340c180ad0ade 0x70432d807100be 0x227462c827f11aa) (w 0x2423a820b1412 0x9c041800700b2 0x7600180330046 0x1c00e836500a5))) (q (q (w 0xcc00184670106 0x61200ec0270046 0x71c0e18bf70fd2 0x1f4c35d827f11aa) (w 0x16438f87b718b2 0x2f417f89668063 0xc41b285a10c12 0x82c400800700b2)) (q (w 0xee04c83288063 0xc400e82df0016 0xcc00480270416 0xdc4148401d8046) (w 0x32c3e9402783f6 0x11436c871f0f6e 0xc60048027017e 0xaa022c2f1040d)))) (q (q (q (w 0x16400384b1029a 0x142c32682310092 0x7ec1fb8031073e 0xea015c04503c2) (w 0xb9416f800b0726 0x7400480270056 0xe2a005c0030066 0x8644c5401d84a6)) (q (w 0x7342fd87a88057 0x150443e800702b2 0x183c19240318f56 0x13ec27e8a0d096e) (w 0xd04400855108ce 0x1e9438a87a90416 0x178c46185e10ce6 0xc43d8827f070e))) (q (q (w 0x8c3d587510006 0x1ea2019c00b0efa 0x1c0ac81cd103e 0xe1c2ef87fd0066) (w 0x1eac01887b104fe 0x1df43a880030046 0xa4c1c640238016 0x1a4c03b8377060a)) (q (w 0x5cc46a8c010382 0x1c13f813302b2 0x7ec02a8baf0f62 0xd62018c77d0f52) (w 0x51449a88e7063e 0x1784316863d0ce6 0x9fc1c385ab0bbe 0x1d4429080270f62))))) (q (q (q (q (w 0xc43d5877d0f52 0x2400180230ea2 0xa8c02b40038016 0xef2005c1fb03c2) (w 0x50c233802385fe 0x1a240d78a3904ca 0x4ba013c759145a 0x51c0034031824a)) (q (w 0xee0dc80068067 0x1a022c181000d 0x6d40034053829a 0x15e02d800680ab) (w 0x1a02dca8f000d 0x2004003405f958a 0x1ce567800680e3 0x1a041c2ad000d))) (q (q (w 0x6a4138408d8536 0x2660d482cc811f 0x1a04eca89000d 0x59c00340a185ce) (w 0x2b65838006814b 0x5a202ec05d000d 0xb6c00340b98352 0x3060d480c0817f)) (q (w 0x1a065c1bd000d 0x3ec0034087810e 0x2ee05d8006819f 0x1a00ec01d000d) (w 0x1e400340d7960a 0x1d2400186e6800f 0x408b80798002 0x8e0a1802281bf)))) (q (q (q (w 0x99a072c2f30795 0xa1a073c48b051a 0x17942448845018e 0x300a063cb81044a) (w 0xdfc1b683d90912 0x1bc437c80c704ee 0x6ec4e840c78dd2 0x1bfc4dd86ff0d3e)) (q (w 0x4a452283ac81db 0x43b686e90eca 0x39617b80e481df 0x3de0008009074d) (w 0x39a07cc00103f1 0x8c1ab40e78436 0x7841184023835e 0x824016831c81f7))) (q (q (w 0x44c03683d50af6 0x3e43858183065e 0x39409e81d7148a 0x1d8c37480090a82) (w 0xbc4f78a090002 0x82c00086e90012 0x4a406a876480db 0xa0c06840d58002)) (q (w 0x3462bf80db09fa 0x34418c88030191 0x7240e28bdf0d56 0x1b43ba848b0ba2) (w 0xa9c0178a4501aa 0x1dbc37487670eda 0x1e400087090ed2 0x25dc2448ab080db)))))) (q (q (q (q (q (w 0x2e8c19381a50a6a 0x2d42a082ff14ae 0x5b44e6818b08ce 0x78c02980cf0e7e) (w 0x7437b86f90dda 0x1b400186f1000e 0x1872003c20b0002 0x7040f1805300be)) (q (w 0x1bfc0f8827f0e1a 0x1bc41b28079000e 0x403680030df2 0x7ac121800e800f) (w 0xeec18c80050b6a 0x2e8a007c1cd076e 0x10340b8823d0a22 0x75c12f8335001e))) (q (q (w 0x50c1b282170a82 0x11840078396803b 0x29c443f82ff091a 0x4440a1801d0dde) (w 0x1ff444b863d0d46 0x1bf437f80fd13de 0x5cc10b81cd0a02 0x1bc437b8365000e)) (q (w 0x1b8437986ed0df2 0x82c03c806d0006 0xc01740078002 0x1c05f400f8002) (w 0x30c0c986ee803b 0x78c00e86ff04fe 0x437486e7000e 0x3c37c86f10dee)))) (q (q (q (w 0x3540fd80fa803b 0x1d9c3b682a7148a 0x1c00080030ede 0x31c37e406d803a) (w 0xd9428082170dfe 0x1ba437c86f10dee 0x1c00e806d0dce 0x13c06a40078002)) (q (w 0x4374868b0eda 0x7540278a5a803b 0x1b9c3a786890eae 0x291462286ca809f) (w 0x1b600087490dd2 0x2ec30e80570195 0x1bc091818b1746 0x14c0f18001023a))) (q (q (w 0x1ea03cc007005e 0x1bfc0e0827f03e2 0x14c091803100be 0x1be437386e90a3a) (w 0x78c00080090dfa 0x1b0c13e80208063 0x86370811d0592 0x8451b82390d05)) (q (w 0x10c0e686f70dde 0x1be437386e90a3a 0x400480070dfa 0x3d432a40218062) (w 0x1e402b809d0e0e 0xbc0108007023a 0x22cc12e86828063 0xbfc01880d70382))))) (q (q (q (q (w 0x82c038816d08ce 0x2e8c11e80cb0092 0x14c0f180210316 0x93c1d74031805e) (w 0x10b404582b3045e 0x64c08e801b0626 0x15e00380310042 0xbc50280ab0d21)) (q (w 0x1e419586ee80f3 0xe1c2ef87e90c7a 0x3b40a2804f04fe 0x6c2d584150c5a) (w 0x840c9802f0a42 0xc602b8031017e 0x9dc095848900f9 0x9841d6867d09b2))) (q (q (w 0x238407c876d04c6 0x1b2c2cc809510ba 0x1d243748a4500da 0x13e08e84190002) (w 0x177c3f48bf702d5 0xdec0378b810e1a 0xd6c159836f0712 0x47400082fb085a)) (q (w 0x15e01881cd000e 0x1d3c3ab81fd0759 0x1bda036c6e718be 0x177c0b987e9088a) (w 0x1be0e68b811066 0x1b5c36880590759 0x774037827d0d86 0x82c4f7805700da)))) (q (q (q (w 0x84018811d009e 0xc044db404f800e 0x11b431a85f7013e 0x5451c8019002e) (w 0x5f42c5864f00ce 0x1c24374868b06d2 0x9a00ac0010e92 0x182432c8a051032)) (q (w 0x28dc37386890b42 0x10d403f8430802f 0x193c07f88148033 0x5f434b40278bbe) (w 0x9c3fe881f0dee 0x640878039082a 0x196c51b8015002e 0x1484000804d009e))) (q (q (w 0x5600380310042 0x9c31e80910451 0x10b40a281cd06b6 0x16ac00d862d01de) (w 0xc401085210016 0x1db200ac015000e 0x1ba45228765052a 0x32a00bc0010e92)) (q (w 0x20fc00ccba30092 0x17c13f818b0382 0x64c2a0864d0fa6 0x1be43ac80010ede) (w 0x5439f805303c6 0x641d640278042 0x1f4c05f87c70316 0x9c3ce80610156)))))))) (q (q (q (q (q (q (q (w 0x1c01081e300a6 0x1be43ac80010ede 0x2045d94019802a 0x1c000811d1482) (w 0x316412886f90eb2 0x2812003c019002a 0x1a6406285c11102 0x1be40008c59000e)) (q (w 0x1bb2003c0150032 0x2d4c00340158012 0x784080400781d2 0x9fc29283d90082) (w 0x1ba437386fd0dfe 0x48c00080090de2 0x1bf400cc51d095a 0x40048007001a))) (q (q (w 0x1bf400c8006801b 0x4004800d0212 0xb140e080d6801b 0x1c25680010dd2) (w 0x77c5f9401980a6 0xfec01286308043 0xbf4113822d0c3a 0x64c04382eb00b6)) (q (w 0x1bc407b805d017e 0x642f288450042 0x1ba400380530592 0x4004800d0d06) (w 0x177c3fe80c08033 0x6451b82c9118e 0x24374800d0d06 0x2a4003400d8002)))) (q (q (q (w 0x1bc402181aa8033 0x43c341851d0042 0x179442286fd0032 0x1b9c37482c90cea) (w 0x4004800d0d86 0x10c1ec80748033 0x98404981dd0662 0x173c42286f702e6)) (q (w 0x19d42ef85e50a3a 0x1b0c13e80190592 0x1ba437386fd001a 0x2607480010012) (w 0x36003846f019d 0x1a2c1b38a230039 0x43b38007015e 0x32406940198012))) (q (q (w 0x211406c80a3003b 0x50c0d885c11102 0x1aac10580f9089e 0x1d9c52280190eea) (w 0x1c00087090ed2 0x66004800d01be 0x64001c0010005 0xc1fb80168033)) (q (w 0xe0038019001e 0x25ec1c8849f067d 0x36a007c46f0926 0x2b341d982ff037e) (w 0x80c216815106b6 0x24001800f001a 0x7dc035400d800e 0x24001800d057e))))) (q (q (q (q (w 0x440034003800e 0x55c01d400d8012 0x12b4029805b0246 0x40c03b400f87b6) (w 0x9fc60086831532 0x3c0b984790dfe 0x1ba400686f707b6 0x1c00080030dce)) (q (w 0xd1a001c0e90012 0xe4c00a40098002 0xe00080070006 0x4c001400784b2) (w 0x3e14e8002801b 0xa009c26f0005 0x150c001401584e6 0x661368002802f))) (q (q (w 0xa010c5490005 0x83c00140258236 0xc60bd8002804f 0xa021c0450005) (w 0xa84001404582fe 0x13e14f8002809b 0xa02bc8070005 0x26c001405b8822)) (q (w 0x18618b800280bf 0xa033c2b50005 0xdcc001406b867a 0x1be5ff800280db) (w 0xa03acc290005 0xd3c001407782be 0x1f612a800280f3 0xa03fc1ed0005)))) (q (q (q (w 0x2a8c00140819632 0x22e1e28002810f 0xa04ac5ad0005 0x21400140838106) (w 0x2360468002810b 0xa04dc2210005 0x8ec001408f811e 0xfe01f8002813b)) (q (w 0xa04fc1cf0005 0x26400140a3821a 0x28605080028133 0xa052c0a50005) (w 0x1c0bc40a9815a 0x18e0318002800f 0xa055c4130005 0xb8c001403d807a))) (q (q (w 0xe0588002815b 0xce12980330139 0xc402a818b05c1 0x241409a40318066) (w 0x80202ac0250026 0x152046c08d009e 0x157404440558596 0x14c0f180730806)) (q (w 0x1cc031873e80e7 0x10e021812080c7 0x282039c51d0149 0x9c02e80610086) (w 0x18c0548073004a 0x47405b883e8087 0x9dc027808d00ea 0xbc000803f0032)))))) (q (q (q (q (q (w 0xcc01d81c10092 0x27412680cb0062 0x660f1804300a6 0x178c46188b30851) (w 0x119c00c80dd058a 0x20c045820b00e2 0x12411e802f0002 0x32c018803b0382)) (q (w 0x14c021809d049a 0x3cc30e401983c6 0x654142404f8092 0x8f40178001009e) (w 0x24c018803b0382 0x78c0658019005a 0x14c021809d049a 0x3740798b20805b))) (q (q (w 0x400c8093005a 0x704024823d005e 0x93406580310076 0x78c0298043013a) (w 0x6412d833e8033 0x93406580310076 0x10c0298033013a 0x16dc003401983c6)) (q (w 0x225c0114007831a 0x7ac2ef84670ffa 0x99a011c1cd102a 0xa3c3864007800e) (w 0x54c003402d839a 0x29c4598289051a 0x168432c883f170a 0x2e2003c059039a)))) (q (q (q (w 0x27408e8143146e 0x1c2a017c0010032 0x182453987650006 0x1c2a018c0010eda) (w 0x204406c809300ee 0xd1a018c0010062 0x1d9c15380311412 0x272018c001148a)) (q (w 0xd94011823d03de 0xee00187168067 0xae415e83a30acd 0x10e17f80170766) (w 0x1bc01d89790742 0x282430480330f52 0x2cc400c805900ae 0xce00c80310032))) (q (q (w 0x12340ad830f008d 0x10941ca84bb0736 0x18ac32c8023084e 0x1efc3d785a106ca) (w 0x73402c851d0f96 0x6401880330077 0xe001864c8063 0xce304804301c1)) (q (w 0x24c04d81990029 0x204436c80d9052e 0xc3ce8033187e 0x102c61987c713de) (w 0x82c50480170156 0xc43d5801904a2 0x1c2a001c03118aa 0x1d940408085006e))))) (q (q (q (q (w 0x2a5420483d908d6 0x43ba87671006 0x23ec500401580b2 0x8c11e809d0286) (w 0x8e0e6805906ca 0x73444a80e70ac1 0x8f449580648063 0x55404e84fb0c76)) (q (w 0xc40a180051706 0xe542b5836306be 0x1ea43d885a10cb2 0x8c38a87a50682) (w 0x1645048521002a 0xd1a00ac0030032 0x6400a80010076 0x1dbc41e82c0802b))) (q (q (w 0xc6435d40238002 0x1eac06487b7055e 0xcc49580228067 0x1f4c38f87b70c56) (w 0x64000876f038e 0x200c07540238b42 0x70c0e380230d76 0x1f4c38f87b70032)) (q (w 0x8e3d580010ede 0xb1449582430d75 0xcc04885df0586 0x6401185a10c56) (w 0x1dbc3e9871f0f6e 0xc00a82510002 0x16441f40038032 0x9dc0078a5f039a)))) (q (q (q (w 0x5c0518067011e 0x4fc28540158002 0x8417d870b085a 0x4743658c150eca) (w 0x8e3b6801900b2 0x8c0cf828b0d15 0x282400a877513de 0x8e000876d0032)) (q (w 0x412019c0030416 0x8417d850b00f2 0x25c09c86de8043 0x1e8c1aa83ad06b6) (w 0x168430480210376 0x6402c87cd10c6 0x197c1ad841e806f 0x6417d8021085a))) (q (q (w 0x197c00f80068077 0xc5421640078a42 0x107c2b5835b08ce 0x1964003848b003f) (w 0x6401b80590b42 0x1c0258710800f 0x82c4f780370076 0x2cc432c80cd0c8a)) (q (w 0x1542003c019039a 0x1431d84fb1256 0xd8c1af8b8302aa 0x122c20f80310ad6) (w 0x540038032800b 0x1e00c80031412 0x9dc41f40318012 0x28c00a813700da))))))) (q (q (q (q (q (w 0x1f6200ac1cd00b2 0x1c9c3df8015000a 0x147432c867b0f96 0x6401880591662) (w 0x30ca002c0070006 0x5c05180ab0816 0x10543048a72800f 0x1b6408e8039059e)) (q (w 0x1934010879d182a 0x282400387d313de 0x31543e3820b0002 0x64001800504a2) (w 0x26c0268a568007 0x25f41ec848918fe 0x1ba43158659152a 0xfc00940058002))) (q (q (w 0x27452b811f008a 0x205413b823d0816 0x5c00285e7070e 0x1be400086e90032) (w 0x5bc0db40059412 0x179c43d8085102a 0x104144828d0d86 0x300c112802d0cb2)) (q (w 0x1437f848b083e 0x88c10b86fd1412 0x1bdc37986e10de2 0x1be400086e9039a) (w 0x102a002c0190006 0x5c0518a57001e 0x205411e802e800f 0x19642f3887b0466)))) (q (q (q (w 0x1c37f848b003e 0x437486f71412 0x1400c80030df2 0x44001c003074e) (w 0x71c0758118800b 0x177c30f801d0386 0x54c07840078122 0x1afa008c21b051a)) (q (w 0x1c9c0008347000e 0x21c3ec87af0f7e 0x6400280030a3a 0x20fc00888b2800f) (w 0x1fa430f8007170a 0xd1c00c805901b6 0x1ebc3df87270002 0x21c002851d0fb2))) (q (q (w 0x1400440078006 0x11940a18be88013 0x72c30483a105fe 0x1b7408e869d076a) (w 0x1f2c3d08327182a 0x82c004851d0fb2 0x6402c8007012a 0xc04384ad000a)) (q (w 0xc00283a68007 0x77c206400381d2 0x2fdc00c40058de2 0xbfc1858764800f) (w 0xc00c80bd14e6 0x6401580c68013 0x11e400640118006 0x2404382a68027))))) (q (q (q (q (w 0x1674302801900b2 0xa143b3876d000e 0x86404f8536802b 0xc013829900be) (w 0x8f40a1806a802f 0x640e68815035e 0xc009401d8006 0x16fc2ef8015003a)) (q (w 0x1c02c859d0fd2 0x1be2009c2850032 0x441648005010e 0x4c37482850032) (w 0x2439482a6800b 0x16401287670eda 0x167430280030032 0x16a004c285000e))) (q (q (w 0x16c00640118006 0x16fc3f485df003a 0x6402c80070b3a 0x2600482850006) (w 0x3411282770159 0x16c001801903e2 0x1ba4001803d0de2 0x1614280050012)) (q (w 0x52c03581650051 0x28c04c800f14be 0x1d92004c0030032 0x8c005843903fe) (w 0x1c2cc88e10ede 0x1ca4001876d01d2 0x38a007c003004a 0x9405981e1006a)))) (q (q (q (w 0x5bc02a40138006 0x122c0ff84850872 0x1dba00ac327004a 0x4c3b280150e52) (w 0x1db4004803d001e 0x140018027004a 0x3a4003859911c2 0x177c00e40098dd2)) (q (w 0x1642ce87e90b7e 0x1a0a003c019000e 0x1bbc44b805100d2 0x205400982d30bbe) (w 0x9c14c80170592 0x4400680070dee 0x3e00c80e90006 0x1f41ad82770e19))) (q (q (w 0x2c00d861d085a 0x3c01e848b039a 0x4400680070dee 0x2e00c80e90006) (w 0x1bf403d827700fd 0x3c01e848b0016 0x240e680070dee 0x640748011001a)) (w 0x2d4c00080050006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h55 h59 h61 h75 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1234,Z2368,Z3680⟩,⟨(R u1 Z426 1),Z1506,(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨Z795,(R (R Z1770 u43 43) u51 51),Z2978,Z3981⟩,⟨Z1063,Z2064,Z3331,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1305 18),(R (R Z2456 u47 47) u64 64),Z3759⟩,⟨Z631,Z1535,Z2795,(R Z3918 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1854 39),Z3071,Z4010⟩,⟨(R u82 Z1119 82),(R u34 Z2135 34),Z3467,Z4131⟩⟩,⟨⟨Z282,Z1407,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨Z695,(R (R Z1629 u31 31) u64 64),Z2904,(R Z3939 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R u127 Z3153 127),Z4030⟩,⟨Z1182,Z2285,Z3542,Z4150⟩⟩,⟨⟨(R (R (R Z352 u67 67) u79 79) u103 103),(R (R Z1471 u31 31) u61 61),(R (R u115 Z2644 115) u123 123),Z3854⟩,⟨Z778,(R u98 (R u65 Z1692 65) 98),Z2945,(R Z3961 u79 79)⟩,⟨(R u82 Z999 82),(R u39 Z2016 39),Z3223,Z4065⟩,⟨Z1215,Z2333,Z3615,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1262 91),Z2374,Z3688⟩,⟨Z462,Z1513,Z2753,Z3902⟩,⟨Z818,(R u34 Z1802 34),Z2995,Z3987⟩,⟨(R u18 Z1077 18),(R u107 Z2091 107),Z3341,Z4097⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),(R Z2461 u64 64),Z3763⟩,⟨Z638,Z1540,(R Z2802 u117 117),(R Z3924 u76 76)⟩,⟨(R u18 Z890 18),(R u39 Z1867 39),(R u59 Z3079 59),Z4014⟩,⟨Z1129,(R u98 Z2160 98),Z3493,(R Z4136 u117 117)⟩⟩,⟨⟨Z300,(R Z1418 u27 27),(R u98 (R u82 Z2583 82) 98),Z3813⟩,⟨Z713,Z1649,(R Z2910 u128 128),Z3945⟩,⟨(R u115 Z950 115),(R u98 Z1944 98),(R u127 Z3166 127),Z4050⟩,⟨Z1189,(R (R Z2302 u47 47) u61 61),Z3560,(R Z4159 u117 117)⟩⟩,⟨⟨Z388,Z1482,Z2664,Z3860⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2956,(R Z3966 u79 79)⟩,⟨(R u82 Z1010 82),(R u39 Z2021 39),(R Z3227 u128 128),Z4071⟩,⟨Z1222,Z2345,Z3620,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u73 73),Z2378,Z3706⟩,⟨(R Z588 u11 11),Z1525,Z2762,Z3908⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1826 98),Z3004,Z3997⟩,⟨(R u18 Z1088 18),(R Z2115 u73 73),Z3405,Z4101⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3773⟩,⟨Z664,Z1546,(R u127 (R u115 Z2850 115) 127),(R Z3930 u76 76)⟩,⟨(R u82 Z902 82),(R (R Z1899 u103 103) u117 117),Z3091,Z4019⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 (R u75 Z2211 75) 107),Z3500,Z4140⟩⟩,⟨⟨(R u39 Z310 39),(R u91 Z1427 91),(R u115 Z2623 115),Z3827⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),(R u59 Z2916 59),Z3951⟩,⟨(R u18 Z971 18),Z1955,(R (R Z3199 u61 61) u64 64),Z4056⟩,⟨Z1197,(R Z2324 u111 111),Z3591,Z4163⟩⟩,⟨⟨Z400,(R Z1496 u95 95),(R u115 Z2679 115),Z3873⟩,⟨Z786,(R u98 Z1735 98),(R Z2961 u123 123),(R Z3972 u79 79)⟩,⟨Z1025,Z2053,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4076⟩,⟨Z1226,Z2358,Z3637,Z1226⟩⟩⟩,⟨⟨⟨Z159,(R u18 Z1297 18),Z2435,Z3739⟩,⟨Z624,Z1530,Z2778,Z3914⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z3016,Z4004⟩,⟨(R u82 Z1109 82),(R u34 Z2126 34),Z3462,Z4126⟩⟩,⟨⟨Z244,(R u91 (R u75 Z1381 75) 91),Z2488,Z3799⟩,⟨(R (R Z670 u73 73) u79 79),Z1552,(R (R Z2883 u55 55) u64 64),(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),Z4025⟩,⟨(R Z1177 u95 95),Z2240,Z3521,Z4146⟩⟩,⟨⟨(R u39 Z320 39),Z1447,(R u115 Z2632 115),Z3832⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u59 Z2927 59),Z3957⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3212,Z4061⟩,⟨Z1211,Z2329,Z3602,Z4167⟩⟩,⟨⟨Z405,Z1501,(R u115 Z2683 115),Z3878⟩,⟨Z790,(R u98 Z1740 98),Z2966,(R Z3977 u79 79)⟩,⟨Z1048,Z2057,Z3323,Z4084⟩,⟨Z1230,Z2363,Z3644,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1235,Z2369,Z3682⟩,⟨(R Z429 u11 11),Z1507,(R (R Z2722 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨Z796,(R u115 (R u107 Z1780 107) 115),Z2989,Z3982⟩,⟨(R Z1072 u117 117),Z2070,Z3335,(R Z4094 u117 117)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1308 18),(R (R Z2458 u47 47) u64 64),Z3760⟩,⟨Z632,Z1536,Z2799,(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1855 39),(R u59 Z3073 59),Z4011⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3488,Z4132⟩⟩,⟨⟨Z283,Z1411,(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z700,(R (R Z1630 u31 31) u64 64),(R Z2906 u128 128),(R Z3940 u79 79)⟩,⟨Z917,(R u98 Z1937 98),(R u127 Z3154 127),Z4031⟩,⟨Z1184,(R (R Z2297 u47 47) u61 61),Z3543,Z4151⟩⟩,⟨⟨Z353,(R (R Z1473 u31 31) u61 61),(R (R u115 Z2645 115) u123 123),Z3855⟩,⟨Z779,(R u98 (R u65 Z1694 65) 98),Z2946,(R Z3962 u79 79)⟩,⟨(R u82 Z1000 82),(R u39 Z2017 39),(R Z3224 u128 128),Z4066⟩,⟨Z1216,Z2339,Z3617,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u91 Z1265 91),Z2375,Z3697⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),Z1514,Z2755,Z3903⟩,⟨Z819,(R u34 Z1810 34),Z2997,Z3988⟩,⟨(R u18 Z1081 18),(R u107 Z2093 107),Z3392,Z4098⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2476,Z3764⟩,⟨Z652,Z1541,(R Z2804 u117 117),(R Z3925 u76 76)⟩,⟨(R u18 Z891 18),(R u39 Z1868 39),(R u59 Z3080 59),Z4015⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3495,Z4137⟩⟩,⟨⟨(R u39 Z307 39),(R u91 Z1421 91),(R u98 (R u82 Z2586 82) 98),Z3814⟩,⟨Z718,(R Z1653 u95 95),(R Z2911 u128 128),Z3946⟩,⟨(R u115 (R u91 Z952 91) 115),(R u98 Z1948 98),(R Z3175 u117 117),Z4051⟩,⟨Z1190,Z2307,Z3561,(R Z4160 u117 117)⟩⟩,⟨⟨Z389,Z1490,Z2665,Z3861⟩,⟨Z783,(R u98 Z1730 98),Z2958,(R Z3967 u79 79)⟩,⟨(R u82 Z1011 82),Z2031,Z3228,Z4072⟩,⟨Z1223,Z2348,Z3632,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1288,Z2379,Z3733⟩,⟨Z618,Z1527,Z2767,Z3909⟩,⟨(R (R Z826 u76 76) u79 79),(R u98 Z1828 98),Z3007,Z3998⟩,⟨(R u18 Z1094 18),Z2117,Z3434,Z4102⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1369 91),(R (R Z2485 u111 111) u128 128),Z3774⟩,⟨(R (R Z665 u73 73) u79 79),Z1547,Z2859,(R Z3931 u76 76)⟩,⟨(R u82 Z903 82),(R (R Z1901 u103 103) u117 117),(R Z3097 u64 64),Z4020⟩,⟨Z1161,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3505,(R Z4143 u117 117)⟩⟩,⟨⟨(R u39 Z315 39),(R u91 Z1429 91),(R u115 Z2626 115),Z3829⟩,⟨Z723,(R (R Z1657 u95 95) u128 128),Z2921,Z3952⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3200 u61 61) u64 64),Z4057⟩,⟨Z1200,(R Z2325 u111 111),Z3594,Z4164⟩⟩,⟨⟨Z402,(R Z1497 u95 95),(R u115 Z2680 115),Z3874⟩,⟨Z787,(R u98 Z1736 98),(R Z2962 u123 123),(R Z3973 u79 79)⟩,⟨Z1038,Z2054,Z3317,Z4077⟩,⟨Z1227,Z2359,Z3639,Z1227⟩⟩⟩,⟨⟨⟨Z186,(R u18 Z1299 18),Z2446,Z3741⟩,⟨Z625,Z1532,Z2779,Z3915⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z3017,(R Z4007 u117 117)⟩,⟨(R u82 Z1113 82),(R u34 Z2128 34),Z3463,(R Z4128 u117 117)⟩⟩,⟨⟨Z275,(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2512 u51 51),Z3800⟩,⟨Z679,Z1606,(R (R Z2884 u55 55) u64 64),(R Z3936 u76 76)⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4026⟩,⟨(R Z1179 u95 95),Z2241,Z3536,Z4147⟩⟩,⟨⟨Z329,Z1455,(R u115 Z2633 115),Z3849⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u59 Z2928 59),Z3958⟩,⟨(R u18 Z985 18),Z2011,Z3220,Z4062⟩,⟨Z1212,Z2330,Z3604,Z1212⟩⟩,⟨⟨(R u1 Z414 1),Z1502,Z2690,Z3879⟩,⟨Z792,(R u98 Z1742 98),Z2971,(R Z3978 u79 79)⟩,⟨Z1051,(R Z2058 u103 103),Z3325,Z4085⟩,⟨Z1231,Z2364,Z3649,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1254,Z2370,Z3684⟩,⟨Z459,Z1509,(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨Z797,Z1799,Z2992,Z3985⟩,⟨(R Z1074 u117 117),Z2083,Z3337,Z4095⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),(R (R Z2459 u47 47) u64 64),Z3761⟩,⟨Z634,Z1538,(R Z2800 u117 117),(R Z3921 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,(R u59 Z3074 59),Z4012⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3489,Z4133⟩⟩,⟨⟨Z288,Z1412,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),(R Z2907 u128 128),Z3942⟩,⟨(R (R Z941 u27 27) u51 51),(R u98 Z1942 98),(R u127 Z3162 127),Z4032⟩,⟨Z1186,(R (R Z2299 u47 47) u61 61),Z3553,Z4152⟩⟩,⟨⟨Z377,Z1479,(R (R u115 Z2646 115) u123 123),Z3856⟩,⟨Z780,(R u98 (R u65 Z1695 65) 98),Z2948,(R Z3963 u79 79)⟩,⟨(R u82 Z1007 82),(R u39 Z2019 39),(R Z3225 u128 128),Z4069⟩,⟨Z1217,Z2341,Z3618,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z1268,Z2376,Z3703⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1515,Z2756,Z3904⟩,⟨Z823,(R u34 Z1811 34),Z2998,Z3991⟩,⟨(R u18 Z1083 18),Z2096,Z3395,Z4099⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3765⟩,⟨Z653,Z1542,(R u127 (R u115 Z2837 115) 127),(R Z3926 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,(R u59 Z3081 59),Z4016⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3496,Z4138⟩⟩,⟨⟨Z308,(R u91 Z1424 91),(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z720,(R (R Z1654 u95 95) u128 128),Z2912,Z3947⟩,⟨(R u115 (R u91 Z961 91) 115),(R u98 Z1949 98),Z3177,Z4052⟩,⟨Z1191,Z2319,Z3582,(R Z4161 u117 117)⟩⟩,⟨⟨Z395,(R Z1494 u95 95),(R Z2671 u51 51),Z3866⟩,⟨Z784,(R u98 Z1731 98),(R Z2959 u123 123),(R Z3968 u79 79)⟩,⟨(R u82 Z1012 82),Z2051,(R Z3229 u128 128),(R Z4074 u117 117)⟩,⟨Z1224,Z2356,Z3633,Z1224⟩⟩⟩,⟨⟨⟨Z146,(R u18 Z1290 18),Z2380,Z3735⟩,⟨Z621,Z1528,Z2768,Z3911⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z1829 98),Z3013,Z3999⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3452,Z4124⟩⟩,⟨⟨(R u65 Z238 65),(R u91 (R u75 Z1370 75) 91),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3793⟩,⟨(R (R Z666 u73 73) u79 79),Z1548,(R (R Z2880 u55 55) u64 64),(R Z3932 u76 76)⟩,⟨(R u82 Z906 82),Z1905,Z3112,Z4021⟩,⟨Z1167,Z2235,Z3506,(R Z4144 u117 117)⟩⟩,⟨⟨(R u39 Z318 39),Z1438,(R u115 Z2627 115),Z3830⟩,⟨(R (R Z746 u11 11) u47 47),Z1659,Z2922,Z3954⟩,⟨(R u18 Z974 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3201 u61 61) u64 64),Z4058⟩,⟨Z1202,(R Z2326 u111 111),Z3595,Z4165⟩⟩,⟨⟨Z403,(R Z1499 u95 95),(R u115 Z2681 115),Z3875⟩,⟨Z788,(R u98 Z1737 98),(R Z2964 u123 123),(R Z3974 u79 79)⟩,⟨Z1043,Z2055,Z3318,Z4078⟩,⟨Z1228,Z2361,Z3641,Z1228⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u18 Z1302 18),Z2448,Z3756⟩,⟨Z628,Z1533,Z2793,Z3916⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1850 u108 108),(R u63 (R u59 Z3019 59) 63),(R Z4008 u117 117)⟩,⟨(R u82 Z1114 82),(R u34 Z2131 34),Z3464,Z4129⟩⟩,⟨⟨Z276,Z1394,(R Z2539 u117 117),Z3801⟩,⟨Z680,Z1620,Z2897,(R Z3937 u76 76)⟩,⟨(R u82 Z912 82),(R u34 Z1924 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4027⟩,⟨(R Z1180 u95 95),Z2242,Z3538,Z4148⟩⟩,⟨⟨(R (R (R Z348 u67 67) u79 79) u103 103),(R (R Z1469 u31 31) u61 61),(R (R u115 Z2641 115) u123 123),Z3850⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2932,Z3959⟩,⟨(R u82 Z997 82),(R u39 Z2013 39),Z3221,Z4063⟩,⟨Z1213,Z2331,Z3613,Z1213⟩⟩,⟨⟨(R u1 Z423 1),Z1503,Z2691,Z3881⟩,⟨Z793,(R u98 (R Z1745 u66 66) 98),Z2972,(R Z3979 u79 79)⟩,⟨Z1052,(R Z2059 u103 103),Z3327,Z4086⟩,⟨Z1232,Z2365,Z3651,Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1259 u27 27),Z2371,Z3686⟩,⟨Z460,Z1510,(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨Z817,(R u34 Z1801 34),Z2994,Z3986⟩,⟨Z1076,(R Z2088 u43 43),Z3339,Z4096⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),(R (R Z2460 u47 47) u64 64),Z3762⟩,⟨Z637,Z1539,(R Z2801 u117 117),(R Z3922 u76 76)⟩,⟨(R u18 Z886 18),(R u39 Z1866 39),(R u59 Z3075 59),Z4013⟩,⟨Z1126,(R u98 Z2152 98),Z3491,Z4134⟩⟩,⟨⟨Z289,Z1413,(R u98 (R u82 Z2577 82) 98),Z3810⟩,⟨Z707,Z1643,(R Z2909 u128 128),Z3943⟩,⟨(R u91 Z948 91),(R u98 Z1943 98),(R u127 Z3163 127),Z4033⟩,⟨Z1187,(R (R Z2300 u47 47) u61 61),Z3559,(R Z4158 u117 117)⟩⟩,⟨⟨Z378,Z1480,Z2647,Z3857⟩,⟨Z781,(R u34 Z1720 34),Z2955,(R Z3965 u79 79)⟩,⟨(R u82 Z1009 82),(R u39 Z2020 39),(R Z3226 u128 128),Z4070⟩,⟨Z1218,Z2343,Z3619,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1274 91),Z2377,Z3704⟩,⟨Z585,Z1516,Z2761,Z3905⟩,⟨(R (R Z824 u76 76) u79 79),(R u34 Z1813 34),Z3003,Z3992⟩,⟨(R u18 Z1087 18),(R u107 Z2102 107),Z3399,Z4100⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R (R Z2483 u108 108) u111 111),Z3767⟩,⟨Z654,Z1545,(R u127 Z2841 127),(R Z3927 u76 76)⟩,⟨(R u82 Z901 82),Z1887,Z3085,Z4018⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2166 u108 108),Z3498,Z4139⟩⟩,⟨⟨(R u39 Z309 39),(R u91 Z1425 91),(R u115 Z2621 115),Z3826⟩,⟨Z721,(R (R Z1655 u95 95) u128 128),(R u59 Z2914 59),Z3948⟩,⟨Z970,(R u98 Z1950 98),(R (R Z3198 u61 61) u64 64),Z4055⟩,⟨Z1192,(R Z2323 u111 111),Z3589,Z4162⟩⟩,⟨⟨Z399,(R Z1495 u95 95),(R u115 Z2678 115),Z3868⟩,⟨Z785,(R u98 Z1732 98),(R Z2960 u123 123),(R Z3971 u79 79)⟩,⟨Z1023,Z2052,(R u127 Z3254 127),Z4075⟩,⟨Z1225,Z2357,Z3635,Z1225⟩⟩⟩,⟨⟨⟨Z158,(R u18 Z1293 18),Z2381,Z3738⟩,⟨Z622,Z1529,Z2776,(R Z3913 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z3015,Z4000⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3460,Z4125⟩⟩,⟨⟨(R u65 Z239 65),(R u91 (R u75 Z1375 75) 91),(R (R Z2487 u108 108) u128 128),Z3794⟩,⟨(R (R Z667 u73 73) u79 79),Z1551,(R (R Z2881 u55 55) u64 64),(R Z3933 u76 76)⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4024⟩,⟨(R Z1176 u95 95),Z2236,Z3517,Z4145⟩⟩,⟨⟨(R u39 Z319 39),(R Z1446 u76 76),(R u115 Z2630 115),Z3831⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u59 Z2926 59),(R Z3956 u117 117)⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3211,(R Z4060 u117 117)⟩,⟨Z1210,(R Z2328 u111 111),Z3596,Z4166⟩⟩,⟨⟨Z404,Z1500,(R u115 Z2682 115),Z3877⟩,⟨Z789,(R u98 Z1739 98),Z2965,(R (R Z3976 u79 79) u117 117)⟩,⟨Z1044,Z2056,Z3319,Z4083⟩,⟨Z1229,Z2362,Z3642,Z1229⟩⟩⟩,⟨⟨⟨Z194,(R u18 Z1303 18),Z2453,Z3758⟩,⟨Z630,Z1534,Z2794,Z3917⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59),Z4009⟩,⟨(R u82 Z1115 82),(R u34 Z2132 34),Z3465,Z4130⟩⟩,⟨⟨Z281,Z1406,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z694,(R (R Z1628 u31 31) u64 64),Z2901,(R Z3938 u76 76)⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R u127 Z3151 127),(R Z4029 u117 117)⟩,⟨(R Z1181 u95 95),Z2276,Z3540,Z4149⟩⟩,⟨⟨(R (R (R Z351 u67 67) u79 79) u103 103),(R (R Z1470 u31 31) u61 61),(R (R u115 Z2642 115) u123 123),Z3852⟩,⟨Z777,(R u98 (R u65 Z1689 65) 98),Z2944,Z3960⟩,⟨(R u82 Z998 82),(R u39 Z2014 39),Z3222,Z4064⟩,⟨Z1214,Z2332,Z3614,Z1214⟩⟩,⟨⟨(R u1 Z424 1),Z1504,Z2699,(R Z3895 u76 76)⟩,⟨Z794,Z1746,Z2977,(R Z3980 u79 79)⟩,⟨Z1057,(R Z2060 u103 103),Z3328,Z4090⟩,⟨Z1233,Z2367,Z3663,Z1233⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
