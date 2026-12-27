import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2573549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7315267629) (lf 14430150867) (lf 3293509)) (node (lf 113811198697607) (lf 828762948696850582) (lf 15101305045) (lf 12482723875)) (node (lf 7969822190145161576596) (lf 4362592315) (lf 132506789404841) (lf 14362001475)) (node (lf 123708011454617) (lf 113813212455051) (lf 1892535) (lf 123708011454617))) (node (node (lf 11208351879) (lf 11745444006) (lf 16443482325) (lf 83572547584016)) (node (lf 5570224147) (lf 106115288719513) (lf 4722803383716721393744) (lf 102266258800686)) (node (lf 12550627467) (lf 106115557171361) (lf 16175177933) (lf 15369683030)) (node (lf 1482921) (lf 1695823) (lf 68727732084829) (lf 1482921))) (node (node (lf 5033517067) (lf 32439284424723) (lf 66526963769431) (lf 85772107743256)) (node (lf 99516339658901) (lf 4501284810151336230954) (lf 13060808269526108487714) (lf 113261912113206)) (node (lf 2214780943) (lf 125358554317000) (lf 4722875450107926020144) (lf 16242221170)) (node (lf 127005338427527) (lf 1712209) (lf 909375) (lf 127005338427527))) (node (node (lf 112711552966797) (lf 12685058227) (lf 123709622395033) (lf 95667980976156)) (node (lf 118207768879239) (lf 68723570860077) (lf 128108608643271) (lf 15369453626)) (node (lf 6509830161) (lf 7047028807) (lf 16309313715) (lf 6509830161)) (node (lf 32438747504683) (lf 132506252353741) (lf 3350935) (lf 32438747504683)))) (node (node (node (lf 1204363) (lf 15906349229) (lf 16309215443) (lf 3260771)) (node (lf 1187857) (lf 66524279136309) (lf 14832738461) (lf 13825761358)) (node (lf 1269787) (lf 4228341815) (lf 9150634525732254580904) (lf 1015875)) (node (lf 352291) (lf 13893197963) (lf 576527280542384216) (lf 352291))) (node (node (lf 13356032135) (lf 35737416622125) (lf 423386749323591750) (lf 100065222246416)) (node (lf 12013707411) (lf 136902151184565) (lf 123709890961617) (lf 117659421818926)) (node (lf 103914386186381) (lf 12953551008) (lf 7584211047) (lf 136353804124246)) (node (lf 1876149) (lf 4058707078566841499718) (lf 4722929499901061333084) (lf 1876149))) (node (node (lf 10403045515) (lf 100617462112403) (lf 66526963769369) (lf 102264782405656)) (node (lf 1237015) (lf 103916399648939) (lf 860261) (lf 15369420854)) (node (lf 423372451980984334) (lf 118211393167559) (lf 16175169768) (lf 1876092)) (node (lf 3825541159) (lf 53331750412305) (lf 8658067569) (lf 3825541159))) (node (node (lf 3154255887) (lf 16443220149) (lf 14832787659) (lf 113260167282716)) (node (lf 963870385950048390) (lf 68723839311917) (lf 128108608413863) (lf 136351925076026)) (node (lf 35736342732817) (lf 15638012103) (lf 66528306159669) (lf 35736342732817)) (node (lf 10994520700901422022666) (lf 123709085524113) (lf 3309861) (lf 10994520700901422022666)))) (node (node (node (lf 1543626759) (lf 61026049810471) (lf 1744981) (lf 3309929)) (node (lf 114908697043081) (lf 66524279136297) (lf 6510338135) (lf 15436374118)) (node (lf 3959644179) (lf 516151) (lf 15235375275) (lf 15369617486)) (node (lf 1400995) (lf 14027432139) (lf 16712114409) (lf 1400995))) (node (node (lf 110511187370119) (lf 62126769446959) (lf 119311441748167) (lf 117657408552976)) (node (lf 14161207443) (lf 136902151184537) (lf 123709823844560) (lf 126455514972206)) (node (lf 121508719730837) (lf 811075) (lf 7449927727) (lf 131956428636256)) (node (lf 30239724199943) (lf 4058707078016750108686) (lf 1056891) (lf 30239724199943))) (node (node (lf 13624369291) (lf 133603213631667) (lf 136904298930391) (lf 123155503644696)) (node (lf 3691175955) (lf 103366643761306) (lf 1941733) (lf 136351656640566)) (node (lf 2214830105) (lf 118210990497927) (lf 1990771) (lf 15436054630)) (node (lf 12416524455) (lf 132505178595533) (lf 8658034785) (lf 12416524455))) (node (node (lf 3154239495) (lf 279253966913847318) (lf 120960373571738) (lf 126454307012636)) (node (lf 119307280507029) (lf 106115557187741) (lf 15503777959) (lf 123158187999296)) (node (lf 88521223381137) (lf 14027399305) (lf 2040051) (lf 88521223381137)) (node (lf 12550774955) (lf 8265082710607389065360) (lf 3309867) (lf 12550774955)))) (node (node (node (lf 10134560903) (lf 4058562945784431820814) (lf 16443416787) (lf 3309935)) (node (lf 936836693155233928) (lf 66524816023577) (lf 778327) (lf 16644333688)) (node (lf 102814874558603) (lf 4722659250934311747632) (lf 15168258218) (lf 136353267253326)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 1121530463204868280) (lf 10773348927599370633250))) (node (node (lf 900803498022609030) (lf 62126769446929) (lf 14430134423) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 9150449853405299277976) (lf 123709555343520) (lf 11677958190)) (node (lf 8117414157133615939724) (lf 1876169) (lf 62129856946257) (lf 15435874405)) (node (lf 96218610196615) (lf 936862535504150670) (lf 1007727) (lf 96218610196615))) (node (node (lf 95118293049483) (lf 8929043885775664726162) (lf 136904298930389) (lf 133051108442136)) (node (lf 5838921751) (lf 35738222026797) (lf 495453140528414790) (lf 113262180548666)) (node (lf 2214797329) (lf 963883583378350214) (lf 549502383035138098) (lf 136355683172466)) (node (lf 15637881001) (lf 114912858284177) (lf 8657838145) (lf 15637881001))) (node (node (lf 96216999387271) (lf 101717107859607) (lf 1810525) (lf 10469998620)) (node (lf 119309428007061) (lf 106115557073053) (lf 108807456308923179341512744) (lf 133053792796736)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 1990887) (lf 123705863938193)) (node (lf 12550758539) (lf 8855446076609772716176) (lf 3309875) (lf 12550758539))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 118211795902611) (lf 3342661)) (node (lf 783705509597364358) (lf 1515577) (lf 15101305037) (lf 12483584058)) (node (lf 7969822186296669536392) (lf 4362592311) (lf 136905372803273) (lf 15435874371)) (node (lf 123708011454609) (lf 1679563) (lf 1761463) (lf 123708011454609))) (node (node (lf 13355835527) (lf 11745443982) (lf 14832803989) (lf 85771570872336)) (node (lf 3422773267) (lf 136902151184567) (lf 4722803383716721393696) (lf 105564793733166)) (node (lf 837755303000948874) (lf 106115490054304) (lf 16175177901) (lf 126458199326806)) (node (lf 1876137) (lf 61028331806791) (lf 68727732084797) (lf 1876137))) (node (node (lf 10403029131) (lf 63225878470707) (lf 53332287348761) (lf 10939990040)) (node (lf 117108525703317) (lf 4501284810151336230938) (lf 16309346531) (lf 117659958689846)) (node (lf 279240770828025870) (lf 1630279) (lf 4722875450107657584688) (lf 16643981413)) (node (lf 8486285992611741450374) (lf 53331750412365) (lf 778303) (lf 8486285992611741450374))) (node (node (lf 918828891648401546) (lf 12685090997) (lf 136904298930329) (lf 100066027552796)) (node (lf 118209782161559) (lf 68723570860061) (lf 128108608643239) (lf 126456320278586)) (node (lf 6510092321) (lf 7047159881) (lf 1099011914909499570) (lf 6510092321)) (node (lf 25841543503883) (lf 123709085556881) (lf 3178789) (lf 25841543503883)))) (node (node (node (lf 1335435) (lf 1062952877763674252) (lf 14430134419) (lf 3309923)) (node (lf 79724190736521) (lf 35737953558569) (lf 123709890928797) (lf 14362001443)) (node (lf 1946378259) (lf 4228341807) (lf 15906660555) (lf 117661569302606)) (node (lf 417827) (lf 13893197963) (lf 576527280542384184) (lf 417827))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 423386749323591702) (lf 102264245534736)) (node (lf 14161191059) (lf 136901614280857) (lf 123709890961569) (lf 123156980039726)) (node (lf 121508719763613) (lf 12953518240) (lf 7584211023) (lf 14362312790)) (node (lf 1026919682631073954) (lf 3468348217263261270030) (lf 4722929499901061333052) (lf 1026919682631073954))) (node (node (lf 11476787339) (lf 102816485367955) (lf 123709622509781) (lf 105563317338136)) (node (lf 3691192343) (lf 103916399583387) (lf 893029) (lf 126456051843126)) (node (lf 423372451980951566) (lf 127007486189767) (lf 132506990739664) (lf 131956831289446)) (node (lf 3825606697) (lf 62127843434513) (lf 8658067553) (lf 3825606697))) (node (node (lf 5301739535) (lf 1499191) (lf 14832722075) (lf 117658213859356)) (node (lf 1253401) (lf 68723839311901) (lf 15504007367) (lf 12483264570)) (node (lf 35736342700049) (lf 13490512009) (lf 136905641074869) (lf 35736342700049)) (node (lf 102816082665643) (lf 132505178546321) (lf 3326245) (lf 102816082665643)))) (node (node (node (lf 2617368583) (lf 61026049777679) (lf 6241853525) (lf 3342697)) (node (lf 720655664502898824) (lf 66524279136281) (lf 6510338127) (lf 16107462768)) (node (lf 3959644171) (lf 516143) (lf 15839543498) (lf 126457662455886)) (node (lf 1466531) (lf 14832738507) (lf 16712016089) (lf 1466531))) (node (node (lf 92919001391241) (lf 62125695688721) (lf 14564384979) (lf 123154966773776)) (node (lf 12013756563) (lf 136901614182553) (lf 1013430876934635680) (lf 131953073193006)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 7449731119) (lf 133055940280416)) (node (lf 56628540203047) (lf 114912858300615) (lf 1056879) (lf 56628540203047))) (node (node (lf 13624500363) (lf 133602945163411) (lf 123709622509721) (lf 15369175064)) (node (lf 5838659603) (lf 102816283967642) (lf 2007269) (lf 12214829110)) (node (lf 2214830097) (lf 127008023109831) (lf 549502933931933778) (lf 133057014022256)) (node (lf 11342766217) (lf 114912858316945) (lf 8658034753) (lf 11342766217))) (node (node (lf 5301985295) (lf 279253416822489110) (lf 14765670554) (lf 131951865233436)) (node (lf 101715094462601) (lf 103916399665309) (lf 1044962122311188646) (lf 15369502784)) (node (lf 106113677893785) (lf 15638143177) (lf 2040039) (lf 106113677893785)) (node (lf 102816082649227) (lf 8855378520966094717072) (lf 3211569) (lf 102816082649227)))) (node (node (node (lf 11208302727) (lf 4058562945234340462606) (lf 14295916693) (lf 3252619)) (node (lf 936836693155217544) (lf 106115288719541) (lf 778319) (lf 1015843)) (node (lf 10537361547) (lf 4722659250934311747616) (lf 1941613) (lf 13825441870)) (node (lf 1384611) (lf 14027432077) (lf 8389615731) (lf 1384611))) (node (node (lf 900812294115631238) (lf 91882494582086001678942224) (lf 14430036119) (lf 133050571571216)) (node (lf 1220629) (lf 1531963) (lf 1013430876934635680) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 1745101) (lf 62129856946225) (lf 15436914790)) (node (lf 127005338443943) (lf 114363102478478) (lf 1007711) (lf 127005338443943))) (node (node (lf 112710479093899) (lf 8929061900174174208146) (lf 123709622493337) (lf 136349643374616)) (node (lf 100615582834835) (lf 35738222026781) (lf 495453140528414758) (lf 117660227125306)) (node (lf 4362346521) (lf 1035941177416278150) (lf 16443662547) (lf 16241361010)) (node (lf 15637749897) (lf 132506252353743) (lf 3162371) (lf 15637749897))) (node (node (lf 113809185431687) (lf 12416639143) (lf 68725987057749) (lf 11678277678)) (node (lf 119309428007049) (lf 864795044787683500) (lf 108807751488355205353373736) (lf 136352327729216)) (node (lf 123708011454621) (lf 1663051) (lf 1990871) (lf 123708011454621)) (node (lf 6862972516324592599178) (lf 1728595) (lf 3350935) (lf 6862972516324592599178))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 16309199059) (lf 3342675)) (node (lf 927820697673220230) (lf 35737953558581) (lf 15101304989) (lf 12886237248)) (node (lf 7969822190145161576584) (lf 4362592303) (lf 136905372803241) (lf 16241279043)) (node (lf 1008894837687255184) (lf 13758980235) (lf 1117025763931635894) (lf 1008894837687255184))) (node (node (lf 11208417415) (lf 11745411214) (lf 9003002018649834406036) (lf 10939924496)) (node (lf 10134659219) (lf 101717107875993) (lf 4722803383716721328160) (lf 11677491246)) (node (lf 3394471143134332141588) (lf 12953551032) (lf 15906480301) (lf 131955757547606)) (node (lf 1482925) (lf 61028331806735) (lf 68727732019293) (lf 1482925))) (node (node (lf 11476770955) (lf 92487031319405306755432466) (lf 66526426882073) (lf 95667712540696)) (node (lf 810733705035423890) (lf 4501284810151336165402) (lf 1089997568963535010) (lf 123157516910646)) (node (lf 423355958903881742) (lf 47834058006599) (lf 132507057856721) (lf 16644874360)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 576527829895462974) (lf 8486322021408760414342))) (node (node (lf 918828892453707914) (lf 12416622741) (lf 136903761928345) (lf 102265050841116)) (node (lf 118209782145171) (lf 68723839311925) (lf 15638257863) (lf 131953878499386)) (node (lf 35736342732825) (lf 14027399367) (lf 2007157) (lf 35736342732825)) (node (lf 32438747488267) (lf 132505178579089) (lf 3195173) (lf 32438747488267)))) (node (node (node (lf 1335443) (lf 1433647) (lf 16309182611) (lf 3342691)) (node (lf 114908697059469) (lf 35737953558553) (lf 123709890863261) (lf 14362632278)) (node (lf 1946378251) (lf 516155) (lf 15906660523) (lf 123159127523406)) (node (lf 811043) (lf 1663115) (lf 576527280542253112) (lf 811043))) (node (node (lf 84122371432583) (lf 26941189333009) (lf 423386749323493398) (lf 105562780467216)) (node (lf 10403111059) (lf 106115288604825) (lf 123709890896033) (lf 11677769774)) (node (lf 103914386137229) (lf 581699) (lf 7584210991) (lf 15369764960)) (node (lf 1368103) (lf 4058707078566841499662) (lf 4722929499901061201980) (lf 1368103))) (node (node (lf 13624270987) (lf 133603213615283) (lf 119311441764505) (lf 113259898847256)) (node (lf 5838675991) (lf 103366643826858) (lf 1876195) (lf 131953610063926)) (node (lf 423372451578298382) (lf 113812943986823) (lf 16175169744) (lf 133056342933606)) (node (lf 7046832169) (lf 62128917192721) (lf 8658067521) (lf 7046832169))) (node (node (lf 43433863553039) (lf 279253966913945638) (lf 14161633435) (lf 123155772080156)) (node (lf 84122774184073) (lf 106115557187765) (lf 15504007335) (lf 113262583201856)) (node (lf 53330676293657) (lf 14564335817) (lf 1103514964915290292) (lf 53330676293657)) (node (lf 11745468587) (lf 132506252353681) (lf 3309863) (lf 11745468587)))) (node (node (node (lf 2617434119) (lf 2287612463763440320526) (lf 14564368595) (lf 3244397)) (node (lf 7674566190327676371080) (lf 66524816023605) (lf 794719) (lf 16241279011)) (node (lf 102814874558611) (lf 1581121) (lf 15839543466) (lf 131955220676686)) (node (lf 1859747) (lf 15906480331) (lf 16712016057) (lf 1859747))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 14564384967) (lf 15369109520)) (node (lf 14161240211) (lf 9150449853405433594024) (lf 123709823844512) (lf 133052584837166)) (node (lf 8117288054694580748428) (lf 1679561) (lf 13503521126143398363182) (lf 136354475212896)) (node (lf 88859811084653856798556166) (lf 114912858300559) (lf 1056863) (lf 88859811084653856798556166))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 119311441666201) (lf 126454038577176)) (node (lf 3691175943) (lf 1548349) (lf 1892455) (lf 105565599039546)) (node (lf 4362346525) (lf 118211393151111) (lf 549502933931933746) (lf 136355548954736)) (node (lf 15637749927) (lf 123709085573321) (lf 8657969249) (lf 15637749927))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 14765605018) (lf 133051376877596)) (node (lf 119309428007063) (lf 103916399599773) (lf 1908841) (lf 126456722931776)) (node (lf 123705863938201) (lf 14564270217) (lf 2040023) (lf 123705863938201)) (node (lf 12550791339) (lf 8855446076609906966672) (lf 3162419) (lf 12550791339)))) (node (node (node (lf 13355786375) (lf 96218744414351) (lf 14832836821) (lf 3187075)) (node (lf 1812127763) (lf 101717107974297) (lf 1843297) (lf 1335420)) (node (lf 12550643867) (lf 4722659250934311682080) (lf 13429734148748914294828) (lf 123159664394326)) (node (lf 1417379) (lf 15906611405) (lf 8389615675) (lf 1417379))) (node (node (lf 5033287691) (lf 1466419) (lf 972895731106496662) (lf 136349106503696)) (node (lf 86321931657363) (lf 67624059232283) (lf 1859683) (lf 105565330604086)) (node (lf 8117414157133615890572) (lf 1876173) (lf 62129856716849) (lf 16108003440)) (node (lf 100617059360903) (lf 114363102445710) (lf 1007679) (lf 100617059360903))) (node (node (lf 95118293082253) (lf 1482805) (lf 136903762026649) (lf 10201563160)) (node (lf 118207768879251) (lf 68723839311931) (lf 495453140528185382) (lf 123157785346106)) (node (lf 6509830169) (lf 1035945575462789254) (lf 16443662515) (lf 16644014200)) (node (lf 1044936279962468488) (lf 123709085573265) (lf 3293443) (lf 1044936279962468488))) (node (node (lf 113811198713999) (lf 100617327796375) (lf 68725987057741) (lf 12214255651)) (node (lf 6789122479188201341064) (lf 851282596235411612) (lf 136905372803303) (lf 12885917760)) (node (lf 106113677861009) (lf 13893214411) (lf 1990839) (lf 106113677861009)) (node (lf 3288703019) (lf 63227757764691) (lf 3195205) (lf 3288703019))))) (node (node (node (node (lf 1335431) (lf 12684992653) (lf 14295916691) (lf 3318163)) (node (lf 927837190347636870) (lf 31339772813337) (lf 14832803997) (lf 13825064995)) (node (lf 7969822190145161560200) (lf 532543) (lf 132506789159081) (lf 16643981379)) (node (lf 319523) (lf 1695947) (lf 2039929) (lf 319523))) (node (node (lf 13355901063) (lf 96218677297294) (lf 1761367) (lf 95667175669776)) (node (lf 10403094675) (lf 106115288703129) (lf 4722803383716452892704) (lf 113261375242286)) (node (lf 103914386186389) (lf 106115490054304) (lf 1080994217999302828) (lf 133055269191766)) (node (lf 1876141) (lf 61028197523471) (lf 68727731888189) (lf 1876141))) (node (node (lf 13624254603) (lf 102816619602099) (lf 66526963769417) (lf 100065759117336)) (node (lf 954862087519248530) (lf 4501284809600976371738) (lf 827491) (lf 12214640694)) (node (lf 423372451980984342) (lf 56630687948871) (lf 132506990739664) (lf 1015909)) (node (lf 3288670247) (lf 62128917192783) (lf 8658067577) (lf 3288670247))) (node (node (lf 1171471) (lf 12685058197) (lf 9150562459341049888920) (lf 105563585773596)) (node (lf 819738705199775878) (lf 35738221912093) (lf 15638257831) (lf 133053390143546)) (node (lf 53328528777241) (lf 14564270279) (lf 68727597867123) (lf 53328528777241)) (node (lf 10994466657705893576714) (lf 132506252353737) (lf 3227941) (lf 10994466657705893576714)))) (node (node (node (lf 89070240874630) (lf 61026184060943) (lf 1089988771796639890) (lf 3211625)) (node (lf 114909770817679) (lf 66524816023607) (lf 1008927826794610844) (lf 15033720928)) (node (lf 3959660571) (lf 4228309039) (lf 15906463915) (lf 13825253454)) (node (lf 1368227) (lf 7315628109) (lf 576527279736946744) (lf 1368227))) (node (node (lf 92919001325703) (lf 35737416622097) (lf 423386199232135190) (lf 113259361976336)) (node (lf 12013723795) (lf 136902151184553) (lf 123709622460577) (lf 15369355310)) (node (lf 121506572181645) (lf 680003) (lf 7449927759) (lf 126458870415456)) (node (lf 30239724216359) (lf 4058707078566841466894) (lf 4722929499900524331068) (lf 30239724216359))) (node (node (lf 11476885643) (lf 102816619585683) (lf 123709622509769) (lf 117657945423896)) (node (lf 47832447000599) (lf 103366643826842) (lf 1908965) (lf 133053121708086)) (node (lf 1318945) (lf 127008023060679) (lf 16175136976) (lf 136354877866086)) (node (lf 7046897705) (lf 123709085573325) (lf 8658034801) (lf 7046897705))) (node (node (lf 3154239499) (lf 279253966913945622) (lf 14765670602) (lf 15369207836)) (node (lf 101715094462613) (lf 106115557187757) (lf 127008828350631) (lf 117660629778496)) (node (lf 53330676293649) (lf 15638077641) (lf 1117027413064843444) (lf 53330676293649)) (node (lf 102815948431499) (lf 8855446076609906966728) (lf 3244331) (lf 102815948431499)))) (node (node (node (lf 9597689991) (lf 4058562945784431853582) (lf 14832804051) (lf 3285391)) (node (lf 936836693155233932) (lf 66524816023593) (lf 6376054863) (lf 16241680498)) (node (lf 10537361555) (lf 35738222010417) (lf 15839346858) (lf 133054732320846)) (node (lf 368681) (lf 14832771277) (lf 16711884985) (lf 368681))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 14430134471) (lf 126453501706256)) (node (lf 14161436819) (lf 9150418326558640242840) (lf 123709823778976) (lf 136351119769646)) (node (lf 8117414157133615939732) (lf 1745097) (lf 1974385) (lf 15033401440)) (node (lf 100617059377319) (lf 114363102478534) (lf 1056831) (lf 100617059377319))) (node (node (lf 86321394720907) (lf 8929061901273753084066) (lf 136903762043033) (lf 131951596797976)) (node (lf 5838659591) (lf 35738222026805) (lf 61029808136231) (lf 12482797626)) (node (lf 6509830173) (lf 127007486173319) (lf 549502933931802674) (lf 16107143280)) (node (lf 12416524425) (lf 132505178595529) (lf 8657969217) (lf 12416524425))) (node (node (lf 113809185431691) (lf 12416639155) (lf 14094516378) (lf 136349911810076)) (node (lf 101715094446217) (lf 106115557138589) (lf 66528037642343) (lf 131954281152576)) (node (lf 106113677893777) (lf 15638012041) (lf 2039991) (lf 106113677893777)) (node (lf 11745452171) (lf 8855446076609906933904) (lf 3277107) (lf 11745452171)))) (node (node (node (lf 10134610055) (lf 96218677297294) (lf 14564368533) (lf 3219847)) (node (lf 3422740499) (lf 106115288719529) (lf 53332555800609) (lf 100067235512366)) (node (lf 12550627475) (lf 4722659250934043246624) (lf 13429788191944442740780) (lf 14362124374)) (node (lf 1417385) (lf 14832738445) (lf 8255332411) (lf 1417385))) (node (node (lf 2885902347) (lf 32439284441139) (lf 1777753) (lf 9664692240)) (node (lf 117108257235091) (lf 67623924949019) (lf 13060754226330580041762) (lf 12214362166)) (node (lf 2214813711) (lf 1876181) (lf 4722875450107926216784) (lf 16241279077)) (node (lf 127005875364007) (lf 113813011087502) (lf 909407) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 12416622771) (lf 136904298930377) (lf 10940022812)) (node (lf 100615582834823) (lf 68723570860085) (lf 495452590436827174) (lf 12483076154)) (node (lf 4362346513) (lf 1646665) (lf 16309313747) (lf 4362346513)) (node (lf 1400875) (lf 132505178595473) (lf 3326211) (lf 1400875))) (node (node (lf 113811198697611) (lf 12282290327) (lf 68725987057693) (lf 12215148598)) (node (lf 7969714099905612644488) (lf 864795044384964764) (lf 132506789404873) (lf 13825065027)) (node (lf 123705863905425) (lf 13893214411) (lf 1892567) (lf 123705863905425)) (node (lf 7315234859) (lf 12470512450370236071954) (lf 3227973) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d7e31982330d55 0x1d8611982390d45 0x1d8431382310c59 0x14a429587128ec3) (w 0x1d961b683408ec7 0x1d9e1df83650775 0x1ac23b4c7610a85 0x1aca3b5c74b0a5a)) (q (w 0x1dae3b585290a62 0xc7a3b6c069042d 0x13dc39a476f845e 0x112432a47718e5e) (w 0x1dd602580828ee7 0x1f43bbc3d30775 0x1d3c3b9872e8ef3 0x1dee11c831e8ee7))) (q (q (w 0x16223bec4550681 0xa6418f477f89ee 0x1e0e24a84a68f03 0xc1c0a5478582c6) (w 0x1e2629485c48f0f 0x1e2e181828f04d9 0x1d923c6c38708dd 0x1e461de878f8722)) (q (w 0x1e4e1e983d90681 0x147c2ff861b0c29 0x7d4113451f8666 0x1e560ef82d08bff) (w 0xc7a3cbc3c1094d 0xb6c33947998462 0x1e7627a85888f37 0x1af2185c30b0d45)))) (q (q (q (w 0x1e441df479f8622 0x1da627b87688f23 0x1e860b1815f0c65 0x1e8e18283010d41) (w 0x3a3d2c441094d 0x17d23d3c19304aa 0x13a428445f58c3a 0xb7418c47a986d2)) (q (w 0x1eae27b858e8633 0xd941ad83d10681 0x88c02685168f5b 0x1ec6065814a8f5f) (w 0xc6a3d9c31102ba 0x172c0b187b585ba 0x1ee61c386688f6f 0x1e3a3ddc3db0a8d))) (q (q (w 0x11cc25a84b7082a 0xc1c18e47bd88ea 0x1bf417886ea8f7f 0x1f0e15381aa8f83) (w 0x12e23e2c4610971 0x1a3400747c787b6 0x1f2e180831c8f93 0x3a3e6c3e70971)) (q (w 0x1cda3e7c1170236 0x1a0c3e747d18b9a 0x1a7400747d3823a 0x1f5e342800e8fab) (w 0x3a3ecc68f001d 0xf541a046838d06 0x1f761a983b68fb7 0x1f0a3edc4830fb5))))) (q (q (q (q (w 0x11343be47c3855a 0x1f7e0df82208efb 0x1bb43f0c3cf0681 0x126438547e38de6) (w 0x1f9e24c86ee8fcb 0x3a3f2c49b0fc9 0xa3c394467f8cfe 0x1b423f4c6ef0d86)) (q (w 0x1fae36286c30882 0x1b14378828f0e69 0x1fbe24083408fdb 0x6aa3f8c59b0b59) (w 0x6aa346c7210d1a 0x17aa34ec7490d3a 0x11ca2f0c1990bc2 0x48416845eb8162))) (q (q (w 0x1fd60fa82208fe7 0x12923fbc4c30a29 0x171c37d47f98922 0xf6c3ab47fb8b9a) (w 0x171c39a47fd8e36 0x172432b47ff8b96 0x4c406348018cba 0x1aa2401c2670846)) (q (w 0x13404148058932 0x1c82403c3bd076e 0x29440148098932 0x202e18686a09007) (w 0x126c353480d8626 0xb7416d8678901f 0x20462cd85c485b7 0x204e33082eb0d71)))) (q (q (q (w 0x1a8a40ac5330dd9 0x88240bc3070626 0x20661ed854d040a 0x1ca240dc49b0e31) (w 0x19ec007481d8932 0x1c2c2978722903f 0x1a26344800e9043 0x208e24c84950e39)) (q (w 0x88a412c4890269 0x862413c07f03e6 0x1eb42a748298626 0x70e0c781c28f5b) (w 0x1422415c1d50a9d 0x20b62a6854906de 0x19c2417c1b70449 0x153a418c6e3021e))) (q (q (w 0x1ada419c36d06e6 0x145a41ac6a90882 0x149a41bc2030412 0xfe241cc4d10732) (w 0x163241dc3370676 0xd5c1de483d8ace 0x2106175831a907f 0x210e0cf81a5056d)) (q (w 0x21162e185b50edd 0x24a423c2430585 0x10f2022c0450096 0x69415a48498802) (w 0x1df421e484b833e 0x213e224858c909b 0xefa428c2430aa9 0x107421e485386aa)))))) (q (q (q (q (q (w 0x215e0ec837890ab 0x1d3242cc26305f9 0x1c9a42dc57f0af6 0x216e42d87230af2) (w 0x217612f8263059d 0x86a42fc24304e5 0x170c136486183be 0x178c30e85da90c7)) (q (w 0x162a2edc1990002 0xed42a7461d89ea 0x159c2b9872890cb 0x219e42d872b0e46) (w 0x1ca2434c3750075 0x1c8a435c74f0afe 0x21ac436c5730aea 0x15c42ba872690d7))) (q (q (w 0x1d642bd872890df 0x15f4393487190de 0x15ec36748738d86 0xd72439c8730b06) (w 0x90c438487586ca 0x21de13882730526 0x16b2427c293109d 0x159c2ab48798ace)) (q (w 0x21ee12182c08aaf 0xeea43ec29304e1 0xe2443ac3bf10ea 0x88c0ef82c490ff) (w 0x220e0a7831a9103 0x123a442c7e90635 0x16d43da4887882e 0xa3c32d48898b86)))) (q (q (q (w 0xbf4192488b851a 0x223e0cf81a1111b 0x224634f828f0d45 0x16b2449c2930b19) (w 0x2040fd489588fe 0x1f3e025811d0f9e 0x149c44bc3d70681 0x10dc200839d076e)) (q (w 0x3a44cc47708ea 0x86a44dc01f015a 0x11e42d4489d8366 0x228621b846f113f) (w 0x1312451c2e30b59 0x1462452c195099a 0xefa453c04f00a2 0x159c39948a9870e))) (q (q (w 0x22ae2ba857b0e6a 0x22ac2dd85b51141 0xe1c289851b0e6e 0x15ec452849b0e1a) (w 0x2286411857f092a 0xd04200885508dd 0x226c1cc883907ae 0x81445083bf076e)) (q (w 0x229c1c385190a26 0x15ec24d88a50e1a 0x1cb434788230afe 0x81444c468f892a) (w 0x22941c385190a26 0xfc242ac57f0af6 0x22662a4854d06de 0x1a3c42a849b0e19))))) (q (q (q (q (w 0x1462347c4950e5a 0x208a450c04b009a 0xa3c18f468f8d1e 0x22ae01482249047) (w 0x1502456c1f50445 0x90c13648af8462 0x15dc2ba86c29163 0x156612185589167)) (q (w 0x131245ac51b0a81 0x131245bc5730ae2 0x11da45cc57d0b02 0x227245dc11f0816) (w 0x86245ec5c30b7e 0x32c13748bf8366 0x10f2461c2931183 0x9ba462c77d01ba))) (q (q (w 0x32413848c78486 0x47c23948c9887a 0x233610182229197 0xc92467c40508dd) (w 0xb5418e48d1853e 0x1f6e24087da91a7 0x12c246ac4b50972 0xe1c23b48d787b6)) (q (w 0x163e27a858e91b3 0x1dee2e185b50ef5 0x236e1b5836903b9 0x1bea46ec5650b15) (w 0xdf41a048df8526 0x1bb2470c44b089e 0x125437848e38936 0x239e204847691cb)))) (q (q (q (w 0x1f8a474c353077d 0xd023f1c6ed07aa 0x120c23748eb8906 0x23be171866691db) (w 0xd02478c4f70b15 0xd241db48f3883a 0x23de37687e311eb 0xd02451c5671145)) (q (w 0x153247cc44b089e 0x117c1a048fb87b6 0x23fe2b3855291fb 0x11ca480c8f90879) (w 0xae2481c2d3016e 0xe4c23942b9833e 0x241e28d85a8920b 0x1da437b49098a8e))) (q (q (w 0x238e1c388e28ed3 0x1bcc1a0849b11ed 0xe6428948f791c6 0x10cc25888a51217) (w 0x23dc47184090afe 0x1f9c471846f0802 0x105c48048f791ca 0x1a3c1cb86f30fc6)) (q (w 0x238c37683b711ee 0x23aa47bc7e70936 0x1f9c1a4890d8902 0x23dc379849b0dda) (w 0x12c421a87e6921f 0x1f9a21ac8f7121e 0x23dc471846f086e 0x10dc1cb87ee886f))))))) (q (q (q (q (q (q (w 0x23dc379843506ca 0xa0c137443591ca 0x238e1c68476886f 0x1da2472c38d08e9) (w 0x16fc2da83dd07b6 0x8342ba86fb0d1e 0x1da61e0857f0dea 0x1da447bc387076d)) (q (w 0x10d421d849b0dda 0x11dc03f889a8ed3 0x126c3768387077e 0x10ec21c87690d46) (w 0x10d63f384350d0a 0xca221cc3d50fc1 0xeda21dc8390412 0x190c007468587b6))) (q (q (w 0xcac13183288c87 0x8fc12085da8ed3 0x15be134856e8483 0x16602c82f90265) (w 0xd020cdc19b001d 0xdbc1a045db87ce 0x12e41cb84b48fc3 0xcd419d84670fcf)) (q (w 0x226e11982189073 0x944169490f8c62 0x12dc1b684b484a3 0x1a9c24b86a89223) (w 0x245646d835c9227 0xde0d180370681 0x245e2e585d90df9 0x128a48cc3cd094d)))) (q (q (q (w 0x246e2dd85b10886 0x51a482c90508ed 0x229248ec499019a 0xf8c25b44ef89de) (w 0x15fc262491f8306 0x43c48e44c58af6 0x21062e688409243 0xfca491c5d30635)) (q (w 0xcdc25884b502f2 0x175c2e249258676 0x144628882d2924f 0x24a629583c70759) (w 0xc9a495c30d028d 0x116c1a0492d82e6 0x116447e492f88c2 0x176e1f085da91fb))) (q (q (w 0x51a498c06b0291 0x1902499c30d021e 0xeea49ac62102a6 0x171249bc0510092) (w 0x1dac2e249398a66 0x24f61c685189277 0x191449fc0cf0859 0x250e035814a9283)) (q (w 0x1ae24a2c06b0f0d 0x36421649478b8e 0xc4406c81469293 0x25360fc82509297) (w 0x128a4a7c3c5094d 0x11e425149518892 0x25560ab866092a7 0x55c4abc47f0945))))) (q (q (q (q (w 0x14bc2e249598cc2 0x24b24aec6b112b7 0x180c199495f85e2 0x25862ce85c48c07) (w 0x128a0ebc1d70655 0x255623c848712aa 0x1aca4b1c3110d3d 0x13dc26c477f8efe)) (q (w 0x259635886b30ed6 0x1362460c3111181 0xe40ee44d9897a 0x259e06c814a8073) (w 0x604313881700d6 0x1a9c25a814f02fe 0x1f0e3e1832a92d3 0xea23bfc77f0d61))) (q (q (w 0x2104330496b868e 0x25be149826e92db 0x1aac4b4c9690c89 0x25c621f8835088a) (w 0x25964b283470d4d 0x25ce1dd8023076d 0x224a4bac3c10941 0xf6c4b94977888a)) (q (w 0x25ee0c0832692f3 0x1aac347883512a9 0x15c42bd846f0902 0x10fc222896892ab) (w 0x25f64a4869e92d3 0x25f24bfc6a9106a 0x25fc355848112d2 0xe1c3538913068e)))) (q (q (q (w 0x1a7c35486b712aa 0x1ac42be857b0ae2 0x15c435b49558af2 0xd724aac955128e) (w 0x11ba4bec3b712e6 0x25541a0839d072a 0xd1c21449558d5e 0x11fc0ab84a49303)) (q (w 0xe741cc84b09307 0x261e0bf8644930b 0x19124c4c4050681 0x58c0ae86a30f86) (w 0x19ee357867b029e 0x26023e1c8350945 0x25f4353891312e2 0x1ac41ca839d0732))) (q (q (w 0x19124b8c6b70d52 0x1a7c44882930302 0x1abc4b889889123 0x1a7c2bc895507f6) (w 0x25562b8857b0afa 0x25f24b8c0cb028d 0xd0421c898186fe 0x23b61c188ec9317)) (q (w 0x25f2300c6010665 0x59418d497592ea 0x173c2c441658532 0x10fc251498d89ee) (w 0x26460908476931f 0x264e27b84450b11 0x1aaa4cac181102d 0x1aa4248878d0902)))))) (q (q (q (q (q (w 0x26660cf882c932f 0x25224cdc6af0cf6 0x12044b4899d868e 0x15c435b857d0d3e) (w 0x1ac42bd86a90d4e 0x11bc1bd83a892d3 0x12dc20e84b8933f 0x268e240878c9343)) (q (w 0xbc4167496992d2 0x15c41a3897e934b 0x15f4358857b0d52 0xe1c23c897492ff) (w 0x20d44bf86a70f1a 0x15ec2b889690d56 0xe5c4be896492d3 0xe0c289846f097a))) (q (q (w 0x11ba4b2c6a90d62 0x25942a68391072e 0x255435789690682 0x25962b886b70af6) (w 0x1a3c48989971315 0x251c2bd89650d5e 0x25962bc85710d6e 0x17124b4c183102d)) (q (w 0xa8c40b49758b92 0xc7a4bfc3110d3e 0x1ac313498b851a 0x96e0c9825a934f) (w 0x9622b6c4d30ad9 0x6440fd42598326 0x7160c781c483f7 0x95a3d4c4cf0f51)))) (q (q (q (w 0x134429342578326 0x142626785088a4f 0x22e245bc195116d 0x10842b748b9832a) (w 0x13160ca84c48adf 0x13e20f3c18903cd 0x17643c244f98992 0x7a60c481e88f0b)) (q (w 0x912264c4c909f5 0x132c28e42458316 0xffe19783fe89f7 0x12fa0dac1870369) (w 0x63426044bf831a 0x147624a87b28983 0xc623d9c5d1109d 0x175448c43198602))) (q (q (w 0x1f3e0c887ce909f 0x2492184c30910ed 0xc1c3db49198916 0x230e18888c28f6f) (w 0x10b2137c31104dd 0xc3449049258922 0x26a62ec84a29243 0x51a4d5c49b1261)) (q (w 0x110c49f49ad892a 0x26c6407814a935f 0x24d9c8050295 0x177c00045dd8bba) (w 0x177e2f181988003 0x6622f1c5e50331 0x17a40cc45e58bce 0xcce2fe83328333))))) (q (q (q (q (w 0x178a29ac6190a69 0x187c19945e38c3e 0x179630d85e48667 0x17722f3c6170c11) (w 0x181c30045dd8c0e 0x62fd80008bd3 0x3a0c7c18f001d 0x6440074195832a)) (q (w 0x64e0c9800e8323 0x3a0cec19d001d 0x1a5c00745fb8d22 0x1806349800e8bfb) (w 0x3a303c65f001d 0x189400746098d32 0x1e00381aa801f 0x6aa005c00b0355))) (q (q (w 0xcc425f400d801a 0x12fe19884c08357 0x12fa0d5c4c70355 0x7543d444bf898e) (w 0x131e269856e8983 0x252a18cc5cd0631 0x124c49444d38932 0x185e0a889208adf)) (q (w 0x252230cc1611355 0x1abc4c4461b8932 0xe0c289461f92ca 0x255430f855f0c4b) (w 0x1c0c9465f92ca 0xe742a646918016 0x1a5e16e87ca8d27 0x189c06c806b1365)))) (q (q (q (w 0x1ea606c826e8d33 0x17823e5c2990635 0x204c18e492185d2 0xbe419449298ec2) (w 0xfb44d383ac9293 0x1d843c0494b8782 0x5e425b47818c8a 0x259624683e312ab)) (q (w 0x207a4c4c2eb0639 0x269e005800d000e 0x10ac08483fb08e5 0x26d615086449367) (w 0x269a4dbc2930b15 0x26e635782a9055e 0x10aa3f7c6af0fdd 0x26ee222842b819a))) (q (q (w 0x26fe0ba89bd8c8a 0x1a8a4e0c9710d3d 0x1e060bd81750f02 0x14644e1c2050a4d) (w 0x14ac2e249c58a26 0x1dfe2b3877e938f 0x20f24e4c021031d 0x1ae24e5c6b90532)) (q (w 0x11d23bfc5810efe 0x11143bf49cd870e 0x265432285830d52 0x197c35a84b512c6) (w 0x1604358477f8fde 0x159c188869f131a 0x27462b3898c939f 0x1acc35b89cf0d69)))))))) (q (q (q (q (q (q (q (w 0x197c3bf843f0d72 0xfec214477f8d6e 0x1aa42228347133e 0x26541e086450b06) (w 0x235c25a84b10d4e 0x258c2c086b10b82 0xf6c4b586a6933f 0x1ac42e084b70782)) (q (w 0x11bc1bd89630b02 0x516035814492d7 0x3340a2878d0d4d 0x25ac0a789690c4e) (w 0x1aa423986450212 0x267c225841508b6 0x1fbc35783410efe 0x53c4c441458d6e))) (q (q (w 0x1d84330877f8d72 0x6040bf81750d46 0x25a635984450c8a 0x5fc32285831381) (w 0x12d40a784b107e6 0x11cc084878d0fde 0x1fbc35783410802 0x3344d9891c92d7)) (q (w 0x53c1f9817f0c8a 0x12c44b586a912d2 0x1dfa4cfc7ef096a 0xf740c086a30ec2) (w 0x1e341fd89bf0cc2 0x10ac32247618d66 0x267c3c683fb0ec2 0x12c44b586a912d2)))) (q (q (q (w 0x207a215c7ef096a 0x1d86236893712e6 0x10ae0a2842b0d6d 0xfb4313814f1261) (w 0x235c35384730212 0x1dfe3f784b1096a 0x272a498c1811379 0x21024b4c645088a)) (q (w 0x14bc35885811122 0x1a8c0a7859b0b8a 0x198432f86b51262 0x25a435c86a702ea) (w 0x1dfc1fd89310d46 0x12d446b865f0d6a 0x14bc4a5477f8fde 0x11bc2bf837b0d62))) (q (q (w 0x1a9c3bf86a90802 0xd0421588d70962 0x51435b87ef0d5e 0x1dfe2cf85c48857) (w 0x14ac498c8110d71 0x24724a5c6a70d66 0x1e344a5496982b2 0x1604449869e9297)) (q (w 0x159c2e2852f0d62 0x224e35386b90b36 0xf6c25b814f1239 0x1914084894b1126) (w 0x105422d86a908e6 0x514215843f0896 0x1adc3f786af0682 0xc920a2c65f0d6a))))) (q (q (q (q (w 0x314132842b85da 0x31446e8424818b 0x1ac4448812309ee 0x24042bf8583015a) (w 0x1abc0c0817b100a 0x1acc23783b300a2 0x11cc40784b111ae 0x38440f40c5896a)) (q (w 0x1abc4028901118a 0x191414c877a918b 0x189c06286a3118a 0x235c1ee83b30d66) (w 0x11bc2398051101e 0x14625884b5029e 0x14602884011009 0x112c20a89971225))) (q (q (w 0x1abc1a0814500a2 0x1aca028c6b70fde 0xbbc19440c5938e 0xece2bb8962828b) (w 0x3340a5477b80a2 0x23762cd86b8918b 0x1ac4353852f1261 0xe1c4e249018ae6)) (q (w 0x252e08484d29227 0x235c498c76b1261 0x1ad43bd85731202 0x14422c87ef0cbe) (w 0x15223bdc6af0682 0x15d440247ef8a46 0x1e02028c0510ef6 0x24b23bdc179029e)))) (q (q (q (w 0x1e742a347818542 0x240635789a6900b 0x13ea0e7c1cf09f1 0xd942a344fb8c2a) (w 0xdbc2a4461586d2 0x53c253436f8a9a 0xf40088000925b 0xffc30283af0752)) (q (w 0x46214842d0142 0x183c2c481cf0b19 0x1a94356803d8666 0x159c23e80a18a6e) (w 0x20d433d84a6839f 0x20d40e783c50a46 0x15e435c86b70d6a 0x20120e7c95b0d62))) (q (q (w 0xeaa199c5670782 0x2820a0c42d0282 0x20d425340a18ace 0x11bc1bd81408757) (w 0xd1421483fb0756 0x1aa423c83330142 0x1adc35a847d106a 0x256c35885790d72)) (q (w 0x11ec35c40a1839e 0xf2050c0c50142 0x148431241418ace 0x14bc2bf86b0839f) (w 0x2862e280a10667 0x10a2199c3330b89 0xf141e1814107fa 0x1ae4250852f0746)))))) (q (q (q (q (q (w 0x171435b86a50d5a 0x28605089c70d52 0x1ad429785790d61 0x28619985c50142) (w 0x20d20a0c1630635 0x238a050c0a10666 0x48447243458242 0x28446e86b48757)) (q (w 0x129a1fec5790143 0x267434f43ff878e 0x20d41fe86b10afa 0x25621fec0a10d52) (w 0x98412c4605823a 0x189616982d10c1f 0x2861fe857b0141 0xff60fc811905a1))) (q (q (w 0x1ab623a80b5081d 0xcec241838311da 0x11844498644900b 0x1abc2ed84b1087e) (w 0x176c25b4893866e 0x23962bc895c91c7 0x284355880500a1 0x1adc1d0889292b3)) (q (w 0x224e35a80a10d56 0x11e42d4851b06dd 0x1adc35a85671126 0x24fa449c6b912b2) (w 0x2394449493f868e 0x239649f86b09127 0x592494c9290d45 0x23920b2c6611026)))) (q (q (q (w 0x204e2be869f0af2 0x198435181691251 0x5944c348e58c4e 0x149a0b2c6a311ca) (w 0x1dec0b248e583e2 0x31644980c482cb 0x12e421f84611281 0x15f434f865f07ce)) (q (w 0xf9c41984b08ef7 0x224c242896c9127 0x1adc448814f0cbe 0x28435586b50afa) (w 0x1a8c0c186989123 0xd1c3bd814f1122 0x15f434f85790d62 0x3142cd86b50d52))) (q (q (w 0x1a6605086ab0d72 0x1dee28c88e50a25 0xc9c0828803020d 0xbbc0f882d09007) (w 0x189c03583ae9123 0x1aac25c83c107d2 0x204c32248938142 0xd1c449843f08c2)) (q (w 0x16e435485790d62 0x3142cd86b50cbe 0x31605086ab0d72 0x28435581650d6d) (w 0x59606286990d66 0x189c066806b1361 0x5940c081830c8a 0xe8435480c5029e))))) (q (q (q (q (w 0x12d2050c0a10d56 0x282062c8e30896 0x1ae435a859b0666 0xcce1bd847482cb) (w 0x59234cc0c90295 0x1ac2050c0a10af6 0x596050895b0ae6 0x204e24484870681)) (q (w 0x144c28c839d1385 0x17942f781e69127 0x23961e384a48bdf 0x522494c2a30649) (w 0x1484289493f8212 0x149402781fa9283 0x1e12292c5130a32 0x11741a04959887e))) (q (q (w 0xac4195445d88ca 0x10741cb876488cb 0x256e08782c48ecb 0x11ca356c6ad08dd) (w 0x2cc12c495d822e 0x5924b5c2cd05a2 0x15b20b2c6b511ba 0x5bc252456d84d2)) (q (w 0xcc082496d8d46 0xcdc19d8050930f 0x26761cb8340932f 0x286050857102c9) (w 0x1ab20b2c2ef0649 0x267e48988930676 0x269e3c684150d59 0x26ce1db836712f9)))) (q (q (q (w 0xd044dec4150f19 0xe1c4d9836d0eca 0x22dc2e2876b039e 0x1ae42cd85730aea) (w 0x1ad405086a70d5e 0x27060338148937f 0x7ea4e1c37d0d59 0x178c2f949c5840a)) (q (w 0x1dc40f423b8476 0x10643c645e380f6 0xcec4e144198842 0x267e1c3899e8be7) (w 0x40a2b2c5650b31 0x272e1ae8027003a 0x153a4e0c1091381 0x274e4be89cf8a06))) (q (q (w 0xcd41b4854f1225 0x27561c3897d076e 0x2843538575133d 0x11d24ebc6af116e) (w 0x26e44b649d99026 0x189c1a084190b32 0x275c1ef83d70a8a 0x8144ea83c10732)) (q (w 0x1a9c1c385130a32 0x22dc2ba85730142 0xe6635589bf0d5e 0xe2c28c804b0775) (w 0x26e620e89bc92db 0x25024dec34b076d 0x2d43b0494186fe 0x1d861c3878d08ea))))))) (q (q (q (q (q (q (w 0x1fc205fc0bf0171 0xe1c28949bf8ace 0x1adc2b385a90a36 0x131405086a70d72) (w 0x237435a83990d5e 0x14e42d448dd8d6a 0x19ea29cc5670942 0x58c3518329106e)) (q (w 0x128c0a786a7070e 0xe6446e88350142 0xe4c47943998d56 0x189c20685e291bb) (w 0xf041e684770776 0x167435084a10c0a 0x28435383871276 0xe2c1dd44a18d66))) (q (q (w 0xd342f1881f0717 0xd362f183d9077a 0xd341dd83d30c3d 0x11da1a6c3870bc6) (w 0x1dda302c40d023e 0xe542a3477786fe 0x27561bf83b69277 0x23d244bc3d1112d)) (q (w 0xcd44c048f587ae 0x275e28085489303 0x1f0a4edc25505a5 0x1aac1cc857b0ae2) (w 0x266c291867a8f87 0x20d435c84a10f86 0xe642bc857b0ae2 0x1e5c3b043998d56)))) (q (q (q (w 0x1a9c355839908f2 0x149448944a18142 0x11d408e857f114a 0x198423c8525870e) (w 0x1aac1cc86b908fe 0xefa33dc0a10d4e 0x207c2f1879786ae 0x229405a811b1076)) (q (w 0xe1c4cf84750d5a 0x19ec3e1c7610f1a 0x198423c80a10d4e 0x1ae4355839908fe) (w 0x146429181fa8cf7 0x20d42b988a50a26 0x47408d84010942 0xf441eb84750682))) (q (q (w 0x1abc3b0878d070e 0xe6423f866108f2 0x7ee05086a70d56 0x19ea2c4c5670b11) (w 0x15ec0fdc6b903f6 0x207e206895c8cf7 0x257605089cd0d4d 0x1d841e883d70c3d)) (q (w 0x47435089610ed6 0x128441a857312ba 0x11fc33081fb0cf6 0x1aac05086a70d72) (w 0x189a0fdc39908f2 0x14943e144a1909e 0xe6423c87608a4b 0x149230fc0a10d4e))))) (q (q (q (q (w 0x584313861f07be 0x7ec23c80a10d4e 0xe6435c847f0cc2 0xd3431345258d56) (w 0x1984292881f02c2 0x28435386b908fe 0x1aac1cc81fb08f2 0xd3624284b683f7)) (q (w 0x53c21889c108e1 0xdf425b83b70776 0x265c21c88f90906 0x1abc05086a703f6) (w 0x14961b388f68733 0x20140fd461f80a2 0x265c21c861f0aa2 0x1abc05086a703f6))) (q (q (w 0x120c4e143998732 0x19ee1a588f68c3f 0x12c424180511262 0x1abc4cb84390732) (w 0x1a860fd80a10d4e 0xe1c1db89070c29 0x166c35789970872 0x1a844e786b70ace)) (q (w 0x12c423c848300a2 0x7ec4cb84390732 0x1ae435780a10d4e 0x18561a588a48733) (w 0x1492350c14f1189 0x28435389970872 0xe6435a865f0d5e 0x259c354476183f6)))) (q (q (q (w 0xeec34f834900ce 0x53c1c3857d076e 0x265c21c87610972 0x197c35780a10d4e) (w 0x2860fd83990d6a 0x23f422884830d59 0xe662e586b883f7 0x23f4228865f1009)) (q (w 0x1abc2e586ab08be 0x23f232fc0a10d72 0x251c35b4761879e 0x197e050865f0f87) (w 0x1adc2ba86a10d51 0x1ac0c086450b8e 0x1a8c0c186270d4e 0xe6435586b90b9a))) (q (q (w 0xe6435584b90142 0x26c2350c65f0142 0x1ac2ba86a9019a 0x12d40a781810c8a) (w 0x176c1f684810c4e 0x173435586b30d46 0x1abc35c85cb0b92 0x1a84353865f0142)) (q (w 0x274a32fc0a10f86 0x1acc2b983870aea 0x1ae2350c6b90b92 0x1a841ed86b30b92) (w 0x197c3e183990d56 0xbc440640a18142 0x197e4ab86608733 0xcaa1d9c3b30141)))))) (q (q (q (q (q (w 0xa8c4b146a1925a 0x5dc25046a78142 0x16dc32f84a1829e 0x16ba32fc14f0142) (w 0x12f426d47c388fe 0x20f62db883c903f 0x1a7a496c5b7137d 0x24c6188815d136a)) (q (w 0x251e23f83990cc1 0x189e31383cd0949 0x53c05085b70945 0x266e355832b12bb) (w 0x1124322817d0c4d 0x2842db83b30d6e 0xcac359899b029e 0x112432f43b38d56))) (q (q (w 0xc4434f85770d6e 0x11fc33081730c8a 0x1acc050832b0766 0x128a1d9c6ab0d72) (w 0x189e05085b71262 0x28431389470651 0x197e15089628c4f 0x25fc35b84490c8a)) (q (w 0x2574313c0a10c4e 0x24c635c86ab0766 0x24c423f84a10cc1 0x1aac1d986270d66) (w 0x1a9c35b44a18d72 0x197c32284a10892 0xece35580a10766 0xb42250c95308e9)))) (q (q (q (w 0x77c10b462783e6 0x24c614c86d08d4f 0x14624a3c1f505a5 0x167435d495d8986) (w 0x266e118831c92ff 0x26c608881130001 0x26d614a82e50635 0x177e114822b0bbd)) (q (w 0x2706246848b0681 0x8ae114822b0331 0xb4a3bcc37f0ef1 0x19fa4e1c2d104c2) (w 0x274e364800d0016 0xf2483c567120d 0x1b3201ec47d08f6 0xdcc4eec52b0a9e))) (q (q (w 0x23dc360437386da 0xd9c1b6837313bf 0x274e00389d286e7 0x16262d9843f0b11) (w 0x16224f0c52f0d81 0x1b4c367854f09ea 0x14bc36585730da2 0x277a2c4c8f70d82)) (q (w 0x16242bc86cb0a5e 0x14ac4ea86c08b13 0x277e4dc834093ab 0x1b3429586c113aa) (w 0x162636483730b12 0x1ab24eac0790449 0x1b2c2bc846f0866 0x1b243b2833b0a5e))))) (q (q (q (q (w 0x11ba4f1c5890722 0xd0420a85890eca 0x2796364837313c6 0x19fc08b89830cc5) (w 0x152428584f30382 0x1e741c685bf0b66 0x16cc2b986d10ace 0x1b3429786cb08e6)) (q (w 0x1b14299869f0a56 0x279420a83c1087e 0x14bc36585790d9e 0xdcc4f183410da6) (w 0x1e7636485890eca 0x191c314810912d1 0x24bc1f684730d86 0x1d942e0879d11f2))) (q (q (w 0x105429586cd0b12 0x1b241b989e30682 0x260e0fa82d08f3b 0x1a7a4f1c22f0d2d) (w 0x19fc36680810a5a 0xd0402480b507a2 0xe1c3c684750f22 0x16243b283731372)) (q (w 0x16263ce86c10d92 0xf443c8c5210a99 0x1b2c29486cd0f3b 0x1484270854693cb) (w 0x144a1e8c94107a2 0x130c2f949e789d6 0x267a261c39d06a6 0xdfc4f384c30af2)))) (q (q (q (w 0x16244f283d106a6 0xf461b986c913be 0x3f2261c41d11d5 0x2d423745f384c6) (w 0x15cc36548eb88ea 0x277e1e886c10a5e 0x27761e889dd0d81 0x1a824acc3c112b1)) (q (w 0x16fc2d9858d0506 0x1b3c2b389590d7a 0x14bc365843f0af2 0xf0436989df0da2) (w 0x13941e886c113ba 0x1b0429786cb0b12 0x13942a446a187a2 0x14bc365852b0d9a))) (q (q (w 0x25662c483d10d82 0x23e41ac80231155 0x1a8436289590a42 0x14ac29986cd0d3e) (w 0xdcc2c483d10d82 0x1b244e943738d92 0x16261ee84b687a3 0xc9a350c2ad0655)) (q (w 0xc9a4acc2f7054e 0x17642e249d385ee 0x110c45986d093bb 0xbdc1e848b38892) (w 0x15d428449df85f2 0x2796272836912fa 0x19fa4f3c1d50389 0x8824f4c07b00ee))))))))) (q (q (q (q (q (q (q (q (w 0xbb41e849eb8376 0x2cc16649ed85de 0x81c03149ef85a2 0xf424f8c135026e) (w 0xd024f9c2a7055a 0xf5c1db49f58696 0x27e613082fe93ef 0x26724fdc0af0325)) (q (w 0x267623b8475082e 0xbb412c49fd86ca 0x144a4ffc2d105a6 0x3fa4e2c519138a) (w 0x27f41dd4a0186d6 0xe1c28c49fd877e 0x2816119862a9407 0xfe2503c2311315))) (q (q (w 0x6cc26e43f9872e 0x282e10485269413 0x2644207841708e9 0x283620b840e9323) (w 0x10e2507c1b30e5d 0x12d425c8a118916 0x21f6067887c9427 0x12d43b0c761096d)) (q (w 0xda41ae4a158d1e 0x2866130825a942f 0x286e28a83950a31 0x18ba50ec5c912c1) (w 0x52a50fc07300d2 0x283c3624a2180e6 0xffe2ea83fe941f 0x288e37881610c59)))) (q (q (q (w 0x289636c810f0cd1 0x289e372810f0ce5 0x28a638d89570cd1 0x1d5a515c5230a29) (w 0x172429f4a2d8bae 0x145450582d08a7f 0x1cc3764a0b9436 0x28c62ee85f0945f)) (q (w 0x1d0400580070bf9 0x2c00386829467 0x63c1104a358dc2 0x28de00580070322) (w 0x27221e8c31107a1 0x272611182210092 0x7ac168811f03d6 0xf4451dc2ef1473))) (q (q (w 0x28f615682a70542 0x197e51e83130cbd 0x28f6188830d0d75 0x28d232fc2a10cbe) (w 0xc4c4b14a35801a 0x28fe4f789c892c7 0xb4251bc00d146d 0xc1c3cf4a3f947e)) (q (w 0x290613b82cc8f3f 0x1f5a521c11f05a5 0x7cc0038a45801a 0x23c2523c6f303d6) (w 0x2c5224a498b6e 0x2722522c6f3000e 0x29361698a4b823e 0x1b54523822104ea))))) (q (q (q (q (w 0x1e7c14e82a5060e 0xa7632f830d102e 0x1bba32fc47f1259 0x2dc23b492d8882) (w 0x29461e484a4949f 0xb32185c30b0da9 0x22e413b85150412 0xd1c3774a5383e2)) (q (w 0x13dc40f4a558dea 0x296613182cc94af 0x3fa52dc1d10441 0x97c52c4a5d8062) (w 0x69c291882c94b3 0x1eae3d586f694bf 0x153a185c7a30615 0x7b411047a38bb6))) (q (q (w 0x298e23f89be94c3 0x299615482af000d 0x299e52283051201 0x20f2534c5b70b19) (w 0x12c168483d8892 0x1b0c18786a894d7 0x2641cd806494db 0xc4433f40658126)) (q (w 0x29c60fa851894df 0xbbc1768a5b146d 0xe6e1cd84b694e7 0xcaa53ac3110d89) (w 0x7d452d4a77855e 0x1e7c19489ed14f3 0x1e7c195831112c6 0x29f627b84da94f7)))) (q (q (q (w 0xd0253fc1b913a9 0x8921f1c3e307d2 0x28aa540c01f004a 0x46c23a4a8383da) (w 0x150a543c38d150b 0xcd41fb4a898a5a 0xd407f43f587ea 0x2a2e27e854887ef)) (q (w 0xc92546c5db0961 0xfac1a04a8f84be 0x2a4e08e84729523 0x171254ac3870775) (w 0x1f41dd4a978fca 0x17443ae4a9987ba 0x1bc23ffc7ff0e6e 0x1aaa3e8c9170fa2))) (q (q (w 0x11143244835906a 0x111435449178dd2 0x19142bb85830d6e 0x160c327469f8d3e) (w 0x11143284a9b8c8e 0x110c39a4a9d8882 0x193a54eca9d0cb6 0xcaa54fc71d0892)) (q (w 0xd1c26e4aa1853e 0x2a8e28d85aa89bb 0x2a7654e8a9f0e51 0x2a7e32684430e15) (w 0x2a9632c84430e65 0x1bea553c04b0441 0x24b62bb8583125a 0x8923d7c1f70f5d)))))) (q (q (q (q (q (w 0x24bc3e64aa7954e 0xfb450f4aa9866a 0x5444b84aab87b6 0x2ab6158897a92e3) (w 0x1bba557c3471249 0x11ca558c6c30606 0x12143de4ab388f2 0x12dc2258438956b)) (q (w 0x2ae647c84b8956f 0xb8c55dc10f0585 0x2afe0608106957b 0x2afa560c0730d81) (w 0x130a155c45d0556 0x133445b4ac3889e 0x22e626688b8916f 0x15b2262c4cd0989))) (q (q (w 0x29ec51e456d8842 0x178e03e85e2958b 0x288a4f9c2a113e5 0x5cc4ac47a18f42) (w 0x288e0be86a092b3 0x1a4234bc5cd0d2d 0x171c4df4691801a 0xece34783b2937f)) (q (w 0x259a4dac5c71369 0x69c52949678932 0x23962ea88e494a7 0x281a4d7c491135d) (w 0x67c52f4a078606 0xaae0d482aa94bf 0x271a563c5c70b89 0x12644dd49c78baa)))) (q (q (q (w 0x2b262e685ac9377 0x2252565c5d10f95 0xc1410b4acd8b96 0x262e181898a959f) (w 0x2312180c30112c1 0x174425348c58932 0x7ee22c81fa95a3 0x14e2569c3050f31)) (q (w 0xc444b345398b7e 0x239624988e495ab 0x278a1ffc49307fd 0x69c4cc49e38b9a) (w 0x281e2eb8a069333 0x2b1a56bc261151d 0x124c4e34ac78b36 0x2b2e0b68aca938f))) (q (q (w 0x2b4a180c5cd0601 0x16cc29c4ad38bae 0x13b42b088a48a73 0x1cdc0ab867895b3) (w 0x28d63708a3495b7 0x2b7600180050245 0x2b2256fc3871531 0xe1c4fe4ae185d6)) (q (w 0xa427489e695c7 0x170c2db895689d3 0x1c6c1e4863e95cb 0x188c1e4866895cf) (w 0x2bae14d832495d3 0x160c0428a17076d 0x984140801f0b02 0x28da576c32505fa))))) (q (q (q (q (w 0x2bb2577c29f0536 0x8941108aa70a1e 0x2bc617189be95db 0x81446689291059) (w 0x6fc4178223034e 0xa6c4804929844a 0x13442a44af3853e 0xd1c3a84af5899e)) (q (w 0x16040e14af78e36 0x6fc5304af98342 0x80c3ef899895f7 0x6dc41647df8412) (w 0x15f450c4afd837e 0x2866002801f0502 0x2bfe2de85b71129 0x1372580c04f1391))) (q (q (w 0x267c04244dd89ee 0x1d4427b875c9607 0x2b362b38acc960b 0x2bcc1934b0785c6) (w 0x2c2e23c89be9613 0x2c3628a8a1b0a4d 0x1c005800d0c11 0xc43f4b0f8e8a)) (q (w 0x1c9c2b3872a90ff 0x12456c82d29623 0x29a258ac8a11627 0x6dc3fa4b178892) (w 0x2bbc13c8a609633 0x1e340424b1b95ea 0x4ac17c8a35105e 0x5dc58d832505ee)))) (q (q (q (w 0x2c44a380091502 0x2c7618680ad015e 0x2c7e1868ae50dd5 0x1b742218b1d0cca) (w 0x251c32486db029e 0x36c05680af01ca 0x2c6c57640e5861a 0x15342a7822103da)) (q (w 0x9a41924aed84fe 0x24a44178aef146a 0x12bc2ed8085084a 0x2bd418683db095a) (w 0x5ec0c18aed0306 0x24540894701ca 0x29405880af015a 0x2b44a38a3c814b))) (q (q (w 0x251a052c0a5015e 0xa8c3ef40e5815a 0xcac1948ac515de 0x7ac341492995ea) (w 0x2bbc13c8221154e 0x9e65408af5061a 0x9e419285770fbd 0x2a9a3efc929014a)) (q (w 0x294540868304fe 0x66a576c30d1252 0xbb451b81b7154e 0x9e419287df15da) (w 0x24a40528a8115ea 0xb4c473825884f3 0x2724192804d05da 0x39c0f9829d0446))))))) (q (q (q (q (q (q (w 0x9e451e867f01d2 0x24a41888a81014a 0x15240ea87f4814b 0x16f42db85af0a36) (w 0x1b4c0b9866308fe 0xa7419282d513da 0x24a451e81810d8a 0x1fd451e42798622)) (q (w 0x1f7c01088ac8fbf 0xf6c0c247df947a 0x124168418587be 0x27bc5374a81947a) (w 0x1f7c51e82f11502 0x7544f64a818446 0x23c537854f13de 0x1f7c494831100ea))) (q (q (w 0x28f40fa82230442 0x88c58a822095db 0x27b258aca3d03ea 0x2144f781851056) (w 0x2a045768b1514de 0x1f7c0fa82210446 0x24a41888a3d04f2 0xbbc1768a3684f3)) (q (w 0xc9413a82cc8fbf 0x2bd411081b70fbe 0x6dc140482b84f2 0x2bbc19282c90fbe) (w 0x29457a882b03d6 0x159c551482b84f2 0x1bac37386e915fa 0x16f42db857d0aee)))) (q (q (q (w 0x20ac186827915ea 0x9e413d832505aa 0x2bec102899893db 0x2a0657a899995de) (w 0x15141eb81730071 0x80c28783b705fa 0x15341da85129547 0x28d448a8aa315db)) (q (w 0x80c45c85830492 0x2a0419285810502 0xc34040807d0d06 0x92655382250442) (w 0x245c3328b1f0db9 0x1b6c0be81770306 0xc9450c8583010a 0x2a9c112814f061a))) (q (q (w 0x9e441589ed0492 0x2bd44cc8929014a 0x15dc4f6822104f2 0xc4c48040a584f2) (w 0x20ae05682ce8493 0x24a6052857712c5 0x20344ccc2ed15d5 0x1ae24f6c0a512c6)) (q (w 0x2a0633086ab0cbe 0x2944b1831315e5 0x1a7c4ca88349547 0x2bee18986b0906b) (w 0x1e8a58ac3130d71 0x20144cb80510a0e 0x2bfc35540518346 0x198435a856700a2))))) (q (q (q (q (w 0x16dc2c183130d6e 0xe6416a892912c6 0x15f40528b15064a 0x59412480a512c6) (w 0x1464f680a5101a 0x153413b82050599 0x24a452f424987b6 0x258c0288aa30b02)) (q (w 0x1a7c5344051814a 0xcaa052c96304d6 0x296052829d132a 0x26321ccc57d12c5) (w 0x9ac3598583106a 0x16044b18afb0d6e 0x1adc05282830656 0x29602889630aee))) (q (q (w 0x1ad42b385770d6d 0x258c58a80a50732 0xe662668aee814b 0x1d143a085670e91) (w 0x1f542b38a328d3f 0x1c005800d0c12 0x9ec110469f8d3e 0x15f434f86ab83d6)) (q (w 0x29414d82a3053e 0x29635580a4901b 0x16dc39e88f10e75 0x17ec52486008d57) (w 0x1c005800d0c12 0x20d43558744906b 0xa8c14d828300a2 0x296052880d053e)))) (q (q (q (w 0x1c005800d0329 0x160405246ab899a 0x20361238690814b 0xefa41ac3110cc5) (w 0x28fa455c0811156 0x28f44b1892983ea 0x159c368499585aa 0x27b61578324932f)) (q (w 0xc92524c4af1365 0x293c1674a698552 0x2043cb4a4f823e 0x276e08f89da8f2f) (w 0x27ac0dc88a514de 0xbb41e882210f5e 0x7d428a879f05de 0x7d451f8963147a))) (q (q (w 0x2a8e51e89630a36 0x29ec0c18b130109 0x2c3411182210042 0x28f44b18a3f05de) (w 0x29d2577c79f00a2 0xbc441a8aef0f86 0x26542de85b7147e 0x28f43cf89631546)) (q (w 0x27ac4ed88a48f87 0x20458683d114de 0x28fc11182ef05da 0x28f44b187c3104e) (w 0x21e8c79f00a2 0xf42086c10d0216 0xf464b18a3d03ea 0xb4a3e1c11d08e9)))))) (q (q (q (q (q (w 0xbd416848358242 0x128a4cac2d3101a 0x59c57249db953a 0x28f605682d282cf) (w 0x2632521c24f1485 0xed40424a6f888a 0x4253ac5191142 0xe1c4be4011868e)) (q (w 0x2b960c0832a9547 0x2b92577c1f513d5 0x12ac2cc4ae5855a 0x166c2aa456d8ada) (w 0x296452d86aa95f7 0xc3453d864894b3 0x2c5633d83409627 0x23da58dc4990c9d))) (q (q (w 0xd0458d8b1d8692 0x1a3c32984810906 0x2c6e34786530fb6 0x1932570c56715c1) (w 0x2c6e58d8b1f8936 0x194c005800d0c85 0x642321c653000e 0x1a22590c00d000e)) (q (w 0x1c44006800b000e 0x2c960dc82209647 0x2c9e38981b30d81 0x282594c30d0589) (w 0x167c423480b9016 0x2cae1f28340908f 0x1b0a596caf5146d 0x193a597c64f1182)))) (q (q (q (w 0x2542598c0d90196 0x1a3c39986590ba2 0x3400387d892a3 0x10c0314b338016) (w 0x22c2021c13d026e 0x33436d48b1861a 0x3343614b358c92 0x18ca59bcb310c8e)) (q (w 0x3a59cc15902ba 0x1cb45994b3b8016 0x3400385fa9667 0x28ca59ec73b0016) (w 0xf7c2a74a33801a 0x2d0624d83b0967f 0xec250ec30d1439 0xec6298834700e6))) (q (q (w 0xb0a5a1c0d904e1 0x6cc43e4b45861a 0x183425f84da968f 0xa340ad831a9693) (w 0xb0c01f81e69697 0x6420f3c30d0582 0x1c325a6c0dd01c2 0x1cc4144b4f80e6)) (q (w 0x14c42e24b518a66 0x1e1a5aac72f16a7 0x12344974b5780d2 0x2d6e0ad865496b3) (w 0x2d761a3852f075d 0x153a15cc1a50571 0x176c342834106d2 0x2c442c54b5f8e42))))) (q (q (q (q (w 0x2d8e23d85e896c3 0x24825b2c8210b89 0x267c3f2492185ca 0x11f423d860296cf) (w 0x180e223894e88f7 0xb3a23ec47d16c5 0x65c0da494f8496 0x90c458801503ce)) (q (w 0xa242f04197918e 0x4543e441e78522 0xa4608e89cc8513 0x16743938b1110a1) (w 0x1f454a48518e56 0x1fce0fc87f2939b 0x2a5a41fc07b107d 0xe3c28f4b6380fa))) (q (q (w 0x2da60fb82228a3f 0x8925b5c38711d5 0x25ca5b6c081037a 0xe1c4bc4b6f870e) (w 0x2dce2948a1c96e3 0x248a5bac87b0e4d 0xb7418687290fd2 0xc6a5bbc6ef02c6)) (q (w 0x2de616e85cd061a 0x193a27dc5e509f5 0x1e2439245e59696 0x24bc44184b89697) (w 0x26042f2830d0e42 0x1bbc361830d07b6 0x16741868b650fd2 0x1c9437782dd0b9a)))) (q (q (q (w 0x57c44445e596e6 0x1f941c38a990c62 0x1bbc5bb871d0bca 0x1fa42a8885b0af2) (w 0x1b0c1868b750ae2 0x77c37782dd0b3a 0x220e18685c48bcb 0x179436d48898b3a)) (q (w 0x2dce18681408bcb 0xf6c4be833716bd 0x14841bf851696bf 0x14841c1851696eb) (w 0x2df61b488f696f7 0x1c745bfc38716bd 0x20843928b750f6e 0x154442d85790a52))) (q (q (w 0x153c04089e696eb 0x1c741ed82210446 0xc342e682dd0282 0xc342ce85cd152e) (w 0x18c411c8318952f 0xc043f283871532 0x50438e8a970e4a 0x15e42b887e916ea)) (q (w 0x1bbc16e85cd061a 0x229450188208283 0x6ac4d8860c8633 0x231c1618851002a) (w 0xc3434587010f16 0x1c9c12182dd0b3a 0x1b0c37787290fd2 0x17b42f881969363)))))))) (q (q (q (q (q (q (q (w 0x54068803f0bba 0x9b446382c10586 0x1a2c3808243061a 0x1f9200ac2dd0b3a) (w 0xf7425c4197870e 0x1c9c00a86ee8be3 0x15cc4d840158d86 0x171218cc31909aa)) (q (w 0xc344528519032e 0x524d8c5cd0b3a 0x26c426a85730fd2 0x1bbc10681410632) (w 0x12d424583e2802b 0x259449781418972 0x26c6318866b0633 0x5636d85e50029))) (q (q (w 0x57c0aa89b10e39 0x193c390814f02c6 0xa3c5bc45e582b6 0x103449f84769363) (w 0x21d4033807f0f92 0x15e441083871156 0x24fe2df86db061a 0x1a3254bc2f90d19)) (q (w 0xcac17c8a99855a 0x5ec3de4b758652 0x424087866b090a 0x171c4384b818e42) (w 0x193a5c1c5511112 0x25645ba4b858a3a 0x24fc5c14b7582e6 0xf3c4c04b878db6)))) (q (q (q (w 0x60449788d49713 0x89c0d683089717 0xc2403381428613 0x1b0c18682c503be) (w 0xc3444041438b3a 0x22060d682208613 0x2e2c3278b370285 0x1f942bc8b811712)) (q (w 0x543908b870d1e 0x2e0c36d41438db6 0x1a3c0bd83289707 0xb54171866b1706) (w 0x5436d893f0286 0x24fe2ce8b448287 0x2dd419588cd10b1 0x6b443b4b838652))) (q (q (w 0x2cdc28e8067044a 0x21de361830d0c9e 0xc345ba8abb0cd5 0x1b0c12188770b3a) (w 0x1c745c082c290ef 0x90c2ce830d10ee 0xb0e39386db0d86 0xc945ba8283165d)) (q (w 0x1b6c36187270486 0xb0c16a82e30cd6 0xcec30f42c38db6 0x21de17b8a968c3f) (w 0x216413682031101 0x2206194832b0506 0x50e00a81430585 0x193a161c5790e45))))) (q (q (q (q (w 0x55c0ae866b16ea 0x1e43fb81c4952f 0x80c10486310442 0x2e0c335885902a6) (w 0x2a5c38e8b7515ca 0x1fde0a7832b0652 0x89403e85791041 0x18c4335887703a2)) (q (w 0x1fdc327815902a2 0x1fde0a783290656 0x220636d830d1101 0x22045ba8b37118d) (w 0xc343fb87270486 0xcac14186db0d86 0x1fde00a8143029e 0x16741868b631705))) (q (q (w 0x119439485c70db6 0x54c318814f0fee 0x50c00a8b750cd6 0x22060ef8b288fef) (w 0x7442ce8b810442 0x193c0a8866b10ee 0x2a5c38e86db0fee 0x5419482d50656)) (q (w 0x1fa200ac143029e 0xd942a741438ae2 0x2a5e18086ee8fef 0x2af255dc3cf125d) (w 0x153a55ec59d061a 0x12d2597c37706e2 0x2f40744b63925e 0x2e1e2a8885a9707)))) (q (q (q (w 0x12c25c6c02113cd 0x167c4414b8f8872 0xacc28285989723 0x2e5628187a29727) (w 0x12ea00ac0150e55 0x116425a4b9787c6 0xc34423445991c6 0x12dc22d83e2908f)) (q (w 0x22143774b99896a 0x1d9c1fc83ba9737 0x25ee153897a87f3 0x2e76087830d12e1) (w 0x2d4a5cfc52910d5 0x14c44354ba1861a 0x2ddc5d0886c9747 0x1674354868f0e3a))) (q (q (w 0x2dde39586ef0b9a 0xc343f485e50635 0x2e8637782dd0b9a 0x2e8e2c38ba30d51) (w 0x2a5a5d2c5730e45 0x1b6c3958ba11746 0x179434b4a97802a 0x140c27e8aa2974f)) (q (w 0x1c9431883ed167e 0x1f945d38231045e 0x1b6c5bb8ba1152e 0x1bbc39580150d52) (w 0x137c1b084c8952f 0xe741a0436189b6 0x176a1cec54d1066 0xc344ad44c98902)))))) (q (q (q (q (q (w 0xc3443d885a92b7 0x1cac36d859d0d86 0x21ee00a86a90a62 0x1c9a5bbc38712b9) (w 0x77c1088b771162 0x1c8c36d86c310f6 0x1aa4299870b0a62 0x14c41614211802a)) (q (w 0x2ddc42842c38d52 0x7840f3860d0356 0x1c7c108887b03be 0x1c8c36d86c30d16) (w 0x1aa4299870b0a62 0x216a0f3c729002a 0x2cdc149826f0486 0x14c436181730c9e))) (q (q (w 0x5416142118e52 0x18340d588508587 0x14c4345871f0bc2 0xb7e39582df05c2) (w 0x90c16f81af04d9 0x1b6c18682c30e4e 0x1ca400a86a90d86 0xa0c19342c383ce)) (q (w 0x19ac10882d50586 0x2a5c39581e705c6 0x79e36d80150d52 0x90c108c30d0581) (w 0x545d181e68583 0x1c742e5896083cf 0x1b6c186868f0e56 0xe7425b41e783ce)))) (q (q (q (w 0x19ac0bd89a10972 0x14cc38583db0e42 0xb0e354852d0e4a 0xb8c16fc10f108d) (w 0x15e4393872b0586 0x1aa436185310e46 0xb862ce8b288587 0x1b6c54b81e71702)) (q (w 0xb0c44448518e56 0x1cac39485c7002a 0x21ee0f38a970db6 0x12dc25a89b90871) (w 0x5ec43d87e5090a 0x1c8442882e30cd6 0x79c54b872b0db6 0x21ee2e3888890a3))) (q (q (w 0x6cc5af8a7d0e49 0x14643918b89097a 0x21ec3f2819712ba 0x1b0c394885103be) (w 0x79c161872b0d52 0x214636d8015152e 0x1b0c10d81b31749 0x17c44b288fc92c3)) (q (w 0x1cc034870b0c62 0xb8c335817b12c2 0x16741868721058a 0xe4c47e42c59702) (w 0xf742f883bb096e 0x120c47e49618306 0x60c2f88a1514fb 0x5ec2428a1496ef))))) (q (q (q (q (w 0x184c25f8360942b 0x8b45d285e10c1a 0x1544345871f0432 0x6bc12042198b0e) (w 0x6be0f081e50362 0x141429187690d19 0x60c1f6854f0a9a 0x1c940d782190c62)) (q (w 0x1c0411f85c50b92 0x1b0c186868b0e3e 0x24fa0d7c1e10b3a 0x2cda0d7c1af1702) (w 0x6bc16a814d155a 0x21441628b81061a 0x1cac54b81e70586 0x6be00a86a90db6))) (q (q (w 0x1a438589610c61 0x6c6390806700e6 0x6cc5af889b0e49 0x257431887231712) (w 0x6bc3f2819716ee 0x214416281df0362 0x1aa4361830d0e42 0x2a5c0f382c30e56)) (q (w 0xb1a0d7c6db002a 0x1cac2ce830d1702 0x78639386c30486 0x2bea0f2c87b0e55) (w 0x7940cb8519097a 0x1c9c121872b1622 0x866444872a83cb 0x12d425c84230bb5)))) (q (q (q (w 0x53c23182b10202 0x5340a480c9166e 0x17243928b810e42 0x6c4395830d0432) (w 0x1b0c0ef81e50e52 0x6c635482c303c2 0x2e0433582e3108d 0x1ca40d887e5142a)) (q (w 0x1c9c0f081df03ca 0x1c840f382c3035e 0x1cac00a86c30db6 0xaa41934015952e) (w 0x6c647e87cc835f 0x23f20f0c8fd0971 0x79625b84b9091a 0x15520f3c5d916e5))) (q (q (w 0x182c0cc81ab0ad2 0x1c403785dc8357 0x1c61f684b680df 0xe7210cc1830b11) (w 0xf6c2a7422d883a 0xb740f3871c847f 0x16744ee41e78db6 0x79e0f3872a8483)) (q (w 0x902161c57d0029 0x13c4fe4241861a 0x26fa162c5191142 0xd8639486db05ba) (w 0x26e406189cb1151 0x1ab423a87cf066e 0x1c941c38a830a32 0x1c8c45288210a52))))))) (q (q (q (q (q (q (w 0x11e423f866b0b02 0x5438e872706c2 0x22a400b810286c3 0x46c3e4835701be) (w 0x11d447589b90186 0x11fc33583870d5a 0x1c8c38589bf08f2 0xd8435485310a66)) (q (w 0x1c7434780150482 0x1c9c39486db05ba 0xa0c14c864f0586 0x15dc395872903ce) (w 0xf9454841e7802a 0x79e0f386ee8483 0x153a161cafd0441 0x2a221b0c4ff07d6))) (q (q (w 0x26045bf439d89ee 0xc345b281e707b6 0x1b6c39585cd0b3a 0x16741868b4b0dde) (w 0x1bbc36d872b0b9a 0x15a600a85810e46 0x20140cb8b5f0fc9 0x2d9c00a857d03ce)) (q (w 0x15a400a857d114a 0x25520f3c0150b02 0x16043914569890a 0x182e28383408b13) (w 0x12e2306c8fd0969 0x2e62309c4b714fa 0x179437747cf82fe 0x21461b880fe8bcb)))) (q (q (q (w 0x21ee33a85670cf1 0x198a49fc28f0635 0xf243fc4955851e 0x1fe625184410e32) (w 0x208a3c5c23d0f15 0x4744ca495d845e 0xb4c10182fe92c3 0x11044ab4995859e)) (q (w 0x2856040822493bb 0x29f6196832f085d 0x1b4a3dfc22f0f7d 0x27e41694a9189a6) (w 0x2a2a4fcc1f505a2 0x1cc56a4a978412 0x89e040822695f7 0x18f25a5c06715a9))) (q (q (w 0x1fe63fc84a30882 0x2d7e33b8ae90f49 0x11fc3ae8ae70f49 0xea3d2c7f916be) (w 0xc44369437786ee 0x14c438943d187a2 0x1d525afc5330ff3 0x129425183cd0882)) (q (w 0x2d9e2e4873096cb 0x24e62e289390ff1 0x2dce1ef85050a9d 0x1d4a5bbc05f0681) (w 0x24c43234a07940e 0x237c32549319116 0x7c4515488b9116 0x2dfe0668a2091bf))))) (q (q (q (q (w 0x1af2590c00b1641 0x14c445f4b8189a6 0x1e661478798917f 0x1af2519c7411465) (w 0x263a517ca2f15aa 0x14b438a498f88f2 0x134c3664b998a66 0x1e161e087849743)) (q (w 0xdca5d1c59b0e4d 0x287c56a4ba595aa 0x28261a38a08974f 0x7a25d4c10f09a5) (w 0xc1c18f41e99462 0x248a2ecc1630bb2 0x7bc1684a318b4e 0xa2608c82889757))) (q (q (w 0x26a490c92108f5 0x3459d4bad8f0a 0x166c31d4b3b800e 0x16743724baf8c7e) (w 0x17c09a4bb18eae 0x121c06181349767 0x2ede0d98b50976b 0x1e62152c2a5130d)) (q (w 0x148c10547998ba6 0x3f2105c05d03e2 0x108c07f49878066 0x1d9409a441d883a) (w 0x2eee179868c9773 0x1c624aac9550ced 0x181a5dec6c1051e 0x2efe0058007001a)))) (q (q (q (w 0x18025e0c3050639 0x2f0e0058007001a 0x2f1617d82070269 0x199a5e3c30b0b89) (w 0x167c36a4bc982ae 0x2f362ce86d49797 0x186a5e7c1570cc9 0x26b25e8c441068e)) (q (w 0x11044924bd3821e 0x5843114bd5868e 0x5f41944bd782ae 0x2b9c4ab8ae897b3) (w 0x43c4d54ae7894e 0x17542e5875695d3 0x2f760be832a97b7 0x1b925efc0730db1))) (q (q (w 0x1441d94a05940a 0x2f8e0ab893297c3 0x2f9651a859d0d39 0x2f9e2cf859d0eb5) (w 0x2f9c375859b0dcd 0x27406a81e897cf 0x54c33640418082 0x7a61c6819a813b)) (q (w 0x2825f4c2e31651 0x5743254be197c2 0x55c3204beb82c6 0x1cf45e14bed82ba) (w 0x2fbe03988c49787 0x52a5f8c6351675 0x289448e4bf3943e 0x11fc33b491d8c9a)))))) (q (q (q (q (q (w 0x19a423f871a97eb 0x1974221872a97ef 0x2fd65fa875c97f3 0x29da514ca9f1451) (w 0x5dc1954a9f82ee 0x5840ae862097f7 0x2ffe5638a3297fb 0x2dfa600c2f71645)) (q (w 0xbe46004b7f8626 0x3ac2138a29064a 0x5dc5f94c0196fe 0x2c8c06682f90652) (w 0x3ac21383131452 0x28a6600829b16fe 0x28ca5bfc1770645 0x1a44624bf385ee))) (q (q (w 0x300e1c389c49803 0x25b610688b912da 0x25b2602c3130b89 0x28a6514896d8782) (w 0x129a603c5810ed5 0x25b42534a299452 0x28a60ae8a2892db 0x3340ae8a210e35)) (q (w 0x302e0bb83289813 0x21fa514c4431451 0xe1c4e28c0d9142 0x28843fc85c4981f) (w 0x1c5a3fcc0cd02ba 0x16043fc859b17de 0x2c823fcc15d1812 0x146426885231332)))) (q (q (q (w 0x1fe445c83870a26 0x28a6189857d1452 0x28a45f7c8b9133d 0x15f421383130ff2) (w 0x110c0ae896c9453 0x25b6189857d0ff2 0x153c604c5071545 0xcac19282f1030a)) (q (w 0x3ac5f7829f0b02 0xc4c2be87f9084e 0x2dfa075c96d1452 0x5dc4a447f985f2) (w 0x1a745ff8b0e92db 0x1c5c1e4863a9453 0x1d5c563875296ff 0x2ffe2cd8b5297df))) (q (q (w 0x1604439872b0e46 0x3ac189826b0b06 0x160c2bb872881d7 0x2fd44b6863c9823) (w 0x1c6425384a30792 0x30560fc85189827 0x2f5c31a89591675 0x2fd42514b3b82c2)) (q (w 0x30665f385c4982f 0x197432a859d16a5 0x306e07583130c92 0x1d3a60ec1730655) (w 0x1d443a68671160e 0x2f9c60285310dc6 0x160460d857d183a 0x2d4c32a4b078aee))))) (q (q (q (q (w 0x19242ce83130b02 0x2c1c07582a10cba 0x15f44088658960f 0x19742c086550a62) (w 0x1d3a075c0eb0626 0x15dc3ae875917fe 0x2ffe2c083130afa 0x306e1d58a0d0689)) (q (w 0x204651988110d39 0x1a7260fc1910a31 0x308e5198c218b36 0x15f418985c51332) (w 0x3ac1508b0702ca 0x19c44ee87229333 0x2ffc4cc85310ea2 0x2c1c07582a112be))) (q (q (w 0x2efa4ccc5830b02 0x2b3433849dd8cde 0xc4c5a987510e9a 0x16042be8b0712be) (w 0xa8419282d517fe 0x221c23b4acd81d6 0x1464165888788ea 0x161c3d24bbf870e)) (q (w 0x30962cd872a8f4b 0x2efc3d2c7a510e6 0x9ac1928acd039e 0xa844af8bff093a) (w 0x16042be88a5160e 0x3ac4cc8a230b06 0xe0c44986ac959b 0x267c3d24bbf8676)))) (q (q (q (w 0x288c566876b0b8a 0x15f445285831332 0xc4c106826b12be 0x3ac1508bff160e) (w 0xbbc19147a58b02 0x2b360a7832a9333 0x3ae07582a10f4a 0x1c923d2c19f1119)) (q (w 0x26fa446c6570886 0x1f54303860908fe 0x20f43744b078bfa 0xc3432486eb0dce) (w 0x9e613c8962907b 0x2d72163c30d058d 0x12545f14963892e 0x28660108a18892b))) (q (q (w 0x25c2415c0af1055 0x125c1d849718622 0x124e24986028763 0x306a301c3050edd) (w 0x2bd4416476f8012 0x29618980a4905b 0x2e5227dc4cb09f5 0x132c28f4b5d866e)) (q (w 0xc660b883188997 0x22fa28fc30512b9 0x57c3df48bf861e 0x2d5e0af8b5692bb) (w 0x1e62504c52f1411 0x2bd43d64799861e 0x2e562e8858c8f5b 0x2882181c3031045)))))))))) (q (q (q (q (q (w 0x12445b248238936 0x288618782728923 0x424bac59b12e9 0x9e43cf4011892e) (w 0x125e19c8aa884f3 0x231a554c3111685 0x174424948c7861a 0x82e17a820a8927)) (q (w 0x147a3b7c76f17cd 0x16e429c451f8ba6 0xc0e2e983028a73 0x208a116caf50459) (w 0x73c5df4b438626 0x8161028b2096cb 0x1ccc2cd858116a9 0x2d5618980eb0e6e))) (q (q (w 0x2efe31d8c010cb1 0x160431b8c010ca9 0x19725f1c3130a62 0x30142cd863f1802) (w 0xc4c5df831317c6 0x17142988588977f 0x2efc39587270b36 0x60c0c085898626)) (q (w 0x26925aac14f16aa 0x15f45aa4bbf823a 0x1b8c1a386d896ab 0x2ffe036896297c7) (w 0x12e4233c9a108cd 0x309e41c83f31837 0xa0248bc9170db5 0x119a57cc26115f2)))) (q (q (q (w 0x56431144679066 0x30ae0a886789853 0x19ca616cb550651 0xbb44084c2f82a2) (w 0x2046550832905de 0x30c617782ed161d 0x20461898b551021 0x30ce17782ed1465)) (q (w 0x20461068c071021 0x12e261ac1511265 0x2f9c6024c37925e 0x20461068c071022) (w 0x514195829b1451 0x28a65aa83131542 0x24d649a81511851 0x28a460c45898b12))) (q (q (w 0x116c4714a298626 0xa841954c05896a 0x14c42c0872e980f 0xfb423384b89853) (w 0xd9c003880688cf 0x1f1c1ed8c1b0672 0x119c4a482f71646 0x30b461484670b12)) (q (w 0x2d5455080eb041a 0x301c51485331022 0x258a075c57716aa 0x29f438043cb8796) (w 0x16261048b0c88cf 0x1f62075c57d01d5 0x2c0a403c0db160e 0x7d417e8a1902ee))))) (q (q (w 0x6dc1128221154e 0xc940cf81a10766 0x264a408c8a5053e 0x1aa435886450ace) (w 0x1ad435986b70d72 0x2b940bd82fd1632 0x67c0d080eb1022 0x1ac62c0829f064a)) (q (w 0x190a359c24f0325 0x1b7235cc69f162e 0x1c52408c6db0882 0x1d8e3b1874b0a5e) (w 0x1b724c9c99f0b8a 0x20f2514cb3314a6 0xc3451486b914a6 0x1ae6150829b0506)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,18943730260033700543557558457627852834),(10,117660227911766),(27,954875282531164297),(28,574464631308560197743736389766),(30,1427417853996346823380293926303540348698820674),(32,1521344145890514676434587000987671),(33,544755279439118145865691332752),(34,770203506942501000),(40,16174817343),(44,58337054090517623562469515),(50,51989713904173907562283144),(55,14942159963120948363279),(56,1085491220019675281),(78,1008892084880678929),(80,95663820357678),(82,8301904130714134569023),(95,64383048328715367900954771),(98,8892357587952868188320),(114,842270998598443155),(117,7896075758889675243567),(134,15089733908563463725062),(160,8412728726285708402833),(161,8966081495708430155833),(162,106115422855328),(178,106115422945453),(179,4612122915973982560281),(194,8892272009660383592600),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,14362959967),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(213,67128488540726146973396103713404551202),(215,1121502422705283232),(216,75264524628598617919791264),(218,10847144907794660253702),(225,1035923583082487942),(226,1035927981128999046),(231,16175087821),(235,106114214789257),(240,9187505493131415617696),(242,9187505493131415257245),(243,117660630597718),(244,111611772813446),(253,9187568545176607203530),(258,1067478468093370536),(261,1085470326144606353),(264,549472143847866410),(268,1013430876330533009),(275,932341341542989959),(277,122105197422654854925770786),(278,132505983983824),(285,2271877479334687806636249575604240),(287,132506722246863),(288,1085492868750647441),(290,11289920815357093109778),(292,596755108650705441454908956845),(296,1094477526070542490),(299,1089973376620331187),(300,1089971177462849682),(301,1089973376486105234),(311,30790016974870),(316,16174727231),(324,7896048723000072126550),(328,120960172122269),(334,12416393279),(338,65288746528717261354746001),(341,75263159357832243644145800),(348,1116998273120706712),(352,4501523500931586908202),(353,74962293209725405503021226),(354,1026944973747601547),(355,549471593488007194),(365,85766269542459),(367,517946946456313885),(368,562982942729912346),(384,563010432869605435),(385,544971292731113504),(388,6457000004019665985562),(389,105565599940671),(396,1026944420635943057),(409,14765211723),(418,14094393483),(422,123709018079389),(432,132506654941329),(439,16175169737),(441,119309226336310),(443,1049431081818857606),(453,114363101986955),(460,8375691105909326864556),(461,1013430876196044941),(462,38690090848697359412887599),(469,14765482123),(472,463918595677175855),(473,1080987068824666158),(485,4169428079254035374094),(488,1491007),(497,1026944424327389329),(506,1080987069898670224),(507,65289410570967669760229521),(508,72543814313632103021019278),(510,103366643654795),(511,508960090113040416),(524,16443416783),(526,8154420235271450837128),(533,106115422945461),(538,12885680192),(539,833200019615399958),(540,1026944424327389391),(541,1080994216724144288),(556,9187564041576979857568),(558,1121521666105114777),(562,136902150979737),(563,117654052954134),(573,123315045737123898500644930),(574,122408351372412926619615298),(584,614090799757528876717321748497),(585,544988886527975456),(586,53330273607702),(587,1085491218744606873),(592,61056436064227560790884384),(607,23757471843),(608,136355079839911),(609,1026944424931434696),(610,1859799),(611,136355885326525),(612,1085492869623161041),(613,37480722217142522764345388),(617,47832447057946),(620,1022377595532795974),(622,36574175502955780592230438),(628,128106460790951),(631,133056142303399),(636,13282160193960348811304),(637,33853944681719847509622818),(644,1117020816129196200),(648,1022428728394137754),(654,53330005139470),(655,4464404830053214715921),(658,119310971953353),(659,131957301805228),(666,14905473675745324285998),(668,309521584070648515997811310680),(671,4612194985665668907088),(683,4612235524110098776114),(684,4501523521823851372599),(690,1121523865061097589),(692,123709018054801),(694,616567288136508743590943850657),(695,508960089509019662),(708,1080994217864962218),(711,1049409090042396728),(748,53330676482096),(749,1085492869623087313),(750,14942159955973048975366),(751,117269494144196338226946082),(752,15089887040847405711394),(753,932325396946477102),(754,117660629778465),(755,3285347),(756,14942313105852063088706),(757,120956615057555),(759,247603725590029681966163705866),(760,1013428677307007121),(761,57128423418805974448898184),(762,3186995),(765,1035908187906162790),(766,1089951383434608754),(767,102816082608270),(768,1080944184179867760),(769,4722659247634904252433),(770,133604220297363),(771,702641815480746012),(772,1116972981198831736),(773,8892380107599735521449),(774,9187505493132220924064),(775,1089975025887764626),(777,1121521666642018464),(778,1089995918286594247),(779,47832715468825),(780,436892598725197841),(781,48384350666807),(782,1049409090042626104),(783,1089994819244777677),(786,8929066404872709161106),(787,846779546028163211),(801,810742502202212376),(815,37783396492990287110963229),(829,127007553347785),(831,819735405792378934),(833,837749804301860922),(834,1085491219147604166),(836,927821796849270862),(838,963869287847886934),(839,1835103),(840,1026919683100868776),(841,132505983910093),(843,562985691509030944),(844,680095224940462094),(846,98967590600828),(847,9150675030637351862389),(848,106114214789273),(851,6309281903255759478798),(853,124806650757288),(854,1089992070465749194),(856,41210976806732379273859992819162153054),(857,842273747645841542),(860,5030636812391595564090202818289727),(943,8264925050529462878257),(944,75264044999739154682732704),(945,131956832059503),(946,125359158403281),(947,113813011112078),(948,12953493664),(949,131956831797359),(950,4058562945784431853585),(951,133055269396603),(952,9150621011627119288416),(953,9150621011629736509529),(954,783720353071489158),(955,113813211979918),(956,113813212225681),(957,1080988169074720955),(958,1026940026482163865),(959,4722884457306241089595),(960,869298094457725081),(961,576514084523606048),(962,114905475383361),(963,423374101248393230),(964,4722915984153504366654),(965,806210858115325990),(966,14765670607),(967,1026940026280878283),(968,16174940365),(969,1026937277300465809),(970,103366643630123),(971,1040445326933483655),(972,4464621008333423632416),(973,8855139778499468304443),(974,16174932173),(975,12886392895),(976,123158188392481),(977,1085495068847775956),(978,7121280983149728571548),(979,1094477525801844870),(980,47832514355250),(981,594269252019235509207277502520),(982,8892375605099619737734),(983,15839125643),(984,3468267139273010126862),(985,544999333096251417),(986,38690238206454625577926688),(987,563003284097818680),(988,111610899841052),(989,1085497268139466959),(990,1026944424863858842),(991,4722659249833927507985),(992,851266649557827642),(993,120959836577949),(994,1013424278857842841),(995,1085491219751624864),(996,963850593868234838),(997,38690090632502035968426009),(998,1085491219751575712),(999,1026944424863801489),(1000,15033958529),(1001,86322065752122),(1002,80273610948732),(1003,864771402066083904),(1004,1008886590141939808),(1005,1026944424931369167),(1006,1040449725382910154),(1007,8412584596256037658792),(1008,1049464071731683532),(1009,8301989711202151415872),(1010,14362984543),(1011,123709555318944),(1012,9150548936445525671993),(1013,9150593984536427307062),(1014,9150593972441799458873),(1015,16175136941),(1016,4722929496602459209788),(1017,12617998475),(1018,12550791334),(1019,132506722050247),(1020,869295894763380881),(1021,136352327803005),(1022,1013424823445880910),(1023,16644833409),(1024,131951596937240),(1025,66801121396443998319747208),(1026,133056008208589),(1027,41210976767108927476431631305810165820),(1028,15369683039),(1029,102266259095598),(1030,8412557571359201657000),(1031,113261375381550),(1032,8265105217604838694970),(1033,125359158263965),(1034,927847083804196911),(1035,12886327359),(1036,8892344067255361183910),(1037,136353267253343),(1038,136353804124255),(1039,1022377595532795942),(1040,1035945575864721494),(1041,355818458577109014),(1042,7563885732483294199948),(1043,113812004266123),(1044,495422350444249102),(1045,103366643605651),(1046,1117025214578606248),(1047,100617059377294),(1048,1035930179346415643),(1049,16175014089),(1050,102816283967627),(1051,13557538989),(1052,9150598488137598763160),(1053,1080987070167130256),(1055,1040445877024596103),(1056,4611978786491785805853),(1057,1116994424628682904),(1058,3505174138770073845777),(1059,517946946456313882),(1060,972895731307823254),(1061,1116998273120780461),(1062,68916704763853643288092822),(1063,4169401061505165950993),(1064,65289705903524282327285908),(1065,968387732895285383),(1066,125358755668122),(1067,65289669010057027776749704),(1068,851282596570955932),(1069,7651246166),(1070,102816753819802),(1071,4243030392569378160662),(1072,6309281903255692296206),(1073,427872754617172006),(1074,1085495067438309519),(1075,117655596744790),(1076,977373487780929670),(1077,8053899350),(1078,16710942806),(1079,16711041110),(1080,8053997654),(1081,7651115062),(1082,8486466158039661658246),(1083,7896075762190894997590),(1084,38690238463192243689455676),(1085,1089956879851757596),(1086,4464503913093844484121),(1087,1035945575932084363),(1088,770182610516664346),(1089,576527829895462971),(1090,41210408780411559450621062945066942496),(1091,1008918480274292890),(1092,576529479162904635),(1093,1116998270905163831),(1094,8855401009271242760281),(1095,869296995013304476),(1096,106115422855322),(1097,131956563747018),(1098,38690238463189493702164509),(1099,1085492868750647503),(1100,8892393616199191724176),(1101,34156212967058508257304590),(1102,33249260347934903093248014),(1103,8154037410059590205548),(1104,15167774859),(1105,316950433490470860304020889629),(1106,16242229475),(1107,15167873163),(1108,13893157006),(1109,113813010899079),(1110,12550791310),(1111,38689795687284129957158959),(1112,517946396499173414),(1113,819708464468508697),(1114,8744333213820420489264),(1115,2040035),(1116,1859767),(1117,118211057508499),(1118,3800457151388492054542),(1119,463901001410535438),(1120,30790016974873),(1121,66524144877593),(1122,391847254589382670),(1123,517946396499173398),(1124,534855084482612822847412166694),(1125,120960373448851),(1126,103915594293390),(1127,133605428469962),(1128,106115490046121),(1129,6973445756352802979872),(1130,1026944424595808416),(1131,1085491220020134095),(1132,14094557338),(1133,905332938857848998),(1134,1026942225639629000),(1135,132506319282349),(1136,8412728726839155613899),(1137,8892357587952868163744),(1138,508960090381475872),(1139,133605092835482),(1140,1040449725315760270),(1141,14765605011),(1142,15101214925),(1143,7084252354570109820987),(1144,4722911482203815600184),(1145,1026942225639637192),(1146,1085485721589465289),(1147,13960339654),(1148,1026944424662982860),(1149,132506990682319),(1150,1121521666642092236),(1151,4612235524110098907218),(1152,810743601982406702),(1153,990894733768474771),(1154,14094540954),(1155,71633577741666679998275676),(1156,596757224307513005136652697692),(1157,124258841370826),(1158,125359426871496),(1159,4340792216068984735397028978540558),(1160,123709823721632),(1161,131956563632332),(1162,69521130730622217492938886),(1163,9150548933144977547322),(1164,8855450584058294812829),(1165,4538335941879778246681),(1166,510087516992257499489794244640),(1167,1013430876196315281),(1168,20771215915288153484462613428554760226),(1169,4464404833902378024992),(1170,436897548205604886),(1171,4501514521222471753790),(1172,12617998511),(1173,423370802713542678),(1174,864791740279365696),(1175,1026944424662892697),(1176,1116992773347090489),(1177,423370802713567254),(1178,85772108693537),(1179,114363102093451),(1180,69520835262927374702329903),(1181,1085495067505434827),(1182,15167996043),(1183,38690090632502035968614432),(1184,132506319446221),(1185,3468343704314966097937),(1186,3468343705964233539601),(1187,102816284008602),(1188,106114483224733),(1189,85217990074400),(1190,1094477526070411403),(1191,846779546430816403),(1192,73148276912643758413807648),(1193,8154037394664548139040),(1194,9150404801458388541468),(1195,38690238350587407785787421),(1196,106115020071065),(1197,549472143847800861),(1198,576496490458243089),(1199,869297544769020057),(1200,8412557571358597644445),(1201,463918595744325646),(1202,123708816728209),(1203,391847256132943886),(1204,391847254186729489),(1205,8929070911221921120426),(1206,106114483200145),(1207,4464391319254533873686),(1208,423368603488960537),(1209,114363102478471),(1210,4612203994514325225534),(1211,4722911482202070376473),(1212,1085491219147604103),(1213,1013416031648391321),(1214,8486466158589753508040),(1215,837769594638655542),(1216,1035945575999725773),(1217,103366643802266),(1218,130307229155533),(1219,55616823422429918951276689),(1220,38690238206454624839532573),(1221,4722659247085215547417),(1222,544999334170386520),(1223,8154438232074015719456),(1224,73147908202978552159813771),(1225,4908937404824134745130377843294270),(1226,7084391996402779259034),(1227,9150404784419448447030),(1228,869297544769151136),(1229,38689795484596856615723040),(1230,1026935627563204762),(1231,1090003066387349711),(1232,123709354016928),(1233,123709354033359),(1234,869297544366366874),(1235,8929215042904819097802),(1236,3579091739248066830368),(1237,355818457570426897),(1238,436883250863095830),(1239,436896997308817433),(1240,4612230989720387510304),(1241,8486479672687237652682),(1242,4612230989720588820512),(1243,4722911482203211227161),(1244,14564368591),(1245,66526292623385),(1246,1040445877025063113),(1247,563016481593065532),(1248,1026944424931295389),(1249,102816485294234),(1250,1017924578943811722),(1251,549501283456376894),(1252,96218677207186),(1253,569517707961641409315949715604),(1254,114363102257297),(1255,136905372598473),(1256,4612231017211802476632),(1257,869295895300276381),(1258,96218408689799),(1259,132506990731433),(1260,1026931779137937562),(1261,5030592243526353851597226603413536),(1262,810742502202245148),(1263,7121294492848293650486),(1264,927841586246377526),(1265,4611978784841914384401),(1266,8597119600884155211944),(1267,1049465169229701254),(1268,7637771781922016583734),(1269,127005338452137),(1270,136902151209129),(1271,103366643761299),(1272,544755278406032920444406988938),(1273,869296444452053046),(1274,8523422699330979070151),(1275,1085481323207401670),(1276,7084391993653597536410),(1277,98416425255046),(1278,1026934528051200142),(1279,73147133372170714242826386),(1280,65289410746611903719719060),(1281,15168299178),(1282,8855274904080005603375),(1283,599235518769451343822939488281),(1284,3837386685927263756335),(1285,1080988167933608090),(1286,1089992620221554834),(1287,8486511180284925698087),(1288,8412728729037776216221),(1289,8412728726288862544029),(1290,113811198886023),(1291,1049465171377447046),(1292,6973707030560253272199),(1293,15168282794),(1294,563012083211026491),(1295,113259361722383),(1296,247725470450499606),(1297,106114214731921),(1298,927843788289327131),(1299,1080966175620202523),(1301,132506319167658),(1302,131950053392449),(1303,62266764079580672197779488),(1304,309522188754829154913249329184),(1305,1089970077414260850),(1306,837768498281513018),(1307,1026919682832433320),(1308,103366643802285),(1309,106115422871725),(1310,842270998262898835),(1311,103366643802282),(1312,846779546699489450),(1313,102816619511955),(1314,864790096045736000),(1315,58035339234529919429312576),(1316,69521536640073127620591777),(1317,102816082641051),(1318,102816284008618),(1319,111063292403859),(1320,38689205319407381053177873),(1322,8486466149785069477952),(1323,8375366807148838051878),(1324,8375664084311025746090),(1325,101716571013289),(1326,65289410570967669760229511),(1327,136355616964781),(1328,11745468582),(1329,38690238458685344318980125),(1330,9187505475537685807239),(1331,7084360467906450227263),(1332,136902151209141),(1333,846779544618786955),(1334,963870387493060671),(1335,4464634545523806363673),(1336,124258371461295),(1337,68915893012529461171970218),(1338,8338869667106990973062),(1339,136902151053472),(1340,102816753770665),(1341,102816552321087),(1343,96218610016391),(1344,554649731628932749302346252334),(1345,132506319184045),(1346,120959836332171),(1347,14765236363),(1348,4722875446807511826479),(1349,136905372827879),(1350,8892357587952868196564),(1351,106115490029747),(1352,819723307741085722),(1353,120960373448861),(1354,13960339598),(1355,1121528813870096557),(1356,64684652625860011387723862),(1357,83568655515672),(1358,1117015867252736089),(1359,1121502421430018193),(1360,106115154387104),(1361,1035945575999725768),(1362,8929233021562488823895),(1363,11745411211),(1364,47832514355238),(1365,1085491219280551951),(1366,1121520015226929305),(1367,3800466176732373311510),(1368,963875885588070463),(1369,14094123101),(1370,1026944420837302426),(1371,68917073743778261719703712),(1372,8412728725739174199456),(1373,8412728726838752960665),(1374,68723436568605),(1375,65288783476248604570755208),(1376,927841582420713487),(1377,1026944424931434711),(1378,12215124031),(1379,4612231017211601076286),(1380,4612235521359776063548),(1381,4464548950739855573017),(1382,12953518113),(1383,4058576456583313965070),(1384,4464548966684519170080),(1385,508942495779250208),(1386,47832447057934),(1387,12953493683),(1388,15235178663),(1389,123155772309537),(1390,102265051635847),(1391,123708951093393),(1392,37783433413509929845137437),(1393,125358218363022),(1394,123708011520153),(1395,510078449605780451109529911328),(1396,2914864819260746866705),(1397,106115490046133),(1398,1085497267736666255),(1399,127006143799465),(1400,4612231017210392829981),(1401,7121276478999942758446),(1402,1974501),(1403,1035941172315086919),(1404,57128534202868602909147270),(1405,391856601981902880),(1406,74962293209725405503021223),(1407,4612208489314705178653),(1408,96217670500491),(1410,1117019159747502185),(1412,58337607596431973335433262),(1413,995364245246730300),(1414,131956563345578),(1415,1116991675178483832),(1416,1089988765688963158),(1417,819743103312715800),(1418,8523422699331046203596),(1420,102816619552937),(1421,121506236194840),(1422,118211460325577),(1423,113259898986520),(1424,1026919682631098536),(1425,927840490828922958),(1426,96218677321863),(1427,8486430115490425069607),(1428,549472143847800858),(1429,8892357580805304287377),(1430,1085466477988249768),(1431,16174882953),(1432,117657945169943),(1433,1008905284121591904),(1434,963872585039691799),(1435,117659959230487),(1436,123154966257689),(1437,58337017233056073467568161),(1438,1035926881885814886),(1439,132506722099345),(1440,495439394686681102),(1441,43433863675926),(1442,549472143847866394),(1443,36573806464468972835561497),(1444,15053056634984634048550),(1445,78620920307744),(1446,968367938397724810),(1447,1008919572671488015),(1448,43433930907686),(1449,4722915978655341985839),(1451,423374102255026193),(1452,8412728729038312677529),(1453,1035911484024561697),(1454,1121528813669064905),(1455,126457662529583),(1456,73147907869675892494745656),(1457,8412728728487684472985),(1458,133056075317453),(1459,1080987064529297504),(1460,11745214603),(1461,14765645971),(1462,113811735830663),(1463,13960339591),(1464,132506252337287),(1465,1121528812259319953),(1466,963876433666711638),(1467,8412670170694258139277),(1468,562985691509096480),(1469,16174915754),(1470,128107064975561),(1471,8929151952371149709393),(1472,7084369427269700288538),(1473,64684246671374755394920582),(1474,7895891064023134167054),(1475,16308289622),(1476,1035951623716331725),(1477,8412728721340859162777),(1478,1049465169229701263),(1479,8412728728488490205391),(1480,576523981604765755),(1481,9187577559522083152025),(1482,544999333096521784),(1483,68917073743777711762178193),(1484,131955220668463),(1485,5030567478077582940749641271443488),(1486,423370804257071129),(1487,65978281877590),(1488,8855256872091256094746),(1489,1089988765957447766),(1490,8006706644150860906510),(1491,7600707124547123798048),(1492,391845606865502237),(1493,846779545893945483),(1494,48362382970945263891054657),(1495,133050571644944),(1496,131953878589552),(1497,66498483964537087903039633),(1498,7859033637662647066764),(1499,463914196019839023),(1500,564566249851307184059699069068),(1501,64684505060910222651138134),(1502,9150512902143969075257),(1503,106115422896285),(1504,4722659249833994739744),(1505,1080962878159519856),(1506,4462605538907061055616509398958228),(1507,58035302313994332433924190),(1508,864776896872185889),(1509,864793391291850816),(1510,864793391426134080),(1511,837755299107913761),(1512,4464575989931483717687),(1513,3578947605914290724886),(1514,4464575989931483717654),(1515,85771571437601),(1516,106115489800337),(1517,16107184225),(1518,106115221364881),(1519,927843781712404495),(1520,1008912431080783918),(1521,8486430117690052501562),(1522,837768498281513083),(1523,16241868923),(1524,4612235490020338933786),(1525,105563317608481),(1526,85772108308513),(1527,73148867068837580600229950),(1528,810742502202146832),(1529,73147133381172415805235314),(1530,1116978477548707933),(1531,927827291655610446),(1532,963853891463290969),(1533,106115221397649),(1534,83572548182049),(1535,3800421136337515962385),(1536,3210012717843029893137),(1537,1017927327722881162),(1538,8892357587952867737753),(1540,72846377850465332426825897),(1541,106115489833105),(1542,1035952173472145547),(1543,8486520205083816706222),(1544,12281905238),(1545,41210246523607890232887438982876168224),(1546,124258371461259),(1547,614065412315420555045331730464),(1548,8929061871582240817214),(1550,106115221397657),(1551,1017924576259162246),(1552,810742502201974899),(1553,1089970077414260859),(1554,117655999504470),(1555,5030631860934444735308793803636880),(1557,85770228736025),(1559,1080949679992348697),(1560,9150454359204419666040),(1561,8929093430319905046642),(1562,423370802512207894),(1563,8412728721890614706329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573549,get4 s2573549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f65f388a51325 0x1ac419289290d72 0x304a35cc0eb0766 0x1ae439a8b0f133e) (w 0xc9414d82a1153a 0x1604358814f114a 0x28a62b38a6e8d73 0xc92529c5670cb9)) (q (w 0x29649480a1014a 0x1b9c3728a290dc5 0x1ba432486db0dd6 0x26ac4cf87128db7) (w 0x22943c488310c6e 0x289c4b44a2997ce 0x28a439286390cae 0x2944b4c6db061a))) (q (q (w 0x6040bd814f01d6 0x2962c086b90306 0x1a7c34e8aff0b89 0xbb41778b3313ba) (w 0x199235cc2d505e2 0x1bac37386dd0cbe 0xc342de85c10d72 0x7d4586465f85aa)) (q (w 0x197c4c946b985de 0x20f232fcbe7114a 0x5cc36dc6db061a 0x220c374465f8cbe) (w 0x1d543a7852917ce 0x160445286b90cbe 0x29435880eb0766 0xbbc35c89008767)))) (q (q (q (w 0x197e452896905da 0x202c17682ef1201 0x60c2c0865e907b 0x2941d9817b0302) (w 0x2960a780eb0d62 0x28da1d9cc170e69 0xa6c4168af50a46 0x2944688be1064a)) (q (w 0x28232fc58101d6 0x1ac635b86b51502 0x19c16486990501 0x1f7c0db882f0442) (w 0x3ac3588af500a2 0xc8416a80a5029e 0x1922164c65f05e2 0x1bac36e866502ce))) (q (q (w 0x14bc3864167861a 0x14bc38d46998e5e 0x171457386988d63 0x16ac23f887a9203) (w 0x1b724b4cbe70b5e 0x1c74328866d0c2e 0x2f4a4b4c51b12d2 0x19e432e86eb019a)) (q (w 0xecc4b487370e56 0xb540a7882d02ce 0xc84164888f153a 0xe20b3c0a50cbe) (w 0x143c1db854507ae 0x2864042891515da 0x6dc4178221154e 0x5dc17b82f9146e))))) (q (q (q (q (w 0x16044528af502ce 0xc8407582c91016 0x201a01cc0a50cbe 0x89455382811432) (w 0x2f9c480416785aa 0x88c28788748767 0x8744528a02900f 0x59c0de83b3100e)) (q (w 0x181a0b3c581105a 0x286406d868312b6 0x894553828103be 0xea10ec2d50442) (w 0x9fc081403b965e 0x10fc10e81bd0076 0xbf456b826702ce 0x144447882d0412))) (q (q (w 0x160401c817d02e6 0xc841648be71016 0x2940a780eb0cbe 0x28dc0f58a408073) (w 0x2bd4468832515d6 0x59c58c87de82cf 0x148c57e416795ea 0x23445758a3714c2)) (q (w 0x3ac02880a115ea 0x285c2a7421d814a 0x214342818504ff 0x894553850f1432) (w 0x130447b42c98442 0x17f21d9c1850a9e 0x11e42b3865f91d6 0x2312403c5af0b56)))) (q (q (q (w 0x18fc32e871b00d6 0x185c374482f8e56 0x234639486770cb6 0x23444178be7100d) (w 0x14405081f70a1e 0x212468c51b01d6 0xecc46882231142 0x229441682c9037a)) (q (w 0xb541908581111e 0x1440508167043a 0xe40bd81810306 0xe6075814f014a) (w 0x18ca028c29b064d 0x145204ecbd7013a 0xe6435c40a5914a 0xca419582ef15e6))) (q (q (w 0x19c20b3c03901d6 0x59c36d421d82a2 0x160401c832b0542 0xa8641e8b0882cf) (w 0x2a8415087691659 0x82410182c28543 0x69c0a283291016 0x3ac01c81670542)) (q (w 0x1cdc220872a8073 0xe62be803881d7 0x1d5a0b3cc2f0cad 0x166c3ae42a18b36) (w 0x19b2164c7590587 0x160c01c439982a2 0xece204846e8073 0x19d235cc2330ed9)))))) (q (q (q (q (q (w 0x2d0a36dc65902a2 0xa7c3d2476d8192 0x1ac43a847a58342 0x1b9429486e28d63) (w 0x1cc4294872e905b 0x2c3c2208b32907b 0x167c37148d18d1a 0x4240338ae29203)) (q (w 0x256e23c878c922b 0x1cc24b4c59f0dc9 0x264e3aa87250882 0x1d64514c59f0dd1) (w 0x204640886e89483 0x1d3a4ddc3fb1375 0x2da2537c7550a52 0x6445864a7d80ea))) (q (q (w 0x2a9e1e389629503 0x2b4a56bc76f0b89 0x274437c4ae78532 0x2bae37a86f70dfa) (w 0x282a579c039060e 0x8244f74afd83ea 0x93c08f894695ff 0x7dc03f82229607)) (q (w 0x180429485fa960f 0x2bcc183892c9613 0x27443ea492d8072 0xb3a4e8c5fd0bf6) (w 0x2744127811f11a6 0x8c42c1876b15ae 0x24b4050803915d6 0x2fbc01c8aeb02c6)))) (q (q (q (w 0x282a469c92d0ed6 0x229456bc1f3114e 0x274408f8afc95d7 0x2bae46988a515d6) (w 0x14545868aff0c01 0x2bac56bcad703ea 0x3aa469c8a511a6 0x9ac2c188730b36)) (q (w 0x12743b585c515d7 0x2bce4698441125a 0x171429485830e45 0x2b5c24e844115d6) (w 0x229449688d315e6 0x24b62d089a891a7 0x2f1a469c57d11a5 0x234c5f380390ed6))) (q (q (w 0xc3418386d49353 0x14e423c8b6a95af 0x2c1c3a8874d13a2 0x2f9c2e287630a52) (w 0xe446989a915ae 0xe1c44988ea93a3 0x1d8c583860115d7 0x2f9c45289d10b8a)) (q (w 0xe446989a915ae 0x11042c181e69353 0x234c01c89a913a3 0xe344c848d38afa) (w 0x2534579c0091353 0xb3c127819095fb 0x47c3004aff85a2 0xe2e03b838a962f))))) (q (q (q (q (w 0x24f2596c77f0df1 0x93c1694b2f83ee 0x14f418f4b5583ea 0x64416944a7894e) (w 0x167c36c453d8326 0x129e25385c496d3 0x1bb25e3c1631791 0x58c37a4bc982c6)) (q (w 0x40443480fc97a7 0x2f860b187d690d3 0x2525f7c11b022e 0x254c3c64c07806a) (w 0x1bec18385c49827 0x1d543a785290072 0x16743ae4c1791a6 0x2bf657e8c1b8dd2))) (q (q (w 0xb545aa899b0d6d 0x2bf430485bd15fe 0x1d5401c86fb182e 0x239438c46b791a6) (w 0x11cc23b8479070e 0x182435b8a41081a 0x305c469875515fa 0x48430446b78b06)) (q (w 0x1ade35b88d3023e 0x305c35b857d1481 0x234c37d816311a6 0xd1c38b46b78072) (w 0x290603a822291a7 0xb4a57cc85d15f1 0x64e5aa81f50326 0x1d42469c8d30e99)))) (q (q (q (w 0x6dc1104afd96a6 0x14c0048990982f 0x189e3138afe80a7 0x26a65aa89a90325) (w 0x26a4351881716a5 0x1a8e01c86f50b06 0x14e57f805305a1 0x1522614cb530bf5)) (q (w 0x143c14081c303aa 0x11e423984750162 0x159c49185ad0506 0x1d320e1c24f05a6) (w 0x28461481c316a6 0x14c16a8af315fa 0xe44d488170142 0x70e2c186a30d6e))) (q (q (w 0x1a8e0c981f51279 0x14c42998c0f0e25 0xc2c40588a50b8a 0x102c1c68c28927b) (w 0x24f44a9847308ea 0xe40e1830b1016 0xc2e01c81c313a2 0x144c23a851b113d)) (q (w 0x14bc37683871017 0x1b5418686f50b8a 0x229437c86fd0ace 0x1b8c29786d8913f) (w 0x18bc0b88100927b 0x178434b82351066 0x2ac1a0835f08f6 0x193434480b1080e))))))) (q (q (q (q (q (q (w 0x1bfc5fb87110d0e 0xf24a9c52f0e1e 0x17ec203834106be 0x254c38187390e76) (w 0xb7443c85670a6e 0xa5c14c8ab3127a 0x21e44918283052a 0xe341c3893d05ba)) (q (w 0x73c2b385c51016 0x144c28d8806807b 0x14bc38b8387160e 0x1b9c3a682dd0b8a) (w 0x227c18388a5007a 0x225c13f83b6807b 0x11d43ea84170816 0x1c6c1c38b0708ee))) (q (q (w 0x1d443a485c50a5e 0xc2c44f8307007a 0x274401c86b70386 0x40a01ec1c30072) (w 0x1bb20e1c36706d6 0x15f401e427f94aa 0x68c1b78340807b 0x2be4101850f1846)) (q (w 0x93c058840705a6 0x11d41d58aff0a7a 0x22940e78be708e6 0x2be409882fe8617) (w 0x93c16982030172 0xd7c06d89da86bf 0xd1457f85830a7a 0xf4185847917ce)))) (q (q (q (w 0xd7e01c849d0d6e 0x27dc57b859b11a5 0x1caa1b5c4290686 0x11041b5436f9746) (w 0x13444ec858306de 0x11a420b8513091e 0x1274185835f07f6 0x229435b803d039e)) (q (w 0x229401e8be70d46 0x141c01b8378807b 0xc2e44b83b6806f 0xd7e57b859d17c5) (w 0x199a01ec57d0079 0x298a1b5c6fd08fe 0x17f43ea87d705d6 0x229c08e811f0c0e))) (q (q (w 0x141e452803d0072 0x14bc3448387183d 0x229434185fb1106 0xdac451453d97ce) (w 0x1b5437c86fd0cce 0xbac44a436b97ce 0x19a44ad85ac8d47 0x19c4332852f05b6)) (q (w 0x255c43d45ad8d46 0x1c6a2d6cbe70b5a 0x16b43a8852f1826 0x2d408b8c1906d6) (w 0x22944538ad70a7a 0xf401c850713a2 0xdae2ce871a807b 0xf2283cbdf00e6))))) (q (q (q (q (w 0xf7c1c5403d8afa 0xb5458587c08a7b 0xaec20780531526 0x15c5da86f90b06) (w 0x12743d08be102c6 0x14e5e3814f17d6 0x2f4c2988b2d0da9 0x14c2d6c8170142)) (q (w 0xf40b18039007a 0xd0441982a480a7 0x58c06d86f3148a 0x82c5b282f3080e) (w 0x93c2c18aff0172 0x229424e87a1029e 0x2fac05e80db0012 0xf402985ad178e))) (q (q (w 0xf40b180390d6e 0xe45e38bef0afa 0x58c3794053807a 0x25c01a8b2a8417) (w 0x15c03a8045176a 0x82c0c980459482 0x2fac24e87a1178e 0xf40a780530072)) (q (w 0x1dfc36a45ad8d6e 0xf7c54a46a38072 0x14bc376807d0eff 0x58c01c86f90d46) (w 0x1e842d68ad717a6 0xf402986b7093a 0x94c05c45ad8072 0x36c05e85ad081a)))) (q (q (q (w 0x53c35b804517c2 0x12743d08beb00a6 0xe401e820b178e 0xe401e8bc717de) (w 0x1162028438807b 0x23da029c37d11f9 0x180a06dc387133a 0xd5c45242538532)) (q (w 0xe1c45489c50b5b 0x25e44cf46a38006 0x1a3c45c857d070e 0x126c38846b78fca) (w 0x201e24d87128f83 0x1c52405c15b0c99 0x10e44b948338936 0x160c35b48798d1e))) (q (q (w 0x21ee24d86888d6f 0x1f2244ac49b0e35 0x1264391489f8932 0x234e24c87249147) (w 0x15f44a9c8a5133d 0x4844c8495b8fca 0x160c4ad49798012 0x264624d871692b7)) (q (w 0xe5619d83950d59 0x26a634781971491 0xf6c3e381971365 0x285c3d149d18d1e) (w 0x20241ed86b711ee 0x27444d488d70902 0x1ade2c1868f12b6 0x151a4adc3871365)))))) (q (q (q (q (q (w 0x1f924d4c4cf09a2 0xd6a35bc5830d6e 0x24dc23a49d186d2 0x160435b49db8712) (w 0x290620588ca8d6f 0x18ba524c49b0db1 0xe342374a558936 0x1adc24d86c094c7)) (q (w 0x2c7c0c084348937 0x126c3478293051e 0x2b5e14188c69567 0x10ce47c843311d9) (w 0xd6c43d80ad0879 0x1ed421a487b8fca 0x16d415d8add02f6 0x1ed60a7868f0b86))) (q (q (w 0x1a431c8630935 0xb34176832103ba 0xa400e8863047a 0x10d44648ab30f82) (w 0x292c40781b3108a 0x170c2a285230a1e 0x2acc0a7849b0fca 0x10d634783ed14aa)) (q (w 0x7d44078aab1179 0x292421a851503be 0x126c1f3887b0f6a 0x12d455984b1100e) (w 0x1a3c531846f08e6 0x170e4788832886b 0x2acc40385b5086a 0x10d62b3868f096a)))) (q (q (q (w 0x10d420085db0b85 0x1f043f285b50ace 0x12d455984b1100e 0x206c21988950d1e) (w 0x264426285750afe 0x10d634787e50f82 0x1e323dac0cb118d 0x12c421a88f70862)) (q (w 0x126442d44318d1e 0x10d40cb89a6901f 0x10c634784b10862 0x244c20084cd0871) (w 0x10c41e783db0f1a 0x2c421e7c68f086a 0xe244bc44998932 0x16ec2a9880e908b))) (q (q (w 0x12f421a878d07f6 0x12644cf88a509aa 0x1a3c21883db103a 0x229224cc3cf086a) (w 0xf6c24c899f0ae6 0x10d43478431079e 0x153429088f8879f 0x25cc44f443191ae)) (q (w 0x10d63f289db11d6 0x10d224cc57b079d 0x20240cb878d008a 0xf3c34784990fca) (w 0x65e2ba881a808b 0x120c47c84b91566 0xf3e3e0868f008a 0x11e42dd85b51211))))) (q (q (q (q (w 0x159c2da861d008a 0x15fc40385c3112a 0x22544c885b50ace 0xd020cbc197079e) (w 0x120424189a9163a 0x244c0cb868f008a 0x1a3c2418197098a 0x13dc26c4197808a)) (q (w 0x65e2bd8196879f 0x10f45a689b71635 0x224c28a8469071a 0x159c27b853f0a36) (w 0x15d42bf881b100e 0xd044198365098a 0x264424d88950bb6 0x120c2df85b50f82))) (q (q (w 0x65c25483c10902 0x244a21ac0450d1e 0x120c21a83db098a 0x15ec0cb80450d1e) (w 0x10d659b8270832f 0x1f6c35b867b0b09 0x120c40483410fca 0x65c34780450902)) (q (w 0x12045ae83408933 0x202402284830932 0x22dc4cf868f032e 0x12660cb87e50932) (w 0x23dc1b488790f59 0xe1c24084830682 0x1143ed84990af2 0x1a3c0cb88090fca)))) (q (q (q (w 0x234c1e789128937 0x228c47b83430936 0x120c2df881d0af2 0x1f9402288090fb6) (w 0x15c424c868f032e 0x67454040458932 0x24c418f4197832a 0xf3e1468602833b)) (q (w 0x216224cc4530969 0x126e19583291086 0x231a254c73d0681 0x24345b144d9819e) (w 0x31a1f0c3e707c2 0x14fe07f810504ca 0xada2dac0450b89 0x222c35e45bb8ed2))) (q (q (w 0x173c2e387568b7f 0x171618186e88b87 0x18762e385c90ea9 0x19ee0af81550c45) (w 0x1a3e5fe8b390ca1 0x1eda35bcb3b1665 0x2f2438647c1851e 0x6be17b81ae8fcb)) (q (w 0x1a5c36983030eb9 0x199c0a8864a900f 0x203e0ad86409013 0x128a40dc0451439) (w 0x1144c744a3808a 0x20ce0b188e4903b 0x220a421c04514a1 0xe5c3494859808a)))))))) (q (q (q (q (q (q (q (w 0x1bb429786f48d27 0x277c605862890c7 0x21ee11e88c090f3 0x29dc4a481af1665) (w 0x220e1f484b8835f 0x1bda44ac233117d 0x1d7244fc5c90b9a 0x256434e45c38b86)) (q (w 0x18fc32e896d1446 0x203e0aa880e9147 0x25644a486a10d55 0x5fc25c48bd82e6) (w 0x57c31748c987d2 0x55433648d38dda 0x51a478cbc70de2 0x37407f4147808a))) (q (q (w 0x1144954909817a 0x263e03a8be09257 0x51a441c1831105 0x53c19449918196) (w 0x1e6e3cd86f6934f 0x1fec3ae85d30df9 0x202640788088ff7 0x203e33c81550df9)) (q (w 0x170a4cdc3051335 0x54432645c38c3a 0x5444c8461d8cd2 0x276e0e089d4936f) (w 0x1c6a0a4c0450291 0x129250ec70d0b96 0x4240a444a5808a 0x257e156895e9493)))) (q (q (q (w 0x227e44f8a2d0df9 0x28b618d82d5147d 0x1cda49cc0451271 0x25c2528cbdb16ce) (w 0x3bc0994971808a 0x298e039814894ab 0x1ec24a2c0451289 0x32c41147b1808a)) (q (w 0x2aae0b187349503 0x52a559c1630d89 0x114214414b808a 0x536022814c8853) (w 0x10ba216c0450859 0x1141d6442f808a 0xebe02283ae875b 0x1e1a1d4c0450751))) (q (q (w 0x1144274787808a 0x2b1e0228ac6909f 0x2e42499c0451265 0x1140504af3808a) (w 0xc0602283008143 0x2e72568c04515a1 0x1144ba4afd808a 0x2226022888892eb)) (q (w 0x250a585c04516ad 0x1144934943808a 0x1e260228788924f 0x255a588c0451869) (w 0x1142334957808a 0xe6022803888cf 0xf2496c0451259 0x114253403d808a))))) (q (q (q (q (w 0x11602284a0894f 0x2d72250c5cb0eb5 0x1d044864b1b8e82 0x23f42c9893a963b) (w 0x2c7446b493b87b6 0x15cc58d897d1276 0x24ee1ed87410aea 0x60432c85b71189)) (q (w 0x1c5c0c1863b00d6 0x1d6c2e686f91276 0x184a4bec86f029e 0x1d32309c97d0e82) (w 0x161c438857312c6 0x184c1e0893b0e2e 0x2c6e087814892fb 0xfb431d806b12f9))) (q (q (w 0x184e49d87170c26 0x24ee39585cd0ddd 0xf6c4d989a900a5 0x173437a405388a2) (w 0x1734379497d8ea2 0xfec21449b38e92 0x2c76067842c8853 0x1bb2510c1b31441)) (q (w 0x184a58fc71b0b9a 0xd1c21746138ae2 0x2cb6064814a9657 0x52a2e6c5cd0c7d) (w 0x5ec4a44b4d8b6e 0x2d3650f8b4c96a7 0x24325abc90d0961 0xdec1d64b6796ba)))) (q (q (q (w 0x2d325cec46f1723 0x2d362bb8575166e 0x2d32515c2031455 0x2d360a781810306) (w 0x16dc38989430c6d 0x10941fd8b2a9747 0x2334590856b04ce 0x223c4b180670446)) (q (w 0xf04546817b002a 0x16dc5a680a11746 0x15d459b8b670962 0xc940a781830302) (w 0x212212c5770ae6 0x1fd445683ab0372 0x109448e456b8fbe 0x2d34050856b002a))) (q (q (w 0x53c2ba85770b6e 0x2d9c0c1818102f6 0xcac5b388d7064a 0x117c4868458884b) (w 0x151c1ca88fc8ad7 0x164c2b584af0956 0x15d43098551084a 0x16dc4118b22872b)) (q (w 0x15d459b82a9055e 0x53c29185770562 0x10962ca823f0a92 0x88411180210389) (w 0x12bc21280a0895f 0x15dc2db8549040a 0x165415482af0ae6 0x1f344864425872a)))))) (q (q (q (q (q (w 0xe542cb842508b2 0xd1c58e439595ea 0x15ae1a3842c884b 0x164e15782a9146d) (w 0x165e1108b8d0445 0x18c2466c0690295 0x172434e491d80d2 0xabc1548a8d9786)) (q (w 0x842b981c49657 0x27fa5a6c2230442 0x7542b68a4b1206 0xe545958325169a) (w 0xbbc4b5456d8442 0x15c40fa856d034a 0x240e18c86748adb 0x4d24ffc4790949))) (q (q (w 0x1cc3c34b4d80ae 0x2e8e0ac814a971b 0x243425a4bb580d6 0x2f6e24284b49793) (w 0x51a474c38711d1 0x19c0a54bdf8212 0x2fbe242867497c7 0x1ad25fec8410ce9)) (q (w 0x8b425c4c0f95a6 0x306611c863a9827 0x16d2611c2410129 0x30c6114c298a5a) (w 0x14cc2da40ed81da 0x4a609480929847 0x1c5a616c2a71465 0xab46164c35938e)))) (q (q (q (w 0x24c02e8323185b 0x17f400f80190252 0x196437c80ad0236 0xcaa00cc6750c76) (w 0x29543fc4129985a 0x64094805d05f2 0x55c32c863b0cea 0x1be40a7815d02c2)) (q (w 0xf4c61a401982c6 0x9045f383410ea6 0x41404d830d06da 0x28cc4af80330dce) (w 0x30b43a080c30182 0xcc5f941299292 0x30b409480fd0266 0x4b419141299292))) (q (q (w 0x274c519412d985a 0x4b41e9c0fd0066 0x19d44a48c2d0252 0x53c0b081570c76) (w 0x4a600c81630df2 0xc8a096cc2d07a5 0x49e616812d024e 0x4b607f87650135)) (q (w 0x49a1e9c0670299 0x261c519412792da 0x18ec09386748ff3 0x1be40a7816102ae) (w 0x66094801902c6 0x6600c815d0cb1 0x2702093c5cf0b69 0x12da094c4b51106))))) (q (q (q (q (w 0x1d4a4c3c3ed045a 0x2f9a093c759024e 0xe456281271526 0x14ac3ac87530b9e) (w 0xf743b284150e2e 0x53c09488fd07c6 0x1d0400c873312ca 0x4a44c3834d0ea6)) (q (w 0x64399814f0e82 0x49c0ac863a824f 0x12da093c6db0cb2 0x125c3a08129921a) (w 0x49c00c8733029e 0x1ccc0a7874107c2 0x16d21f0c1270032 0x24ba36dc7170a56))) (q (q (w 0x1f3a4c3c453100a 0x19d40a9863b025a 0x3ec194820705f2 0x1ccc0a7874101f2) (w 0x49c5668c2d0032 0x18ec2f886da81f7 0xbe45f3867502a6 0x3ec194814f05de)) (q (w 0xac461687590b9e 0x1ccc0a78acd053a 0xf843a981270032 0x18ec1e9809281f7) (w 0x1b9c33a810f02a6 0xca4177820705f2 0x53c14e8c2d01e6 0x3ee07d80c9024e)))) (q (q (q (w 0xcaa093cbe70b69 0x1d6a07dc14f01f6 0x2fba103c6e71036 0x1be400c873302d2) (w 0x240a0b4c63b01f6 0x5a407d86f902aa 0x5a600c87330e82 0x1f3a1e9c0091601)) (q (w 0x5a400c87330e82 0x640af863a8033 0x196200cc0fb0df2 0x3ec37c801902b6) (w 0x3ee4a187168033 0x2d020b4c305124d 0x1a9c28b43e180e6 0x150428d831306f6))) (q (q (w 0x12ea2a0c52b075a 0xbac4cd46a7925e 0x249e2bb80389207 0x14920b4c52d02d1) (w 0x14b435c452586da 0x3343c346b98626 0xea61e083a893a7 0x205a52ac1bd0bfd)) (q (w 0x93c51e4ac5844a 0x2c0613f842c947b 0x1b525f7c1590c95 0x1e7c40b830d1632) (w 0x7cc13e822097e7 0xc3441a86d484fb 0xc3409086d4906b 0x189c10487ae986b))))))) (q (q (q (q (q (q (w 0x20d44068003186a 0x1bcc3cf881703e6 0x1ebe18686d517e6 0xa041238a470441) (w 0x205c18686d517e6 0x2c0c3eb42478f3e 0x1b543d78247037a 0x91e3cf8817061a)) (q (w 0x6f441ac01f0bfd 0x205c3cf8b030fae 0x1ebc123830d0daa 0x1ebe01e86fa848f) (w 0x1eaa0c7c11f031d 0x217452281d9047e 0xae414185b7023e 0x192c2bb86fb088a))) (q (q (w 0x91c2c186ef053a 0x160437a830d0daa 0x11140668b010f3e 0xa7432585770df6) (w 0x1e7c2c085830dde 0xf437842b9848e 0x16042db80050572 0xae63cf85770df6)) (q (w 0xae43eb80811601 0x1bec0668ac5088a 0x160c2bb827b0dde 0x192c3cf88170b02) (w 0xb4a14ec247053a 0xa740f9804904ee 0x1b543cf8247102e 0x9d410f4277861a)))) (q (q (q (w 0x9dc3cf812105a6 0x91c40b829d03e6 0x25e210fc30d0daa 0x16dc4174247809a) (w 0x7ee2a881fa84eb 0x184c13bc5511009 0x26cc3fd88fd08a2 0x227a14ec7d1113e)) (q (w 0x243215cc7d1047e 0x26cc46b82b90a06 0xa743e887fb113e 0x26cc5b384b08573) (w 0x1fec44f829d0fa2 0x140e2e6862c853b 0xae458f85b3075d 0x1fea1d7c29d0782))) (q (q (w 0xebc1a3897d0ae6 0xae458f893b00d6 0x227c14e83ed0a06 0xa763fd85750fa2) (w 0x16fa15cc2430f51 0x1ac1d643af9262 0x16fe12182c68a07 0x17365f5815b0de1)) (q (w 0x41c08280251705 0xacc019857503ba 0x5223cfc5050aee 0xa742da47ab80d2) (w 0xc1e183821e8fa3 0x1fee1e0829d0949 0x1bb240bc15b1315 0x172438d482f977a))))) (q (q (q (q (w 0x24c60f68222913f 0x153249dc1550cd1 0x29cc195497987be 0x24324bec1f5147e) (w 0x15f40a1498b8e42 0x26ce48e81488287 0x27ac27187ef0d19 0x262522c1f50442)) (q (w 0x253a523c079005a 0xe2144c7c90512 0xcac15187290b8e 0x53c0f380150e56) (w 0xab40a8864e929f 0xcac178868d0cd6 0x53c0a283290ed2 0x2eca2f2c5e5129e))) (q (q (w 0xbc4168494f891a 0x2b16611870a94e7 0x2c0624b89c11809 0x5cc3c08aa110ed) (w 0x1e0608e81e7002a 0x1c9243bc0670291 0xbd45dd47998f32 0x2c7e39083189607)) (q (w 0x2ee25b3c11d0029 0x2cb407f408d811a 0x19c00a8a7b0bca 0x1e6612087989707) (w 0xacc04d86a90e52 0x66c082805700ea 0x1b0c2f2872101d2 0x30c00a895f0dde)))) (q (q (q (w 0x5c40198b83017a 0x26c1bc8b7680eb 0xacc0ec87290f32 0x7c01186a9020a) (w 0x2e0c061807500f2 0x5c436185e50e42 0x544af86ef0066 0x1e66280854e80eb)) (q (w 0xf9602f83e50135 0x5c404680c30481 0x2342c7854e811b 0xf9422e87290fd2) (w 0xa7401981710e42 0x10fc5b3801512be 0x24b4395408d80ea 0x1fa42f284a70b1a))) (q (q (w 0x1c8402f845d0e52 0x2c7c38e817114f6 0x544af86ef053a 0x2343928075087e) (w 0x2c7c38e8171175a 0x544af86ef0066 0x26203ac075087e 0x2c7c38e81710f0a)) (q (w 0x544af86ef0066 0x27fc09b408d80ea 0x2641e0831b05aa 0x29ec2f281070506) (w 0xcc58f871d02e2 0x544af86ef053a 0x23421f807516ce 0xd041b2802a894f)))))) (q (q (q (q (q (w 0x24c02b805f0336 0xcc0b880ef03a2 0x1f82015c0bd0186 0x9404981dd00be) (w 0x1c84015810501d2 0x10fc03a803302e2 0x129c05e80c3011a 0xcc0b880750132)) (q (w 0x1d640e8abe8057 0x1e4c39288e50e15 0x2540cdc241011b 0x1541c98341006a) (w 0x2f423c87c903de 0x17409981390186 0x2c0c38e85e50e42 0x2c7c3c080150056))) (q (q (w 0x15c144405582e2 0x1e0434680c10266 0x540158b0302e2 0x2174346405580aa) (w 0x5c43c0813300ba 0x1d400a802b1606 0x1a3415587290ba2 0x4dc099839f00ba)) (q (w 0xac581871d0bca 0x5c458f8781002a 0x23203ac055005a 0x4e404a80ed08f2) (w 0x30c060868d00ba 0x1c742f2872100ea 0x1e0400a802b1606 0x1540168171163e)))) (q (q (q (w 0x25423c819a80eb 0x304346805d0272 0x5c42f287210186 0x1ca42e8881c811b) (w 0x4cc07f839f08ba 0xb403a808d026e 0x1c742f2872100aa 0x1e0400a802b1606)) (q (w 0x2cb202ac171163e 0x540b88a7b0bca 0x128a03ac05500ce 0xa9c21f808d853a) (w 0x22c34680ff01fa 0x4dc099847900ba 0x2c7c38e81710bca 0x15400a802b1606))) (q (q (w 0xf0404d407580ea 0x3b62f2802d094a 0x1f220cdc5e50949 0x25b414e80ed14d6) (w 0x1a3402e813908f2 0x2d9c03a80bd0182 0x1c740158b0300aa 0xae00a8171163e)) (q (w 0x193a02ac423018d 0xf3425240758056 0x3b60118358818f 0x1a3209ccb371045) (w 0x205a0eec2ed05de 0x1fa456941ef8462 0xe4e2f28ad28513 0x1bc0cc82e71335))))) (q (q (q (q (w 0x3440a341998baa 0xa2c14281990216 0x193c015866b0726 0x1a2c38f86ef03de) (w 0x1b0c53685e50e02 0x666354891d0baa 0x9ca085c10b12e1 0xdbc2da42e7848a)) (q (w 0x17e417385510727 0x1a2c143810b00de 0x6cc29682bb0e02 0x5f432781770cd6) (w 0x5f459b82710656 0x175448e81990656 0x1b0c0d98a6d002a 0x60c195406f8d52))) (q (q (w 0x666354891d0217 0x5fc25c84630511 0x7bc385864f07ba 0xa74377891d00e6) (w 0x1794037871d0332 0x22fa037c6a90d86 0x1aa436186ef0462 0x1c740be8b848333)) (q (w 0x1b0c0cc810b0656 0x6cc037890f00de 0x1aa42968a6d0d86 0x6662cd85b480df) (w 0x1c9c2968a6d12e9 0x1aa403787230af2 0xa3403a406f8e56 0x14b441440758cd6)))) (q (q (q (w 0xef41be89f483df 0x962143c7930776 0x11844644289816e 0x18c448e889a85cf) (w 0xe7e1538a9886fb 0xdf209cc5e50271 0x1aa4194852d02fa 0x1c8c2bc839286fb)) (q (w 0xdf6536837c88c7 0xdf4231c1b308c5 0x1aa42968a6d0d86 0x1b0a1bec72b0b92) (w 0x1aa42968a6d08c6 0xdf421a872b0b92 0x1bc1418a6d0d86 0x29b421a86c286fb))) (q (q (w 0x54177839f0506 0x1c9a21ac06f06fa 0x6cc3918579158e 0x77453b8729086a) (w 0x1b0c00a837d0642 0x1bc354852d14da 0x2b4c377437d8e56 0x1aa4037828306fa)) (q (w 0x7d4516406f8bca 0x50c21ac5e506fb 0xa7400a806f0e4e 0x16d2231c6ef1562) (w 0x2ac414e836f173e 0x1bbc361828f0aa2 0x704113446388c6 0x1bbc23184348383))))))))) (q (q (q (q (q (q (q (q (w 0x54037829d1562 0x21c42948a56844f 0x15442bc8723161a 0x1bc51d81f50a6e) (w 0x229221ac015044e 0x7d40ee8b0d15de 0x219c2aa44639476 0xb3411e84d5097a)) (q (w 0x28ec0fa8537161a 0x28ec1b78b0d114a 0x10d423181f50e4e 0x89c00a853700de) (w 0x543fa806e844f 0x3b2037c227035a 0x1e6411284f306ca 0x232a076c5010376))) (q (q (w 0x1f244a380b508d6 0x28fc01088a104c2 0x7d428c88ad0fea 0x2a0c0fa89eb0d1a) (w 0x2d60378725002a 0x179437787e91081 0x5d458042278b0e 0x118e0fa8014886b)) (q (w 0xdec38588210759 0x19c28c83c1076a 0x1c942cb82230a9e 0x2d400a81f500de) (w 0x28fc1308a4c816b 0x1bc39288a5148a 0x2d600a80b503ea 0x18c2235c28f1245)))) (q (q (q (w 0x1d2253c02b0a3e 0x179418e831f05d6 0x29b456240758d86 0x19aa18ec0b50d52) (w 0x147e23c847f0f86 0x163e2f281091365 0x66a148c8130521 0xc741ed871d0782)) (q (w 0xc720cdc06f0e4a 0x147c39545f9870e 0xf6c38e85f90336 0x1bc3928015063a) (w 0x153c392419b86de 0x2d820cdc19b00de 0x13f439484f50fd2 0xc7603787250336))) (q (q (w 0x13f439484f516c1 0x14040ee83250506 0x5403787250336 0x14c41c9419b863a) (w 0x1aa4536819b0e46 0xe5438e40b5816a 0xa742e385cb0e52 0x1c9405a872b0337)) (q (w 0x35408640b580de 0x2212086c1490296 0x1cac0cd85e50a0a 0xc76377806f0e4a) (w 0x91425f85e70bed 0x9b413884db013e 0x1794420409f8366 0x2c0c33586ef0e56))))) (q (q (q (q (w 0x5405a831d0286 0x4345a4414385aa 0x15442f287010d16 0x6cc29884f5016a) (w 0x1bc39285010e46 0x255a086c91d0d86 0x42c0be871d153a 0x1cac0cd810d0bca)) (q (w 0x1c940ec832b0a0a 0x774178866b00de 0x12ba086c0150286 0x5408680a103ea) (w 0x8820a1c0b50af2 0x2840fa814303aa 0x1c9413c8015021a 0x17945cd410d80de))) (q (q (w 0x1bc392872b0336 0x544948a6c8287 0x163c3ca41dd821a 0x1c8c29881b30436) (w 0x18c435480690af2 0x1b0c1cf817d1472 0x540ee810d016a 0xadc5ef885c84f3)) (q (w 0xca41928279166e 0x77408680150bca 0x774113872a84f3 0x89c253866a844f) (w 0x89e37786c30bca 0x51c46080a30489 0x26d40ce85df0bea 0x1794345871f166e)))) (q (q (q (w 0x2d42a882bb0d86 0x1bc392872b0336 0x1bbc39481dd002a 0x1ca4113864f0fd2) (w 0x28c49480a08147 0x774086801504f2 0x542318a3e8147 0x14c42da4227821a)) (q (w 0x1c94395819b048b 0x89c35481dd00de 0x1bc39285010e46 0xb9404f42278146) (w 0x16e449486a90286 0xc9437787e9044e 0x28c28081d90e46 0x2d42a882bb0d86))) (q (q (w 0x5403787250e56 0x27e0ee810d09ea 0x27e04f85710169 0x66c45f80751239) (w 0xc3c03787250e56 0x1cc38540758d86 0x1041d640a3967e 0xf040a4814b0436)) (q (w 0x2cfc38580a30a9e 0x1d4114822f0c62 0xaec2f287010d16 0x27c0378725002a) (w 0x1b0c0d98531061e 0x230c572864e8083 0x154429188710d1a 0x1bc392823d0a92)))))) (q (q (q (q (q (w 0x104377809f016a 0x29943d340758d86 0x2dd41fe8325153a 0x1e0c23f866b05e2) (w 0xf042a48523094a 0x1bbc03a871d0a9e 0x2d439085e50082 0x1bc392872b0336)) (q (w 0x1efa020c09f002a 0x4e438540758bca 0x1d43188b3f0056 0x19ac08e89a50dde) (w 0xf0425285a708fe 0x66c2f285b50a9e 0x5403787250e56 0x1b0c298830f013e))) (q (q (w 0x10140368b9c8057 0xf041f3898b0e16 0x1c842a7823f0f46 0x28e1f6854e80eb) (w 0xac38e80750c62 0x1c9405a80410057 0x106298809f00de 0x14c4020824d0055)) (q (w 0x5405a806f0e4a 0xae05a8b87013e 0x25f4169811505fd 0x23c0d087a70f92) (w 0x15e453e84af0372 0x148c494854f0e42 0x7d411182210a92 0x1bc39280b5013e)))) (q (q (q (w 0x10600a802b0d52 0x1d611183d30109 0x251c3d385611141 0x88c010804100ea) (w 0x1aa405a81f50442 0x1f22020c0150056 0x153c41383b50c0a 0x7d411082230042)) (q (w 0x1bc39280b5013e 0x10400a802b0d52 0x18a45748662802b 0xae0a7818302f6) (w 0x1061868a7b0d75 0x1b4c037c5cb12ad 0x27e16e8b2880eb 0x285a05ac0271151))) (q (q (w 0xc543e8410d89ca 0x50e29785b48273 0x23720eec3c915a1 0x89e1dd83bd06ce) (w 0x8a62db80cd1769 0x180213cc32b0539 0x6f431389ef0242 0xc740f98b16863b)) (q (w 0x251c1658b0c863b 0x6dc39e880d1172 0x6dc1018a4a836f 0xd9c12880a486cf) (w 0x6fc0db82090406 0x2940de8626814b 0x6dc052831c836f 0xe418340a5837a))))) (q (q (q (q (w 0x8820dbc5b70aee 0x1b52052c1f5014a 0x130a18ec6e9051e 0xd9e2f887cf05ce) (w 0xdbe367801915a9 0x156c16784c708e5 0x1e221c9c5710aba 0x111458e439f8b92)) (q (w 0xf4e0348894875b 0x128a122c2450e99 0x15fc39343fd8882 0xaae1558a32888b) (w 0x118e14785730eb1 0xc6a253c0d90889 0x364217446388c6 0x1d4c3098758897f))) (q (q (w 0x144a261c5c90b8e 0xe1c16244c7916a 0x102c56a8726858b 0x13964b886ce89b7) (w 0xfda27ec0310205 0x5e44d043f782e2 0xfbe48c83ee8a3f 0x15022adc3870ecd)) (q (w 0x1b3a2a0c5b100e6 0x129c3a6455d8f16 0x177e14688c08b1f 0x3f4080837511e5) (w 0xdd608a81328203 0x52a116c7650459 0x1dac2da45e78626 0x1cbc0ae86548beb)))) (q (q (q (w 0x2fac2e686508bef 0x17e65a1870c8b9b 0x184e32e859b0cb1 0x27044b281790c19) (w 0x16d4182821e8c1b 0x22343984305853a 0x1d5c11886fc8c4f 0xe161c285168c63)) (q (w 0x23c43d081191699 0x82c396464f829e 0x1a2e0fa85148417 0x1d42354c17d0ca9) (w 0x88a361c6e30b3a 0x1434279470b97c6 0x275c0dd850113d6 0x1c76188814c8377))) (q (q (w 0x16dc183892707a1 0x7ba390c5b50e3f 0x19aa0f7c7310ebe 0x188e31186411802) (w 0x190649385770b85 0x1a723afc89f0e29 0x1e0658787678b8e 0x2a52311cb1b0c45)) (q (w 0x1d6a3c2c7ff07b6 0x188c59a44c38986 0x60c0c0817b0296 0x1ffc03380a1029e) (w 0x188c4ad87c68c47 0x249c3ff83db0f0a 0x1c7c2c185770b02 0x1ffc49346238c82))))))) (q (q (q (q (q (q (w 0x1c623c5c5770f0b 0x1e6601c87958b8e 0x188c3dfc71b0aee 0x1e663cc871a8c47) (w 0xa7c51b827b1031 0xe43ff8af50536 0x2df4284427b8546 0x1e941ed823f0aee)) (q (w 0xcac2c0878b02f6 0x190431187bf04f6 0xbb43b38c3084f7 0x18f4600865a8547) (w 0xe438f85c70336 0x66e32085830aee 0x1c6c3fe8c09047d 0x53c29b82a30336))) (q (q (w 0x160c2c081810306 0x15dc01c827b0c82 0x9ec0b2878b064a 0xa8a0cdc71f0142) (w 0x5940cd83251632 0x5962bb803904f6 0xa6c3c083210491 0x5943cc8039053e)) (q (w 0x15dc320827b0f16 0x1e04151805082cb 0xe40b28aa1028a 0x1e0a028c57704f6) (w 0x2b4c05041658882 0x9263d5863a8337 0x258a13dc2cb1495 0x182c3d1429b8782)))) (q (q (q (w 0xa8e09085fc853f 0xa8a190c8610c49 0xd1c21442a3823e 0x16f42d8893e8853) (w 0x182e234843c8a13 0x2e52102c4d10409 0x54c31646238882 0xa72320c67b0cce)) (q (w 0xce45ae4395872a 0x1e2e595829c8ecf 0x253a063c5d5018d 0x14cc1f045d582f2) (w 0x1e661868b1a87c3 0x240a01ec5d10079 0x5fc1b345d18bae 0x8b657a822c86cf))) (q (q (w 0x10c210bc313042d 0x14c444e443187b6 0x1e9618881468baf 0x1eba189c3131199) (w 0x15b414e47af853a 0x6260c485ee8adb 0xda1cec5cf0739 0xc444114037866e)) (q (w 0x1e7e0b8879e8bdf 0x421f7c33707dd 0x174c2da40118a5e 0x1e2e3c585c28ba7) (w 0x155a01ec5870079 0x173c3c445578b36 0x175e18785d68f7f 0xfba01bc3eb006d))))) (q (q (q (q (w 0xa9c00343ef8676 0x2fe41ff47c9855a 0x1fa657d871a8fc3 0x1b121c9c3930ac5) (w 0x85a2b1c6cd07fe 0xca23fec22f00d2 0x5ec25a480d82e6 0x206604783f0902f)) (q (w 0x6040c185c704e9 0x176c6098275829e 0x1441d085c70e92 0xe42e185830902) (w 0x176c609481d8f0a 0x20743a288218902 0x208e3c280390b86 0x60c32d82290c79))) (q (q (w 0x207460888230302 0x20763c2803900a2 0x60c31e82291821 0xe402881810cb6) (w 0x8a402848238f0a 0xfb431e80c50e52 0x12d422d865b096e 0xe42e1882311c6)) (q (w 0x1ca63c28745103a 0x12d413ac58304e9 0x1972411c0510742 0x238c395845b0452) (w 0x18fa114c749018a 0x9d425b822907da 0x170c39485c71046 0x1e1401c80510742)))) (q (q (q (w 0x171c31e4039903a 0x15dc01c40518c7e 0x19e42e486728073 0x1b603683ca8453) (w 0x9d639b859d0db9 0x11fc23a87d30cc9 0xe64328472988f2 0x1a842fb439997da)) (q (w 0x1d26397814f17a6 0x4da3c2c1d90569 0xa64374481d978a 0x5cc4a448238c92) (w 0x21860848a629053 0x1e92433c1ed095d 0x2404248858196 0x32c5a1488d800a))) (q (q (w 0x226e55586fa912b 0x1d5218ec31d0d75 0x227636686f7051e 0x1c5244fc77d1211) (w 0x37405c48a180e6 0x199417586ea8173 0x14bc3a742db85b6 0x283423b48b58e32)) (q (w 0x256404e48c988ea 0x10e43ed88ce91bb 0x1462467c8f7070e 0x1f42472c513040a) (w 0x14a437a47d1843e 0x14a43a848f38dee 0x167c36749038eae 0x25fc36949098d76)))))) (q (q (q (q (q (w 0x79c01c8014921f 0x19742ce864883cf 0xdae1b586d89233 0x24760a786a10f41) (w 0x249e315859d0c7d 0x24b6332859d0cf1 0x11ea49fc57117cd 0x11ee2518783078a)) (q (w 0x84401f81fd0311 0x247434741fd968a 0x253e08e8ab4923b 0x1f3c4abc2e71219) (w 0x7941f4860c92b7 0x4a6173812883cb 0xfba1bac0bd06e9 0x23e41ee83e307da))) (q (q (w 0x2d5a1f7c9651572 0x77c28c405380a6 0x1cee294873a8c1b 0x27724afc52f0c99) (w 0x13dc504496582a6 0x41413280fe92e3 0x195c1be819a84cb 0x16d20cdc29d0c96)) (q (w 0x57c314497f927e 0x554339498b8d7a 0x26ce06c85e69337 0x198a4f7c3950451) (w 0x155e2ab82430b02 0x273a405c80b0dd9 0x150a4e7c341112e 0x14941a0436386c6)))) (q (q (q (w 0x131428c45439372 0x27d62878aec9373 0x14c443180810141 0x1af24ffc6f5043e) (w 0x28b656a8a0d8afa 0x28e62bd86ef00ce 0x243440484610a7d 0x53c3798481090a)) (q (w 0xa6e14d84b288c3 0x192c497842911d9 0xa6c21f842d019a 0x233c376827f08c2) (w 0x15e437a86ef0de6 0x3645064429829e 0x1bea259c441085a 0x1bc437784b30ae2))) (q (q (w 0x10a43d0807b04fe 0x5c01185790af6 0x28e40338005003e 0x12408b87d6802f) (w 0x12ce3d389468853 0xe843e88087179a 0x23643768863002e 0x11dc026853f8dfa)) (q (w 0x25fa506c0170852 0x12fc35e87af129a 0x87c14e886304fe 0x1bc426a8427002e) (w 0x1dc3d08a2c897f 0x1f5c5438485097e 0x10a450683fb081a 0x10a626a801700ce))))) (q (q (q (q (w 0x243225fc7990da9 0x23c4230894d806a 0x33432587990c82 0x87c087814d0192) (w 0x2022230c6670de6 0x2b5432088f112ae 0x118436a82510d7a 0x24025804d08ea)) (q (w 0x12e21486f300ce 0x12c3eb840d0a7d 0x3fa025c4d5002e 0x23b4497829b129a) (w 0x12fc0a788f11012 0x1bcc03386ed010a 0x2804486404d8cce 0x202446788ed125e))) (q (q (w 0x1e34379814f11e2 0x2b436a804d0f32 0x1f5c206811f014e 0x10a4333804b0092) (w 0x1bd200bc01700ce 0x202200bc0170af2 0x15ec377404b890a 0x14c426f4017802e)) (q (w 0x166c37e404d8366 0xa742da857b0df2 0x15fc37a8531043e 0x76e0ed83768537) (w 0xdde37b815f0c71 0x1bcc316843517dd 0x188431a84348853 0x10a6214815b02be)))) (q (q (q (w 0x22a2014c02910e9 0x118601c87d700f6 0xd5c4a9807b0efd 0x118601c87d708c2) (w 0x118225fc8130f19 0x12fc56e44618afa 0x12fe19b8ae3080a 0x2b4226fc3dd0a3d)) (q (w 0x2db43eb451f8882 0x22e4601453f8072 0x20452a453f8a7e 0x47432087aa8c6b) (w 0xe1c2be88c90212 0x1f5c38f86350142 0xe4230853f0c5a 0x1c7c18280a088c3))) (q (q (w 0x77c3fe8bae8a7f 0x14fc05088a50a32 0x18da29fc3870e3e 0x28429f85310f56) (w 0x47433d81090e3e 0x18d42c083871192 0x14fe2be84610072 0x2a5445283df133d)) (q (w 0x18d603d857d0b02 0x14fa33dc41501fd 0x14fe00280030c6a 0x1c8c3a781650e5d) (w 0xe745e987708c6b 0x2aac14e82311512 0xe740b18730873b 0x96e2be825a873b)))))))) (q (q (q (q (q (q (q (w 0xa0233dc41b0cf5 0x160c29f425b84b6 0xa042be8be68503 0x1bbe2c188448503) (w 0x1c8e28c8a3d0329 0xb2c23b80b10321 0xe1c14086ef0e46 0x64439147718afa)) (q (w 0x1dc441583870502 0x652391c7710fe6 0x1cca3b8c5191486 0x121401e87370b36) (w 0x15dc17f82c90b02 0xe423a8aff15f2 0x1bbc3b881f503e2 0x15f414083870e46))) (q (q (w 0xb2408f81908593 0x15f41c386ef0ee2 0xa062be8be70502 0xb2605880ad11b1) (w 0xbfe37981550cdd 0x2f22377cb990609 0xf40e246f385ce 0x19c20e9c01b03a6)) (q (w 0x1dc629487238afe 0xeac0fa81c10c0d 0x14a42ab86708383 0xfec47581c10cca) (w 0x19a43dc86710f1a 0x14b429585290cc2 0x70633b847912ea 0x110433587710b69)))) (q (q (q (w 0x19b42cd86770b9e 0x155c29c85b48aaf 0x166c2e7866d0382 0x10e458a41c18cee) (w 0x12f42a983fb1346 0x19bc2a8861f133e 0x14ac33485670b36 0x12f629486710a6e)) (q (w 0x12f229cc5890a29 0x19dc0e089750ee2 0x12dc55d84b48383 0x172c29d85ae897b) (w 0x154e1a18b408a77 0x1cd22abc1df058d 0x1626362865110fa 0x128a1f7c17907dd))) (q (q (w 0x64250875b0b42 0x18ec42187328b43 0x19646168bdd0302 0xe436785b1112a) (w 0xd9440c46078032 0x153c256822d087a 0x165c2058a41015e 0x22b4525862505a6)) (q (w 0x16f430380a103ea 0x237c2bf83a10072 0x12b65f384c5039e 0x181e06284c91571) (w 0x184c3d984490b41 0xca4619832b055a 0x1b3c3a086070e66 0x21ea2d0cbe70072))))) (q (q (q (q (w 0x47430982cf0526 0x11fc33a817305e2 0x21c401c86cf095a 0x12b65f3875b084e) (w 0x25cc0c28c2d0649 0x280c151811d0596 0x12b438b838710aa 0x13143a08be711be)) (q (w 0x168443841858e66 0x12b626281cf084e 0x6453883130d69 0xe1c07d45a1898a) (w 0x642de8be70b42 0x196406581830c76 0x61401c86cf0302 0x130c2da40fb895a))) (q (q (w 0x12b628584f2830b 0x5ec0bc8c190df1 0x251c56c88de89e7 0x7d452587f513f2) (w 0x14e4494450b97ce 0x30cc49445a183ea 0x187e2d088a515de 0xc1c01c83110d9d)) (q (w 0x14144a887588cc3 0x198425085b48cd7 0x1ece33085b48ee3 0x19840a588bf0b1d) (w 0x8cc03480390d9e 0x60444a86588467 0x18ec11986b48b1f 0x2d0c38b4233829e)))) (q (q (q (w 0x1c9c07d85b48f73 0x198425087b901b2 0x14cc0a780390d9e 0x163c39947b98e2e) (w 0xe436787170f72 0x19840a5458f829e 0x1fce05b88d88f73 0x8cc3a9858f0166)) (q (w 0x230432c42338d6a 0x5141958283185a 0x30b22c7c0390d9e 0x8cc2c747fd9122) (w 0x26643fc4233847a 0xcaa2c7c17d0ffa 0x19640658661086e 0x1c5a21bc0390d9e))) (q (q (w 0x32c35a8b4311b2 0x53c01c86cf0cb2 0x2a4119858f086e 0x2cc057824b016e) (w 0x2b8c38b40b3847a 0x1d042f3806700e6 0x32c193814f0467 0x97c30786cf0d6a)) (q (w 0x10de01c80b304b2 0x1ee22c7c44100dd 0x14c442d45e78032 0x19842f380d90b6a) (w 0x1a425080390d9e 0x36411945e78c76 0x1ae43a980fb0e4e 0x18ec2f3862503be)))))) (q (q (q (q (q (w 0x6401c86cf02fa 0x19644bd8733064e 0x97c30786b5086e 0x8ce01c80b304b2) (w 0x1d3221bc9910cb1 0xe427245e78ae6 0x19640be824889cb 0x1ad4330832709ca)) (q (w 0x2cc12c825f0c1e 0x47433a81090072 0x2f72059c0190466 0x8ce0be8145185a) (w 0x18ea124c1530f55 0x1ad433082490466 0x19d4178880c8493 0x175c42d42498492))) (q (q (w 0x1a401c86cf06de 0x8cc16981df0c76 0x2cc12481090d6a 0x1b3c33087b08467) (w 0x23f2124c6590072 0x922272c4b5123e 0x244a124c0190466 0xa8c3bb88a90b5a)) (q (w 0x18ec38b874115c6 0x924033806900e6 0xbc460542498d6a 0xf04335854e8b5b) (w 0x2a02335c733094a 0xe436787b98cc2 0x1ad411980190cb2 0x11fc33547f98e2e)))) (q (q (q (w 0x8cc32c873302ba 0x30cc3ad8bbf0cea 0x19ae12480b3059e 0xf6c42a85011811) (w 0x30cc33587f9047e 0x9240598741059e 0x92408489b68493 0x1b3c3308bbf0cea)) (q (w 0x8cc32c80b30072 0x128426187328167 0x28ca059c0b30467 0x1284093424984ba) (w 0x14cc05981278cc2 0x2434602425d8d6a 0x14cc0c24497892e 0x2cc12e873317ce))) (q (q (w 0x24320c2c6610d6a 0x6c622c84830362 0x52a12ec2c51805 0x1d0422cc147122a) (w 0x1b3c06580190cc2 0x130e0c287170072 0x1da419488370d55 0x5f41c3825d1446)) (q (w 0x61438b80b30e82 0x9120c2c4c30cb2 0x216a122c6b50cc2 0x1ad4330806912ce) (w 0x18ec00c80390d9e 0x61612284d5030a 0x91642d84410eb1 0x8cc0598be70309))))) (q (q (q (q (w 0xa640b68c0e8167 0x197a0c2c0b30df2 0x11e4261c38716de 0xf7c29e84a30cbf) (w 0x2cc37c816d053a 0x6160c287530892 0x1d6a335c29d0f65 0x19ac5ca8acb0b46)) (q (w 0x11240c287170a66 0x196435a86610532 0x2320c2c0b30df2 0x23605986f902da) (w 0x12740468aa510dd 0x2360c287590cb2 0x16d42f3c5310bcd 0x2cc14e86b50cc2))) (q (q (w 0xf7c26146ab8eb2 0x61435544c38e2e 0x5b43dc86b48d57 0xeac26180b30df2) (w 0x15dc367893f08f2 0x6143ac808d0d56 0x15dc3678a070cb2 0x5b435a81850eb2)) (q (w 0x23605986f90cb2 0x1b3a0c2c0b30cd5 0x5b412943ab8aee 0x1be40b683ce84a7) (w 0xeac35a80b3053a 0x1be431d82530eb2 0x23435a80b3053a 0x23d4486408d8cb2)))) (q (q (q (w 0x12b4185416d870e 0x180a129c3370696 0x1ad405986f9053a 0x1b3c2bb87588617) (w 0xc2c1d5c28d0532 0x1be432c863b02d6 0x5e45fe416b8166 0xf3e60984b68617)) (q (w 0x1d6c185808d0e66 0x1ccc00c866107da 0x5ac05986f9011a 0x2345698752811b) (w 0x2cc37c80190d6a 0x2cc37c86590756 0x267408487aa811b 0x8bc4c4875a82d7))) (q (q (w 0x10d40bf86750c76 0x1ad43308741092e 0x23405986f9053a 0x174433a430b8032) (w 0x1d4c00c84850757 0x1ad405986f90616 0x5d41d544ad8eb6 0x643ad84ad096a)) (q (w 0x1d4c3a0808d130e 0x1ad405986f90616 0x1ccc1e385408617 0x2cc37c82310616) (w 0x2d433d43ab8d6a 0x1cca05ac02d00f6 0x2cc18580190ff6 0x136c46c44ad88f2))))))) (q (q (q (q (w 0x1252261c2a30bfa 0x1b9c12e88a5094e 0x1b3c18587330e82 0x15061d587170502) (w 0x106c4e582830bb1 0xa8c3c6835706aa 0x2b8c2a18341095a 0x156c3bb88a90776)) (q (w 0x23418587330e82 0x1ad405986f90462 0x15041d58717070e 0x1ec03b84c28463) (w 0x1b3c2a0823100ce 0x641d587170502 0x23dc30a877a8463 0xe1c148833507b2))) (q (q (w 0x15ba148cbe70e82 0x1cc41984790666 0x2f9c08e82910e2e 0xc2c39982310cea) (w 0x1ad405986f90a6e 0x1ad4330852d0b6a 0x4d2118c0b3053a 0x3fc1fb808b1026)) (q (w 0x28ca045c171017a 0xd04011805d006e 0xb41f280990136 0xff2011c1710e82) (w 0x2cc00c829d0cbe 0x15fc393830b0e66 0x1ad201bc53d07be 0xdc3ac42918bce)))) (q (q (q (w 0x14cc3a687170522 0x8c43a986b50a62 0x8c401b87528523 0x150c0458886806f) (w 0x22944e289410546 0x2dbc2fe82c9006e 0x1d0429e8a95070e 0x8c43a9808d0616)) (q (w 0x102c4d98726806f 0x47c01e84770d9e 0x6439986b5000a 0x994011408b8616) (w 0x232420b81710efa 0x1d0423b888708ea 0x2924046802d0616 0x198460a808b0bfa))) (w 0xdc38b80730032 0x1d4c45281cf0d6a 0xa440c28be70462 0x47))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,2312449737063961360003637638086690),(10,14362787926),(11,133603548848192),(12,16241279009),(17,4908912639373371405796992418259058),(20,69521130766660912129826958),(21,557131355064557495367439441974),(27,73147686864560518352281714),(28,1581239),(29,1085459878837821574),(30,1035928528602734689),(32,100066296062006),(33,544755279439118145865691332752),(34,7453178230496528367648),(37,1013431425079377953),(38,463924642386993199),(40,136349106577424),(41,616566985831280376637992591560),(42,995394484165582994),(44,58337054090517623562469515),(50,51989713904173907562283144),(54,4169428079254035619857),(55,563003285641101341),(56,1085491220019675281),(58,6715051740376267489309),(70,133052585148530),(78,123155772473377),(79,4612235493320014774298),(80,11677450286),(81,132506722246801),(82,1080966727188471920),(89,133053860397170),(90,64383085352811203048644743),(92,64987511238522682488291475),(95,64383048328715367900954771),(98,8892357587952868188320),(99,508960090381090833),(109,1026934527917342874),(114,842270998598443155),(117,1008923972597653593),(118,72846304045474638944657577),(125,8929309617396072276082),(128,564567458592767445992035500180),(133,123708011643025),(134,128107467563142),(147,1089973372056354913),(148,8412728721887661858961),(150,4624936607492623158634518515122312),(156,67077591801918),(160,8412728726285708402833),(161,576527829425578046),(162,106115422855328),(163,34087008157718),(164,34087008157710),(165,34087008124942),(166,34086605471758),(178,4722911471756710117408),(179,1080949682677350433),(180,67077793128495),(181,564563831741593629520526835729),(182,8892357587952935297231),(194,1089966775523491950),(196,30225064158939170161885194),(199,842264949942206598),(200,94018043199622),(201,6899906538516784431238),(202,124804368777350),(203,131951194357894),(204,576529479498580030),(205,594269254196090898951316963352),(206,614073271218727776875710906400),(213,67128488540726146973396103713404551202),(215,9187487461137498480736),(216,1121528813669064864),(218,10847144907794660253702),(219,1499199),(221,1085494517078286505),(224,74959156763271189135605788),(225,7416487435122425118868),(226,1035927981128999046),(231,16175087821),(233,1035919732711039073),(235,106114214789257),(237,128102769434758),(238,4464548963385379913745),(240,9187505493131415617696),(242,9187505493128194007185),(243,14362820694),(244,111611772813446),(247,594278925122996459962341048334),(253,9187505493132019581043),(254,2474701577789425112011351532093480),(258,130304208887976),(259,1089973372056379502),(261,125909115338785),(264,549472143847866410),(267,495422350444281870),(268,1013430876330533009),(270,1035913683047555097),(271,12885426239),(275,8412710712440176369806),(276,131951865372700),(277,122105197422654854925770786),(278,16175046873),(280,1089966777066995825),(281,16241401970),(285,2271877479334687806636249575604240),(287,132506722246863),(288,1085492868750647441),(290,9150674994348769943641),(291,1089988770118361227),(292,1089965679098871861),(296,1094477526070542490),(297,596758736350695166353352499366),(299,1089973376620331187),(300,1089971177462849682),(301,56221839838157080735432850),(302,1026944973747470510),(306,7969808679346279465096),(311,30790016974870),(314,123157785567328),(315,123709421101171),(316,12349341825),(317,103916399616155),(318,6899906540717217079435),(319,8486466157489234174016),(320,13893034107),(323,8523422699330978586766),(324,1089987120515678387),(328,1089966777066995823),(333,118210385412143),(334,1572993),(335,8892357587952331227305),(336,131949650665584),(337,1089973924563828850),(338,65288746528717261354746001),(341,41377130217061116285878842228112162930),(348,517961789863297079),(352,4501523500931586908202),(353,136347697217651),(354,125359493865611),(355,549471593488007194),(356,13892771987),(365,102265050898493),(367,517946946456313885),(368,562982942729912346),(371,123708548259985),(383,125906967560225),(384,68726859243579),(385,544971292731113504),(386,105561304449071),(387,1572927),(388,6457000004019665985562),(389,133056007880818),(393,25840670916625),(396,1026944420635943057),(398,9150449853955188408377),(400,40212940133746311348587724566193029134),(418,14094393483),(422,123709018079389),(431,8486430117692468551751),(432,132506654941329),(433,38689795687273684596760624),(435,1026944423991386257),(437,113262180917326),(439,1089971173032910862),(441,119309226336310),(442,56826413324833400894414988),(443,1080969473349779489),(446,56523739003906202853113888),(450,129756130787467),(453,114363102011531),(457,8966135548799899549850),(458,136905372737665),(460,123155772538913),(461,1013430876196044941),(462,5030631862445970881592182605996065),(463,563017031214751806),(468,941312800562167878),(470,544983388365709337),(471,1116998272919207993),(472,463918595677175855),(473,133605428486346),(485,4169428079254035374094),(487,132506252345504),(488,1491007),(489,508963386433069073),(496,43435675926575),(497,1026944424327389329),(503,1026944424528289937),(506,1080987069898670224),(507,65289410557456870878118033),(508,72543814313632103021019278),(510,4722911471757045719072),(511,508960090113040416),(524,16443416783),(526,8154420235271450837128),(530,3800425643785434095641),(532,8892344059007815778337),(533,106115422945461),(534,48384350666774),(535,47834259308566),(536,8892357587952868188367),(537,125359426838743),(538,1085492869622636697),(539,73145620410327918845362202),(540,1026944424327389391),(541,1080994216724144288),(546,133056410042454),(556,1026934518654959638),(558,1121521666105114777),(560,7896138809285666750528),(561,4908915091071686466367242241499168),(562,136902150979737),(563,14361845782),(565,4464404833902378016800),(573,8275540068722560238990303989088288),(574,122408351372412926619615298),(584,614090799757528876717321748497),(585,544988886527975456),(586,53330273607702),(587,1085492869622661273),(588,1013430876867133593),(589,74960522097089057706442904),(592,133049564938337),(593,576514084792107040),(594,576514084792041504),(595,1089998111067529239),(596,1080980472493310064),(599,1035927981598785704),(601,8965959889170763694214),(606,8412728728487885799577),(607,73450656216266866485739655),(608,136355079839911),(610,1859799),(611,68311761869355209122775088),(612,1085492869623161041),(613,37480722217142522764345388),(617,47832447057946),(620,4243142982560129671193),(621,73147797274775991578001422),(622,36574175502955780592230438),(623,1013427028039540881),(626,75264044999739153071734929),(628,128106460790951),(631,133056142303399),(633,73148313846684093688717361),(636,13282160193960348811304),(637,33853944681719847509622818),(638,65289410679054060817121415),(641,495439944778072081),(643,927843786074480655),(644,4538444013425616412704),(645,8929309604750480867451),(648,1022428728394137754),(654,53330005139470),(655,544988887064903712),(658,14564319433),(659,131957301805228),(666,14905473675745324285998),(668,131956563484842),(669,309521886228307428464094838833),(670,132505043869835),(671,963884132261617799),(673,125358889885900),(681,896276804288462862),(683,770182610449481754),(684,4501523521823851372599),(685,13893181582),(686,73146727507738756750254118),(689,72543814137926288356589600),(690,1121523865061097589),(692,123709018054801),(693,463919145969901590),(694,75263934148117033045467265),(708,614085966046746478339783376934),(711,4612231007314452414493),(713,9187505475537685831852),(715,1049465169229766826),(720,131956563468463),(726,106115422724241),(730,70376932360254),(733,74960522092585458615976088),(735,4501523500381562552346),(737,16644964481),(738,74960263297668294092652576),(742,123158188458017),(745,549505682375188542),(746,8301958157414907936913),(747,463901001343385614),(749,1085492869623087313),(750,14942159955973048975366),(751,35737819299865),(752,15089887040847405711394),(753,932325396946477102),(754,14362001441),(756,14942313105852063088706),(757,120956615057555),(759,355814610286411798),(760,1013428677307007121),(761,57128423418805974448898184),(762,8855473078960982540350),(763,1035951069798907937),(764,8265069139324829958166),(765,1035908187906162790),(766,1089951383434608754),(767,102816082608270),(768,1080944184179867760),(770,133604220297363),(771,8892357587952532553888),(772,1116972981198831736),(773,8154433776310258548886),(774,15168258091),(775,1089975025887764626),(777,133051108515864),(779,47832715468825),(780,436892598725197841),(781,48384350666807),(782,927827295346475041),(783,8929305101701414772850),(785,544999333096513592),(786,8929066404872709161106),(787,8855446079355061403737),(792,1080969472007086127),(794,614087780985281643245237567520),(800,105563586428961),(801,810742502202212376),(807,67707963330605608711839777),(816,16241279039),(821,1089976671128141934),(831,819735405792378934),(833,837749804301860922),(834,1085491219147604166),(836,927821796849270862),(837,129757540212911),(838,963869287847886934),(839,123155504037921),(840,1026919683100868776),(841,16175046861),(843,562985691509030944),(844,1035951073422860384),(846,98967590600828),(847,9150675030637351862389),(848,106114214789273),(849,8929156479064548163719),(851,68917073743773313178796185),(852,8486371557154893905944),(854,1089992070465749194),(856,126457662636143),(857,842273747645841542),(859,554655474912249347053079101473),(860,62125561430033),(865,126456320450662),(877,73147612721771263569043518),(887,1080977173152481327),(889,8412728726285708370065),(901,788223397439209494),(910,30238314774542),(911,63),(912,8590934126),(913,118207969804316),(916,61057616682885269330567226),(925,126459206049903),(932,1035951070939758625),(943,131955220815950),(944,75264044999739154682732704),(945,131956832059503),(946,125359158403281),(947,136905372737737),(948,12953493664),(949,131956831797359),(950,83018429882400),(951,133055269396603),(952,1089938187684266081),(953,9150621011629736509529),(954,783720353071489158),(955,113813211979918),(956,113813212225681),(958,1026940026482163865),(959,132505043869838),(960,1116991675178483841),(961,576514084523606048),(962,9150634504838647824564),(963,35736275566606),(964,576527830096863294),(965,131953811882113),(966,14765670607),(967,1026940026280878283),(968,16174940365),(969,1026937277300465809),(970,1117005965943611470),(971,1040445326933483655),(972,32437740740622),(973,8855301932278463569979),(974,16174932173),(975,75264524574524632911257745),(976,123158188392481),(977,1085495068847775956),(978,30238717460502),(979,1094477525801844870),(980,47832514355250),(981,279249017567920145),(982,8892375605099619737734),(983,74961887183172657987985472),(984,279253415614423054),(985,1089941486756053102),(986,517946396499173401),(987,563003284097818680),(989,1085497268139466959),(990,1026944424863858842),(991,549505682576826430),(992,4612231007312976240695),(993,120959836577949),(994,1013424278857842841),(995,1085491219751624864),(996,8412584594056007590023),(997,38690090632502035968426009),(998,1085491219751575712),(999,1026944424863801489),(1000,105561304449088),(1001,86322065752122),(1002,80273610948732),(1003,864771402066083904),(1004,1008886590141939808),(1005,1026944424931369167),(1006,1040449725382910154),(1007,8412584596256037658792),(1008,64683139718089551261589536),(1009,8301989711202151415872),(1010,1008919579114192929),(1011,123709555318944),(1012,7600617052554576388128),(1013,9150593984536427307062),(1014,9150593972441799458873),(1015,16175136941),(1016,4722929496602459209788),(1017,113811467223187),(1018,12550791334),(1019,132506722050247),(1023,16644833409),(1024,131951596937240),(1025,66801121396443998319747208),(1026,133056008208589),(1027,9150404751430206750752),(1028,105563586494497),(1029,927847086555775009),(1030,106115489833113),(1031,105563586265121),(1032,9150593984536695742522),(1033,125359158263965),(1034,927847083804196911),(1035,1013430876934512797),(1037,68727060938811),(1038,544751652587908354480348020884),(1039,1022377595532795942),(1040,1085492869623160992),(1041,9150422813657874776121),(1042,7563885732483294199948),(1043,113812004266123),(1044,106114483200153),(1046,1080990366889271354),(1047,9150512907648506642489),(1048,1035930179346415643),(1050,842269348727021703),(1052,9150598488137598763160),(1053,1080987070167130256),(1054,1080990369439408224),(1055,1040445877024596103),(1056,4611978786491785805853),(1059,517946946456313882),(1060,972895731307823254),(1061,1116998273120780461),(1062,68916704763853643288092822),(1063,508960090112655377),(1064,65289705903524282327285908),(1065,968387732895285383),(1066,125358755668122),(1067,65289669010057027776749704),(1068,70376932360251),(1069,7651246166),(1070,102816753819802),(1071,4243030392569378160662),(1072,698101377112858656),(1073,1035941176878686272),(1074,1085495067438309519),(1075,1035927981598810280),(1076,455612715245090992391564951686),(1077,8053899350),(1078,16710942806),(1079,16711041110),(1080,8053997654),(1081,7651115062),(1082,8486466158039661658246),(1083,78619242397722),(1084,7121262959953581621264),(1086,4464503913093844484121),(1087,1035945575932084363),(1088,770182610516664346),(1089,1013428676904624273),(1090,30238717460505),(1091,1008918480274292890),(1092,70377133686843),(1093,1116998270905163831),(1094,113259563843727),(1095,869296995013304476),(1096,106115422855322),(1097,131956563747018),(1098,355814610286411801),(1099,1085492868750647503),(1100,8892393616199191724176),(1101,1117015865776078881),(1102,9150666030035837517881),(1103,564565645203929936007949082760),(1104,1080977167783157775),(1105,869281048066981904),(1106,16242229475),(1107,15167873163),(1108,13893157006),(1109,113813010899079),(1110,12550791310),(1111,38689795687284129957158959),(1112,517946396499173414),(1113,819708464468508697),(1114,1117019165250486383),(1115,2040035),(1116,1859767),(1117,118211057508499),(1118,124807523049625),(1121,66524144877593),(1122,391847254589382670),(1123,517946396499173398),(1124,1089988771125084306),(1125,120960373448851),(1126,279249017567887377),(1128,74961665921321318558793817),(1129,927847086018904097),(1130,1026944424595808416),(1131,1085491220020134095),(1132,14094557338),(1133,905332938857848998),(1134,8265010639266032779297),(1135,132506319282349),(1136,8412728726839155613899),(1137,8892357587952868163744),(1138,124258371403944),(1139,133605092835482),(1140,127008023109774),(1141,14765605011),(1142,15101214925),(1143,7084252354570109820987),(1144,123158188490785),(1145,1080990367291924544),(1146,1085485721589465289),(1147,13960339654),(1148,1026944424662982860),(1149,132506990682319),(1150,1121521666642092236),(1151,4612235524110098907218),(1152,1035930177131929702),(1153,131956831387759),(1154,14094540954),(1155,71633577741666679998275676),(1156,1089973376619864118),(1157,124258841370826),(1158,125359426871496),(1159,102266796204086),(1160,123709823721632),(1161,131956563632332),(1163,9150548933144977547322),(1164,102264782938136),(1165,4538335941879778246681),(1166,123156644888609),(1167,1013430876196315281),(1168,20771215915288153484462613428554760226),(1169,4464404833902378024992),(1170,436897548205604886),(1171,102264246067216),(1172,12617998511),(1173,32437740716054),(1174,102265051373596),(1175,1026944424662892697),(1176,11745468558),(1177,32437740740630),(1178,85772108693537),(1179,114363102093451),(1180,8486430085806564032559),(1181,927827290380312609),(1182,1035941176476033082),(1183,16711630971),(1185,355818457570394129),(1186,355820106837835793),(1187,102816284008602),(1188,106114483224733),(1189,85217990074400),(1191,1026944422649266333),(1194,9150404801458388541468),(1196,106115020071065),(1197,125359426314385),(1198,576496490458243089),(1199,927825093571960856),(1200,8412557571358597644445),(1201,463918595744325646),(1202,6641602578040792293393),(1203,391847256132943886),(1204,1080966173405634672),(1205,8929070911221921120426),(1206,106114483200145),(1207,4464391319254533873686),(1208,36574175471421786570547247),(1209,114363102478471),(1211,4722911482202070376473),(1212,132506990534801),(1214,1026926830463344800),(1216,1035945575999725773),(1217,103366643802266),(1218,130307229155533),(1221,864791193677381665),(1222,544999334170386520),(1223,475421870977296535680889659425),(1225,9150666047630171045977),(1226,7084391996402779259034),(1227,9150404784419448447030),(1229,1080949679992610849),(1230,1026935627563204762),(1231,1090003066387349711),(1232,123709354016928),(1233,123709354033359),(1234,869297544366366874),(1235,12953550881),(1236,16175112400),(1237,355818457570426897),(1238,436883250863095830),(1239,436896997308817433),(1240,4612230989720387510304),(1242,4612230989720588820512),(1244,14430060714),(1245,116006597615641),(1246,1040445877025063113),(1247,563016481593065532),(1248,1026944424931295389),(1249,102816485294234),(1251,549501283456376894),(1252,96218677207186),(1254,114363102257297),(1255,9187564041576107335884),(1256,1049465170840576134),(1257,391848903856824334),(1258,96218408689799),(1259,132506990731433),(1260,1026931779137937562),(1261,127005338247303),(1262,810742502202245148),(1263,7121294492848293650486),(1264,927841586246377526),(1265,4611978784841914384401),(1266,8597119600884155211944),(1267,1049465169229701254),(1268,7637771781922016583734),(1269,127005338452137),(1270,136902151209129),(1271,1121520012743417884),(1272,544755278406032920444406988938),(1273,869296444452053046),(1274,8892348570856867586191),(1275,1085481323207401670),(1276,7084391993653597536410),(1277,98416425255046),(1278,1026934528051200142),(1279,8486367043658990870592),(1281,15168299178),(1282,8855274904080005603375),(1284,3837386685927263756335),(1285,1080988167933608090),(1287,8486511180284925698087),(1288,8412728729037776216221),(1289,8412728726288862544029),(1290,113811198886023),(1291,1049465171377447046),(1292,6973707030560253272199),(1293,15168282794),(1294,123159127793742),(1295,113259361722383),(1296,463901001544753174),(1297,106114214731921),(1298,927843788289327131),(1299,1080966175620202523),(1300,1116994970424639603),(1301,132506319298733),(1303,62266764079580672197779488),(1304,309522188754829154913249329184),(1305,1089970077414260850),(1306,837768498281513018),(1307,1026919682832433320),(1312,120960708993171),(1315,7674633752569162375303),(1316,85216312164366),(1317,102816082641051),(1319,111063292403859),(1320,16107962497),(1321,684613671666475032),(1324,8375664084311025746090),(1325,101716571013289),(1326,65289410570967669760229511),(1327,136355616964781),(1328,11745468582),(1331,7084360467906450227263),(1332,136902151209141),(1335,1117024664419237999),(1336,124258371461295),(1337,869297543829495962),(1338,8338869667106990973062),(1339,136902151053472),(1340,102816753770665),(1342,11745239179),(1343,96218610016391),(1345,132506319184045),(1346,120959836332171),(1347,14765236363),(1349,136905372827879),(1350,1080962878159519873),(1351,106115490029747),(1352,819723307741085722),(1353,120960373448861),(1354,13960339598),(1355,1121528813870096557),(1357,83568655515672),(1358,1117015867252736089),(1359,1121502421430018193),(1361,1035945575999725768),(1363,4169428084752130891790),(1364,47832514355238),(1366,1121520015226929305),(1367,3800466176732373311510),(1369,1008906376451637281),(1370,1026944420837302426),(1371,68917073743778261719703712),(1372,8412728725739174199456),(1374,68723436568605),(1376,927841582420713487),(1377,1026944424931434711),(1379,563016481593212990),(1380,4612235521359776063548),(1382,12953518113),(1383,4058576456583313965070),(1384,544988887132012576),(1386,47832447057934),(1387,833229156942012438),(1389,123155772309537),(1391,123708951093393),(1392,37783433413509929845137437),(1393,125358218363022),(1394,123708011520153),(1395,4464621008332886638617),(1397,131956563632275),(1399,127006143799465),(1400,4612231017210392829981),(1401,70376462598203),(1402,1974501),(1403,1035941172315086919),(1404,467997858884264306003884032134),(1405,391856601981902880),(1406,32439284244505),(1410,1117019159747502185),(1411,13892968587),(1412,8855473063568490938479),(1413,35737282199569),(1414,131956563345578),(1415,1116991675178483832),(1416,32437539381270),(1417,819743103312715800),(1424,1026919682631098536),(1425,927840490828922958),(1426,96218677321863),(1427,8486430115490425069607),(1428,549472143847800858),(1431,15168037003),(1432,117657945169943),(1433,1008905284121591904),(1435,117659959230487),(1436,123154966257689),(1437,58337017233056073467568161),(1438,1035926881885814886),(1439,132506722099345),(1440,495439394686681102),(1441,43433863675926),(1442,549472143847866394),(1443,36573806464468972835561497),(1445,78620920307744),(1447,1008919572671488015),(1448,43433930907686),(1449,123708011552925),(1450,842273747377537171),(1452,8412728729038312677529),(1453,1035911484024561697),(1455,126457662529583),(1457,8412728728487684472985),(1458,133056075317453),(1460,927843786075037774),(1461,14765645971),(1462,113811735830663),(1463,13960339591),(1464,132506252337287),(1465,1121528812259319953),(1468,562985691509096480),(1469,16174915754),(1471,8929151952371149709393),(1472,7084369427269700288538),(1476,1035951623716331725),(1477,8412728721340859162777),(1478,355820107844550678),(1479,8412728728488490205391),(1480,914291202865094670),(1481,9187577559522083152025),(1482,544999333096521784),(1483,68917073743777711762178193),(1484,131955220668463),(1488,8855256872091256094746),(1489,279236922268852238),(1490,8006706644150860906510),(1491,7600707124547123798048),(1492,391845606865502237),(1493,846779545893945483),(1496,131953878589552),(1498,355818457100632081),(1499,463914196019839023),(1503,106115422896285),(1504,4722659249833994739744),(1505,1080962878159519856),(1507,105563586043937),(1508,1026944424595751072),(1509,864793391291850816),(1511,837755299107913761),(1512,4464575989931483717687),(1513,1035933474257379361),(1514,4464575989931483717654),(1515,85771571437601),(1516,106115489800337),(1517,123709554950301),(1518,106115221364881),(1520,7084207325725359611937),(1521,78619242397718),(1522,837768498281513083),(1523,16241868923),(1524,4612235490020338933786),(1525,105563317608481),(1526,85772108308513),(1528,810742502202146832),(1530,1116978477548707933),(1531,927827291655610446),(1533,106115221397649),(1535,3800421136337515962385),(1537,1017927327722881162),(1539,62871558931738411075223692),(1542,1035952173472145547),(1544,12281905238),(1546,124258371461259),(1547,100617059385513),(1549,136351925100664),(1550,106115221397657),(1551,1017924576259162246),(1552,810742502201974899),(1553,576527827814826031),(1554,117655999504470),(1555,5030631860934444735308793803636880),(1556,576527830096527407),(1557,85770228736025),(1559,1080949679992348697),(1561,8929093430319905046642),(1563,8412728721890614706329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c1a3884d0e4d 0x2343a0846d1682 0x73c3a686b500e6 0x8c43a98291114a) (w 0x6cc190408b86f6 0x1ad433088730b06 0xc86205874d084e 0x1df419085530879)) (q (w 0xdec04583b10e4e 0x2343a08be70046 0x1ad401b871700e6 0x61445281cf0e9a) (w 0x1db411887530522 0x1ad401b87170032 0x1c5c5a186b48047 0x216a01bc019006e))) (q (q (w 0xdc2c086cf01b2 0x1c9a011c02309aa 0x1ccc14e840102ca 0xf0418580b30032) (w 0x1d4c01187410482 0x2e4423b40378462 0xdc0b2ca490117 0xf041ef871700e6)) (q (w 0x6435a86610046 0x8e14882310ea6 0xde00c86611491 0x17a45c982490455) (w 0xbac20884211782 0x1c1434a8675091e 0x6414e86b50e7e 0x1d6c05986f90616)))) (q (q (q (w 0x9263a0808d08ba 0x204c3cf80350555 0x229446f824902e2 0x11cc482845d0ae6) (w 0x5941e183c5006e 0x1ad4330874100e6 0x61449f80190e66 0x1d64046830b0522)) (q (w 0xde11887530046 0xf7c5b782a311b1 0x8c43a980370e2e 0x6140118759127e) (w 0x136c2fe40378522 0x14f454a8b6f00ce 0x15dc367801907be 0x8c43a980230eb2))) (q (q (w 0xdbc4384037806e 0x1cc01187590aee 0x8e35a80370e2e 0x8bc25285a71781) (w 0xe1c1eb816a806f 0xdc2da85330e2e 0x1ad433087410eb6 0x1be400c8733053a)) (q (w 0x8c31d830b0166 0x15fc356408d8782 0x131c45280c708f2 0xfd441d852d070e) (w 0xa741e0808d0ea6 0x8bc18580190e66 0x8c31d80b30df2 0x7fc35c408d8d6a))))) (q (q (q (q (w 0xd8c20985a50996 0xf3442780c7115e 0xdc3ad4165845e 0x8c31d86610b6a) (w 0x1be418587330032 0xde35a80b3053a 0x13bc12989d9110d 0x145c49b88a509c2)) (q (w 0x1dd40418b7b0a32 0x2a541c38b6f11ee 0x5943a9803716fe 0x19843a087050b6a) (w 0x64399829d0d6a 0x18ec18580b30df2 0x232201bc08d0046 0x1f740418009126e))) (q (q (w 0x1c5c54a838716de 0xdc29885330e9a 0x8e01186b5011a 0x244a3827d0c49) (w 0x20d201bc02303e6 0x27ec0724025804a 0x9601180250bfa 0x13b44524037806e)) (q (w 0xdc02488a70bfe 0x961038023004a 0x1eca01bc6970df1 0x2ce5f3808d8466) (w 0x8a072c4ed1505 0x19d408782e30612 0x596373875b17ce 0x53c0b280670f31)))) (q (q (q (w 0x22b20b2c6e70cea 0x4240a7866110ee 0x60425e416b8046 0x7ce0bd8164830b) (w 0x12e2103c66110ed 0xb541944227844e 0xaec0f982e10463 0x27e04f86f88493)) (q (w 0x51a124c59d0492 0x2b8a129c661094e 0x94c367427d8e82 0x80c25742538072) (w 0xca43b482fd033e 0xa4601c802302ca 0x8c151c19f10cd 0x221432c42ab8072))) (q (q (w 0xb8601c86cf101a 0x7441958173086d 0x89417082f71466 0x198414882ab040e) (w 0xe436780230576 0x27e2ce809f04a6 0x1d6a129c2990eb1 0xe4335409f813e)) (q (w 0xaae5f188ac8523 0x77c0fa82490dcd 0x15cc12242498046 0x2de4373424589aa) (w 0x64011866106fa 0x1a82170c28f0577 0x6fc01e430982e6 0x13a41de430b837a)))))) (q (q (q (q (q (w 0x4342a74321844a 0x7d4525410d91ee 0x4341eb8be7133a 0x8c3a080fb1156) (w 0x187c01140fb870e 0x3ee07d810d97ce 0xa242a783c10115 0xbb403382d303aa)) (q (w 0x7d43ef87f51496 0x1d045f38929115a 0x3ec38b80390046 0x22e3b8810d0ee2) (w 0x251c0d6830b0ab9 0x8c0fa8a4b0442 0x109c437875917ce 0x22e04586f90ee2))) (q (q (w 0x2d5436780d90555 0x292c11080210bfa 0x49c45681f5048e 0x64330808b0e4e) (w 0x2041df408b8046 0x153a07dc38706aa 0x1434076410d8642 0x396072822081db)) (q (w 0x143c29585490ea5 0x139c45480450e2e 0x19c112822309e2 0x216c36780d90296) (w 0x8c3308581048a 0x135404584a10032 0x14bc13e8716824f 0x75604581270e9a)))) (q (q (q (w 0x29c401089e710c9 0x153a122c7f5115a 0x27d41da82478b2e 0xcdc4e7858484fb) (w 0x43c33a89d910aa 0x9f428c81df013e 0x1d0412286e703aa 0x1e7445280190046)) (q (w 0x14a43a9852f0e2e 0x75604581270e9a 0x15dc5b6803d0eb1 0x1d34297871703aa) (w 0x22e0458023024e 0x22b40ef809f0dcd 0x81c00c80230446 0x22e04581090032))) (q (q (w 0x1cca04fc34b13ed 0x1114213808b100a 0x7cc2798036824f 0x150c36d403782ca) (w 0x7562e786610e82 0x235438b852b1035 0x1ccc3a081f303aa 0x1d6409386e70116)) (q (w 0x2f9c3ad87530ae6 0x160417086ce824f 0x173c3ad81270df2 0x49e3a985730eb2) (w 0x1d620eac911184d 0x8cc3ad857305c2 0x49c011861f0df2 0x8a093c5810d9e))))) (q (q (q (q (w 0xb8437c41f39252 0x7cc619875b0466 0x16044f587590d9e 0x7ce01181f50ae6) (w 0xb5400c866108c5 0x160436786f9053a 0x275c11f80ec840f 0x28cc1958a5b0a02)) (q (w 0x109c5a9817b05ee 0x81c0458733088a 0xbf2076c1270046 0x1da2122c0ed03e6) (w 0x7b4072427d82ca 0x3b413e824501cb 0x7cc0938023040e 0x1524271851481db))) (q (q (w 0x6fc23186ce840f 0x8cc00c86610442 0x19d4373875b05c6 0x7cc0b283290df2) (w 0x1ef20dfc02301da 0x6fc12481091042 0x49c3a0875b02ca 0x6fe0f9808b0e66)) (q (w 0x8ce11687cd1381 0x107c1f680e50085 0x238c25b84b50676 0x49c01187410466) (w 0x6fc076808b0e66 0x15cc3e587588087 0xa7437c875b05ba 0x10d432c804302f6)))) (q (q (q (w 0x49c0f986e7037e 0x1ccc00c86610e82 0x60461b40438116 0x94305858481db) (w 0x10c45285871126 0xf9c3a9836506da 0x21ba012c08b0e66 0x1d4c021874d0796)) (q (w 0x244403580250eb2 0x18ec1ea871707ce 0x96045873307d2 0x1d6c2d080370dcd) (w 0x22c39980190046 0xde3a98043114a 0x22c39983e7004a 0xa7c257402584d6))) (q (q (w 0x1612093c337066a 0x7d409341bf88be 0x1ccc3a080370166 0x8c13580430116) (w 0x1f3455c81be806f 0x10c04587330e82 0xdc012833504d6 0x49e2d08be68167)) (q (w 0x49c0f087bf0eb1 0x9401b80b30ea6 0x8c3308741066a 0x22943a6808b0e66) (w 0x49c01140258086 0x18ea01bc043114a 0xf041f6837b0a06 0x10c4258846f0e2e))))))) (q (q (q (q (q (q (w 0xd042c2844b0802 0x2344868037039e 0x22c39987410b0e 0x941358043114a) (w 0x12c41a383a8806f 0x280c1bd88fd0e2e 0x7d453888711436 0x1d343a0893f121a)) (q (w 0x940118043114a 0x22c39980370eb2 0x215450b4025811a 0x143c1db8973047e) (w 0x14bc38b83db0e82 0x4243a685290ea6 0x10c04587330492 0x1c5c1ed854d0eb6))) (q (q (w 0x1d4c04587330a5e 0xde021874d0a52 0xf6c011826b048d 0x22c399852f0e2e) (w 0x10c3a685290ea6 0x1d4a012c025006e 0x258428540378f12 0x2f9c0fa85a1182e)) (q (w 0x10c45280230e82 0x23601286cf0072 0x10c3a68661006d 0x943678039053a) (w 0x23414840b3811a 0x6fe01286cf024f 0x1d3429789810e2d 0x114409381f38086)))) (q (q (q (w 0x94367874111fa 0xaea093c08b0e66 0x7cc49786590532 0x16d429787170862) (w 0x1d0405981270eb2 0x1d3404587330cc2 0xe437c829d0086 0x2343ad80250d9e)) (q (w 0x1c9c03389d2824f 0x24bc47c82270cb2 0x1d0429786930e2e 0x1be4021874d0032) (w 0x12ac01286cf0072 0x16d4093808b0e66 0x1b3c01c829d0cc2 0x198401b808d004a))) (q (q (w 0xe414e80430e9a 0x6604680250d9e 0x2cc1ed81430e2d 0x22c39986610032) (w 0xe414e80430e9a 0x6604680250d9e 0x122c32c89cf04a5 0x1be415d8741086a)) (q (w 0xe414e86930eb6 0x1c5c46b80250d9e 0x10c3a681bf0a5e 0x2ce04587330032) (w 0x2cc0b2816b13f1 0x1b3c01c854d0a46 0x1f1c1ed8023004a 0x1d340df852f0e2e))))) (q (q (q (q (w 0x22c39980190086 0xa74021874d006e 0x198401286cf0072 0x5644664019811a) (w 0x64529898c8047 0x195421f857b0cb6 0x176c3c8402588a2 0x194c47c80250cae)) (q (w 0x16d2012c57f0896 0x19742e3857b0c26 0x160c32383110cb6 0x64483868a806f) (w 0x235c2bd84c508f2 0x14c429780a10c9a 0x191c18880370b72 0x171c32a80250b06))) (q (q (w 0x235a01bc65d0cb6 0x10e012865302da 0x171c02181430c99 0x197418686550cb6) (w 0x15d401b86491232 0x6dc32340378afe 0x239c00c40438622 0x14a414e8af28117)) (q (w 0x8e40af8302811b 0x192c32983ef0c42 0x109c54d85750cb6 0x66a059c0370cae) (w 0x23432480b31012 0x222c2bd80190086 0x19542ba84271536 0x10e01b86570afe)))) (q (q (q (w 0x19542d083d30c89 0xe4323857f098a 0x23601b86570086 0x194c0c188831791) (w 0x1882012c043004a 0x62012c025011a 0x1954294857b15e6 0x173c01286490afe)) (q (w 0x15d432d80370cae 0x10e2bd8018806f 0xc12046c5790031 0x15c400c40b3862a) (w 0x5960b18650824f 0x5ae0b289a70c95 0x1954326807d11d1 0x14b4294852b0c8a))) (q (q (w 0x66e4af865482db 0x5b432b857f167e 0x53c58981d90b6a 0xe417b82f90c86) (w 0x5ac178891917f6 0x594325865d0b96 0x19445f6868f0ca2 0x5ae2e5865c82cb)) (q (w 0x1b020b6c8470031 0x19420dbc62900d6 0x283c2c4416b82d6 0x195c06786cc837f) (w 0x18cc03481ee83e7 0x68c3c041ef941e 0x1d843af42278352 0x9163ca871a8467)))))) (q (q (q (q (q (w 0x91e31f85c90c71 0xe436985c90d99 0x172c34e4249853a 0x32c01242539666) (w 0x172c3a84025966e 0x171c32d427d8e5e 0x172c31942918cba 0x172c369429f8c7e)) (q (w 0xaae14e80390d8a 0x171c36842bb81b2 0x172432e42e18da6 0xcce065803685c7) (w 0xcd63a885c90e95 0xb8614e803905c1 0x2dcc4bc820904a5 0x1cc0348a1d053e))) (q (q (w 0x172c375429f8ffe 0x16c416043558dba 0xd8e1ed83ba8583 0xe40f980cf05c5) (w 0x91a067c249053a 0x69c54642e380d2 0x1baa1b2c1a90346 0x15aa1b7c6e50b92)) (q (w 0x8ce25a8233087e 0xf0421c8bff0ebd 0x117c44181e1048e 0x8cc48684830902) (w 0xcd42ba8015019e 0xa7401c857306ca 0x2cdc18940cf872a 0x53c01c80370c42)))) (q (q (q (w 0x786067829d0306 0x7842db82e30f61 0x33c0c1814f072a 0x33e1ca8249053a) (w 0xa7401c82b704f1 0x8ce215829c83c3 0xf3a123c3ed079d 0x60c1e742798a8a)) (q (w 0x8a171c29d07da 0xa4417085b70196 0x33c2e182e300a2 0x33e2bc816c8047) (w 0xa740b6c181092d 0x89a171c0230b86 0xb8e1718227834e 0x8c171818108c9))) (q (q (w 0xa7c56a4023853a 0x29dc0a780230556 0x54011826904a6 0x94a134c29d0072) (w 0xa7e14e82af0552 0xa742c887ef064a 0x16443f782690046 0x217c1aa42698aea)) (q (w 0xabe15581b30b6e 0x5ac21285431439 0x2d942a484d108ba 0x15d42b888b7002a) (w 0x9f401c8599087e 0xaac134829f0ae6 0xaba0b5c023053a 0x5415d82330046))))) (q (q (q (q (w 0x94c2b885750032 0x15cc13e816b0a0a 0x8c14e8039053e 0x5ac515832482d7) (w 0x13d42d9881f053a 0x2a2c13e81b30fde 0x8c155816b0a46 0x9a62d9881e84a7)) (q (w 0x15c41aa88b10031 0x94c141826911be 0x2a2c27a827d0366 0xaac0b585230fde) (w 0x1ffc0118a510046 0xccc59840238046 0x1ac129c14b02d7 0x19c0a7825284d3))) (q (q (w 0x8fc47d832104f2 0x2b94170803907b6 0x8c05085c30ffe 0x142129c29d0b6e) (w 0xcac085814f04d2 0x16dc3ff8ae505c2 0x9a61298245053a 0xfb4028816b1769)) (q (w 0x91413481d90a9e 0x1ffc572829104a6 0x16dc2e1829d05c2 0xa743b481e084a7) (w 0xf6c08641e184a6 0xe4033806b048a 0x8c05085c30ffe 0x1440a5829d0b6e)))) (q (q (q (w 0x5ac0f0814f0306 0x16dc14e82e10ffe 0xa7411387ff02da 0x2a5c25740518b86) (w 0x23c45b8a7482db 0x14401c85970a9e 0x28411182210042 0x15cc14e85b70046)) (q (w 0x5b414f402180a2 0x84195832914ee 0x28414e80510072 0x1441ca85b70046) (w 0x5b657e836e8043 0x20044a482ef0452 0xcac19484650f16 0x841248051053a))) (q (q (w 0x89e2b682fc83c3 0x53c0c0816b0e15 0x16dc01180a103c2 0x841248a51053a) (w 0x7862b880508043 0x5b2114c56d06dd 0x200411382490466 0xe40c0817b13de)) (q (w 0xa742db80230142 0x80c3c58a5100a2 0x80c3c5832b0042 0x8a20b6c021053a) (w 0x27bc40080391622 0x2ab4194816b02f6 0x2840288a5102da 0x92414e85b70046)))))))) (q (q (q (q (q (q (q (w 0x2840fa802082db 0xd52011c5b70046 0x78400c80230582 0xaac01081df05aa) (w 0x8e028816d072a 0xaa410285950a91 0x5b4011832513da 0x860108051053a)) (q (w 0x16d2011c06d0e35 0x3643c340518042 0x78638f8be282db 0x1902101c17b129d) (w 0x14ac37682ff06ce 0x125a102c8f11012 0x23c440482ff029e 0x1bdc10285b4844f))) (q (q (w 0x1bf42ce8307044e 0x24ec37642058042 0x202437988f0844f 0x8a60a782ff0c82) (w 0xbfc0a783e30251 0x8a6114845b0c82 0x282119c80911e2 0x846114245928e)) (q (w 0x18dc0af86f48493 0x81610286d484a7 0x9a60af815b0c41 0x2c8a13cc2dd108d) (w 0xa140fe427d8ed2 0x24920fec1cb0486 0x334221814b074e 0x15dc45a42918b82)))) (q (q (q (w 0x2841d081bd007a 0x18d214ec5c10a66 0x89403c86370792 0x2842bb874f007a) (w 0xe8434c85c10a66 0x1a6414e80210a5e 0x8442c429d8742 0xaa60108af2853f)) (q (w 0x1c820ccc0210331 0x8449c42ab8042 0xaee2048018855f 0x62160c57d0031) (w 0x1e9c00c424d849a 0xb8e2af801885c3 0xc7a17fc5610031 0x154412c43138042))) (q (q (w 0xc7e010878284b3 0x1632190c0210945 0x842c543338042 0xd562028018866b) (w 0x621b2c551081d 0x842d4436f881a 0xe5601085ae86fb 0x12921d3c0210b55)) (q (w 0x15442c243a98042 0x95e2a882568757 0xc6a12ac2550031 0x843f8431b8042) (w 0xeee2a888a4876b 0x1ab21dec02112ed 0x181400c43c38aa2 0xf362a8899e878b))))) (q (q (q (q (w 0x22221e9c5510d3d 0x8424843d78042 0xf9e010895c87cb 0x2f9a1fac55112d5) (w 0x15443b744058aa2 0x10362a88b648813 0x1a8a022c0210089 0x840ce440f8aa2)) (q (w 0xece1d98018833b 0x62209c5510c1d 0x840a1425184a2 0xff601083fc8287) (w 0x184a20fc5510c49 0xe4c00c44218aa2 0x10962a888c88727 0x11ea215c5511211))) (q (q (w 0x5c00c44318042 0x10de0108788802f 0x17d2222c0211851 0x12cc00c40218042) (w 0xa262a882888897 0x1b9200cc4bf0031 0x2e6402844518f36 0x12a439d834088b7)) (q (w 0xdfe3b188e506fe 0x1fda231c76300a1 0xd6e21e835b13a2 0x5aa21ec86300a1) (w 0xdcc028446d8302 0x146c1d3447b8082 0x124623f8af0891f 0x128623784150785)))) (q (q (q (w 0xf440ccc1990da5 0x166c36943d186e6 0xf0423c83a88947 0x129e1788328894b) (w 0x58c0ab86bd0cc6 0x129648784a5029e 0x12a636487db0d8a 0x23400a83cb0d95)) (q (w 0x18a42cd80430957 0x13241f486cd0da6 0x2b0425286c5121a 0xfa636484a90d82) (w 0x1b12252c96d13e5 0x1f3c31444a982ae 0x55c0a986470d8a 0x12b633186c902a2))) (q (q (w 0x1bca254c4a90cc5 0x18a40a786c90eca 0x4a40a8864702a6 0x54c31486c9095a) (w 0x12a433181510c8e 0x2acc35e4129829e 0xc8c51189de8953 0x4a418c8ab30d7a)) (q (w 0x19fa256c6c9029e 0x124056801f803e 0x1af418c8ab28967 0x277c096813c897f) (w 0x4a40a786c9055a 0x26a07cc0f901ea 0x53c36484c387c6 0x131e35e8ab30676)))))) (q (q (q (q (q (w 0x2aca265c90f00a1 0x1b2426384db925e 0x17c26d44c78d7a 0x4a436486bd098e) (w 0x27cc02e80f8898f 0x3e62568129098e 0x4be061812f172d 0x1b2402e89f3097d)) (q (w 0x24a25fc4ad0252 0x98c17d8119003e 0x212c09a813d015a 0x53c36481e50916) (w 0x12fc18a8ab30252 0x4ca00fc4ad01de 0xab44ef80930966 0x24e0778129029e))) (q (q (w 0x2b636484c31565 0x24c35e801f029e 0x2b200fc4ad097e 0x7c07f80c3097e) (w 0x7e09480f9029e 0x7c35e84a50959 0x277c254401f8252 0x1b2418c81288127)) (q (w 0x17c04886a6815b 0x4a2048c0351382 0x2b400f80330126 0x1b2440981288127) (w 0xc8a07cc01f006a 0xc8a07bc14f01ee 0x3e409e805d13e6 0x24c55986bd01ee)))) (q (q (q (w 0x4a40a7801f015a 0xc9c35089de803f 0x1b12049c129029e 0x4f4030816116c6) (w 0x1b2404989f305f2 0x7c3148129029e 0x1b12049c01f1316 0x4a435e816f090a)) (q (w 0x2b6049801f0c52 0xdc4083882913e5 0x4a40a783f301ef 0x1b243b2801f015a) (w 0xfc207cc093072e 0x53c07c843501ee 0x1d94056801f0252 0x3de04983970d92))) (q (q (w 0x18a407cc1610d89 0x4a436480f71422 0x3b207bc093003e 0x2b407b80f9091a) (w 0x18a409486c90126 0x53c5ed4093803e 0x18a409481610d8a 0x114c25540ad803e)) (q (w 0x1b340db80ad07a2 0x18a40b086c5086a 0x1b043648129003e 0x3de0a784b6815b) (w 0x24c06186c90872 0x27020b7c0ad0252 0x1b2421c816f0f8a 0x4a404980c3029e))))) (q (q (q (q (w 0x7c31480f9015a 0x24bc09780fe803f 0x56c35e409380be 0x11ea056c01f0c8e) (w 0x80c48740f9829e 0x4a436480ad01f2 0x2b60a7812917b6 0x191c056815d0d89)) (q (w 0x53c3b4401f803e 0x3e60bc8140815b 0xf8c20a87651525 0x1b4a094c6c901f2) (w 0x1b341b9812f9036 0x3e41f681290d76 0x3e60bc834d0d92 0x191c36889bb0f19))) (q (q (w 0x2e3a094c485002a 0x2a4c3e1840111c2 0x1c7c2e94141890a 0x5bc215804282df) (w 0x205a0b7c6d10d7a 0x5bc1a6c17b156e 0x4a436484850282 0x12341ea8ab88253)) (q (w 0x5060bd834d1382 0x6720b7c57f166d 0x235c35e86cd0472 0x3e4314801f102e) (w 0x4a424283730e3e 0x1040bd83068253 0x14a40ccc1990083 0x1b020cec6cb0d9a)))) (q (q (q (w 0xd3646b82398286 0x14bc36087670251 0x5d41a689c100a2 0x1b2c1e880410d92) (w 0x8e21a6c19d0946 0x674251834d0f8e 0x6761e880410d96 0x2cdc4a142398afe)) (q (w 0x1b2421a8239069b 0x3e43148041003e 0x664360852b0d9a 0x5d40b784588333) (w 0x10400f86c91426 0x6660cc819d07a2 0x2d64509419d824e 0x1b240948175097a))) (q (q (w 0x6da0cec19d0253 0x3e4314423981f2 0xaec23981091356 0x1214020801f002a) (w 0x14ac26543978332 0x67411c43d58d9a 0x2cdc21a83d48473 0xe5c21382390296)) (q (w 0x1b04020801f0d92 0x1b244a7419d833a 0x7c1a6419d833a 0x10409486c10086) (w 0x5d407c86290332 0x1060cc8127033a 0x188a07cc3830f85 0x67637486dd063a))))))) (q (q (q (q (q (q (w 0x5211cc109108d 0xa3c463434d95aa 0x67c0f584ae872f 0x7ae1478334833f) (w 0x40415382ad0019 0x1cb40ab866e87ab 0xa9c156800a8803 0x1f640b0800e882b)) (q (w 0xa7e296829e8857 0x198a22cc45b0141 0xc34265445b9266 0x1aec04686cb0a5e) (w 0x14ac09786ba88f7 0x45c08d867e825f 0x12961308256891b 0x1b021dec5670779))) (q (q (w 0x12a63f5801f0ac6 0xcd2017c02f01f9 0xef432444ab89ea 0xb6c47786fc877b) (w 0xdfc3dd8710895b 0xcfc19c84cd0a5e 0x69c59e84d1099e 0x15cc02881a90346)) (q (w 0x68c0d481271842 0xc4436444af834e 0x12be2bb84af0967 0x1c4225ecc2100a1) (w 0xcf4266852b1226 0x6a425e44bf8a6e 0x12fc261c1a70346 0x2845048710898f)))) (q (q (q (w 0x1445f2868b1226 0x10c59e801509ee 0x133413584c7011a 0x12bc3a284d1067a) (w 0x14dc0d481a70346 0x12f4160433d897e 0x68c25f833d0d92 0x1cf219ec1a9034e)) (q (w 0x299a19ec33d15ea 0x12cc37080390d16 0x13340d4833d061a 0xcf626881a70346) (w 0xce42668af506fd 0x12be0d481a3067e 0x15cc0938c2100a2 0x12ce0d481a3034e))) (q (q (w 0xce426180431545 0x26a439e83c70e22 0xf1e19e872d0782 0xf1c25fc4bd0119) (w 0xf1e0d481a70346 0x130c021851f0d19 0x68c19e872d078e 0x12cc3a281a9034e)) (q (w 0x15fc1e68710878f 0x1cf41bf852b011a 0x68c19f8339099a 0x234456843398352) (w 0xf040d181a70352 0x134426783390a8e 0xcfe19e872d0e8a 0xcfa1bfc4af078d))))) (q (q (q (q (w 0x12cc1e3837f0afe 0xce657a8338867f 0x6a40d381a3097d 0x2f943df437f8672) (w 0xcfc0a7832905e2 0xdfc59e8af50e7a 0x1d140d481a3034e 0x82c19f833d0802)) (q (w 0x49a105c33f067a 0x68c0d4820b097a 0x1aba0d1c339034e 0xe4364830f0d16) (w 0xc3437084d1099a 0x68e0d183070346 0xaa20d3c4851525 0x3b449a41a98a56))) (q (q (w 0x1f62105c1a30c82 0x14c4155430797c2 0xc3e14082aa861b 0x68c03b87930771) (w 0xf740bf84ba8673 0xcf60b186f682ff 0x1b5219fc0eb0eb9 0x2aa216dc4ad05b6)) (q (w 0x574324437f8366 0x11c60383408773 0x1e4c03b83390702 0x5cc41240478346) (w 0x46c0d1877d00b6 0xc07380e901e2 0x3cc60e405b8072 0x1de01c800301ce)))) (q (q (q (w 0x1dc08380590829 0xe400180e702e6 0xc8a02cc1a300b6 0x39c02c817301de) (w 0x2a1a02dc0390006 0x46c02d80590262 0x16e0d183ee80b3 0x28da03bc40500a1)) (q (w 0xf0a073c1a31052 0xd02074c33b0706 0x68c3c740ef8346 0x3ce0d1877c81e3) (w 0x2152098c1a311a9 0x68c21c43238346 0xcee0d188f88673 0x24ba1a0c1a30bb5))) (q (q (w 0x68c00643818346 0x2e0d1800a801b 0x312003c1a3000d 0x68c3b240c58346) (w 0xfbe0d18812878f 0x7ea200c1a308b9 0x68c4fe41fb8346 0x10e60d18690882b)) (q (w 0x1f6a1f1c1a307c5 0x68c44b445d8346 0x12be0d187a2895b 0x2e2a259c1a3146d) (w 0x68c18c44bd8346 0x12fe0d18b208633 0x10ca261c1a313b1 0x68c06d44338346)))))) (q (q (q (q (q (w 0x131e0d1890c81b7 0x902265c1a31381 0x68c09642418346 0x13360d18592825b) (w 0xd9a21ac1a30869 0x68c55a43678346 0x13460d1897c899f 0x1e4a080c1a30201)) (q (w 0x68c26444db8346 0xb160d182c48993 0x14a270c1a30f91 0x68c4e740538346) (w 0x13a60d1894e89c7 0xa1a0f2c1a303c9 0x68c57142878346 0x6160d1818489df))) (q (q (w 0x97224bc1a3092d 0x68c00c425d8346 0x6c60d181b08033 0x181a278c1a30a85) (w 0x68c27244f38346 0x14060d1895a89cb 0x3b2101c1a30405 0x68c04840ed8346)) (q (w 0x24e0d180928123 0x227a0a0c1a30281 0x68c1ea45038346 0x68e0d18ac287ab) (w 0x119a16fc2df0db9 0x23fa233c70101b2 0x1416384832f0662 0x39a285c20f0625)))) (q (q (q (w 0x4da286c30912b2 0x119a28bc3ef022e 0x167c2ac45418afe 0x119a197c32f0662) (w 0xcbe19784678086 0x166c1c381430dfd 0xcbc36b8a710e12 0x150423383bb0e06)) (q (w 0xcbc02686a4865f 0x15043818331065a 0xb0435f404d8622 0x131c46b4311809a) (w 0xc442828706865b 0x1342bb86be865f 0x166c384404d865e 0x64a026c311009a))) (q (q (w 0x63e0de8b2f031e 0x160c51484dd03cd 0x6b40c7893f16d2 0x64e26a83bb0b72) (w 0x64e0c987f50809 0x10f2188c17d08c9 0x294372421f843e 0x2404140859f0326)) (q (w 0x64e24284ba814b 0x244c1c3890b16dd 0xcbe0fa89c88503 0xcc60a784f315b5) (w 0x29042bf822d06b5 0x107c0578289000a 0x160c20282d31386 0x131429c40af870e))))) (q (q (q (q (w 0x218438d40af815e 0x292c050422d870e 0x131429c8331045a 0x10142de80af023a) (w 0x282057c59b0706 0x149c198822d065e 0x13141fa8515034a 0x2bc1c185830b7a)) (q (w 0x166c202811f023a 0x26e420280af05a2 0x6cc2bf8750815f 0x2842c186d3034b) (w 0x2bc2cd85bd03ea 0x1cc38d422d880a 0x8b410d806710a6 0x7d405081df0b72))) (q (q (w 0x166c45d81910b7a 0x8b6057840503f2 0x6942dc85bd0435 0x1cc0ef85830da6) (w 0x101405781f50142 0x8b41c3871b0b7a 0x80c37e40af8b36 0x48a0d2c15b1856)) (q (w 0x22a101c47511d6 0x100c05f421b870e 0x192c0ac862c817f 0x186c00a422d84d2) (w 0xcea134c34306a6 0x443a84289923e 0x10fc04683c10822 0x12d425b871b01de)))) (q (q (q (w 0x86448f84051222 0x1cdc31f81a5090a 0x53c34d815d02b2 0x1340ad86fd0e56) (w 0x16c31f40119856 0x30ac0ae81590e6e 0x83401040118022 0x3642bf8014834b)) (q (w 0x144285814b0d9a 0x8660d28315113a 0x50a197c15b0cad 0x19c45641438e3e) (w 0x189c022433195aa 0xe2a1a1c731084e 0x7c41fa435389b6 0x1c7c0a4435b85ea))) (q (q (w 0x30bc065892a8293 0x134c392438b8dca 0x1b9408480ce87eb 0x33e08b811f08a2) (w 0x33e06785810d99 0x100e38f896900a1 0xeec2018aeb0ec5 0x1462208c11f0582)) (q (w 0x1d8c1c384278aae 0x1b9412189690212 0xeec20886cd023e 0x1c7c08f896900a2) (w 0x42402183f4887b 0xfd621e84110d9a 0x54c39885010c71 0x59e339816702ae))))))))) (q (q (q (q (q (q (q (q (w 0x1c921fac11707ea 0x33c01c857f1742 0x45c0b383f50212 0x5742428730819f) (w 0x2343b143f582ce 0x33c49f805111b2 0x2f0a208c71f06de 0x41c15382ad12da)) (q (w 0x10f601a80bd02ee 0x3d45e1805d0259 0xcac0bb82a7055a 0x5dc05e8035087a) (w 0x11e41fa83fc81eb 0x18e40b083e482ef 0xfbc0bb865701ea 0xdbc067847308f2))) (q (q (w 0x10c39887250eaa 0x19cc0b3893281eb 0x36437280f502ef 0x2ea207ac0430e4a) (w 0x1b94242867302ce 0x11ac16e875687cb 0x1cc407a86f702c6 0xdbc067847307ca)) (q (w 0x1d5402187250dca 0xb0436684110e3e 0xb84288839281eb 0xdbc23b80f5000a) (w 0xaaa07ac009019e 0x58c39286570522 0x1c7c23142e18e62 0x16043b183008727)))) (q (q (q (w 0xe437b86e50eae 0x19cc55e87568603 0x3644a243e58dca 0x53c1f281730dee) (w 0x1c54002863910d2 0x24cc33943e58d9a 0x5da0b8c14f02e2 0x5c407e80350a2e)) (q (w 0x1400489fb0152 0x2a411e83e501b2 0x1b94002800913f6 0x97c0d084a50d9a) (w 0x1c9418080f504ae 0x15cc4b7875481fb 0x195c4b482ab0ec6 0x8f436681f30e3e))) (q (q (w 0x3f607e872501ea 0x5c602885810ec5 0x1c7c07e80f512d2 0x7ce37780a081fb) (w 0x14411ec57f0ec5 0x1c7c07a896901fa 0x3f605b80cf11b2 0xaaa12bc0cf0fe5)) (q (w 0x8f412fc0f50542 0x1162180c257047b 0x259a1f2c71f03ea 0x1c7c05088a102ce) (w 0x145457783ba87eb 0x149c1f28a7307ea 0x92c07a88911786 0x2dc12786cd120a))))) (q (q (q (q (w 0x15cc3aa43e5819e 0x1d5c23c867315c2 0xb821fac3bb0dee 0xd6c0958a590202) (w 0x260c2d083f5034e 0x3d40f986f7120a 0x93c12588cb0152 0xc0439283e50e2a)) (q (w 0x27ec05b80fd04ae 0x1c7c06780050012 0x2a40fa81f28153 0x1c9407e825707ca) (w 0x3d4150871f0602 0x3f615080f48153 0x4ae38f85330489 0x59c0b18bbf0ded))) (q (q (w 0x40c1b883b6834f 0xd0c5d282830386 0x1f431c81610f52 0xfbc24284150e62) (w 0x1cc20e1c26b08d2 0x2b541bb8161030a 0x7ce31c840b0e4a 0x7cc38f8ba30cad)) (q (w 0x102c39280d90c72 0x91603e84ee83e7 0x7cc0e1816715a9 0x2c420587250156) (w 0x13ba0e1c0cf048a 0x33c0e181f380ce 0x93e06781f28387 0x2baa12bc0cf09dd)))) (q (q (q (w 0xc0607a85810776 0x25a412181c30555 0xc0436680f50dca 0xddc5df81668387) (w 0xc0436681c315aa 0x2dc127825700fa 0x13ba0e1c40b0e4a 0x33c00480050106)) (q (w 0x2d2c277424f8386 0x2efc366816704af 0x224a180c7250072 0xd0e1c38b6b1172) (w 0x12142ea838102fd 0x69c0b3832f0e62 0x33c18086f704ae 0x102c39280b70156))) (q (q (w 0x5fe12783430d9a 0x130c0b38a270291 0x23dc03383bb0696 0x136c1c384ef1806) (w 0x101c0e1817f049e 0x5fe07a80cf0012 0xe2a0d3c28d0f69 0x5fc46c41c3944e)) (q (w 0x4ac028417f819e 0x1c7c067817f0e2a 0x100a028c0a901fa 0x5fc07a85810ec6) (w 0x24404940a980a2 0x2441cd89f08123 0x2f40ba8485026a 0x5dc24285eb0012)))))) (q (q (q (q (q (w 0x24602886e5019e 0x133c0bd85df0ded 0x195c0e186cd0486 0x2a436680d90122) (w 0x3d402886e5019e 0xe9415540918e4a 0xe4366831f0a3a 0xb84313815d0dee)) (q (w 0x24e39887150cae 0x11cc074840701dd 0x15cc3b140a987de 0xc7a067c99302fe) (w 0x3640b1814b074a 0xe8c21640e98e3e 0x5d606c831f01fb 0x5de15682a71785))) (q (q (w 0x7b40bb8c1d02cd 0x3a437b81750442 0x1c9438a81ad019e 0x25a404880930e62) (w 0x2e6405080f500a2 0x9cc38f817f04be 0x1c94372824301b2 0x24638f80f500a2)) (q (w 0x5fc04881710d99 0x1c7c07a805112d2 0x2d1a028c17f047a 0x1c7c23540918e3e) (w 0x8638f80208127 0x852067c71f028d 0x1c7c18940e98e3e 0x51e38f814a81eb)))) (q (q (q (w 0x9c20a5c71f0299 0x1c7c18d414d8e3e 0x5de38f826c82e3 0x248a0e1c71f04e5) (w 0x1c7c42041ed8e3e 0x8f638f8ac6842b 0x26b2127c71f0c31 0x1c7c4e3425f8e3e)) (q (w 0x9c602685dc84db 0x282000c04d0001 0x1c7c4da40a18e3e 0xb8638f88c484e7) (w 0x11f2180c71f10f9 0x1c7c4a14313809a 0xc7e38f87be8637 0x1eaa09cc71f0271))) (q (q (w 0x1c7c015432f8e3e 0xd0e38f839e8057 0x10da1adc04d0861 0x1c7c222438b8e3e) (w 0x70638f81c08737 0x9221cfc71f1461 0x13449042498e3e 0x6fe38f81be809b)) (q (w 0x1da157c71f055d 0x1c7c0d240778e3e 0x86638f8218834b 0x33a1d1c0c9019d) (w 0x1fc30043a58212 0x166004805880ff 0xaa1f2c03910f1 0xc24073402b8072))))) (q (q (q (q (w 0xc2601c849a81cf 0x19021fac52b0555 0x18a2201c7a10852 0x31e36686c5018e) (w 0x9d20f7c1ef0141 0x3b2203c92702c2 0x6160c2845d0906 0x82a208c3bb04b9)) (q (w 0x82e242845d0906 0xb1220ac2e30589 0xe24045857f0776 0x109420a84768853) (w 0x10561c484290012 0x13c1c489b910fd 0xb12027c4150092 0x12402783bf09d6))) (q (q (w 0x307a024c389082a 0x1240ca804916d6 0x24fc155404f91d6 0xe261ff871a858b) (w 0x19e437e8485102d 0x205a1ffc15302be 0x57c33c86fd0916 0xe04280863f02a6)) (q (w 0xe041ff863e882b 0xb9e20a80ef05ce 0xfb438d83f50ead 0x15a21ffc9a109be) (w 0x18fc00883ff07c6 0xb9c32e81591856 0x4240a442e7829e 0x97e084825e87ff)))) (q (q (q (w 0xaaa20ac0670291 0x2941554429927a 0xb042c080810ec6 0x20c42978a24814b) (w 0x286221bc1490863 0x106c09d82fb04c6 0x524084847306ca 0xaac2018437090a)) (q (w 0xeec2068a6100c6 0x6f42c180a50006 0x20416080050b02 0x101401c806700f2) (w 0x6f411040038582 0x1532001c00303ea 0x18e25884a10a1e 0xe0de80030449))) (q (q (w 0xfe108803f1689 0x56c39883190cad 0x1bdc4cd837702c6 0x153c0ec82b6814b) (w 0x13a09dc32b0ed2 0xade5b781bd870e 0xbee344852b0c01 0x53c4a486a11675)) (q (w 0x2fc21b2c49d0d1e 0x10364ac89490d42 0x106e15382ad17e1 0x10de17c82f717e1) (w 0x1e841b2c36517ad 0x20fc5f0443d893a 0x2f8221fc53d07be 0x178c45483570092))))))) (q (q (q (q (q (q (w 0x10f421f833d0a5a 0x111603c898e887f 0x28421e8a7d17c1 0x127421f87e50a66) (w 0x1f9429980a113b6 0x10f624e843d087e 0x1bf221fc1630da9 0x1004083445182c6)) (q (w 0x15c5f041078566 0x2fac0a78097148e 0x12743d08445178e 0x25e24e87a10482) (w 0xaaa159c59b0285 0x166c12444458b36 0x1bb441780f488b3 0x119e12188c288c7))) (q (q (w 0x5da234c2dd03d9 0xc941108283035a 0x211c16382d503be 0xb413241778486) (w 0x26fc44d41ad81c2 0x11ae0d9814c858f 0x11de205811711b1 0x59223ec39b0141)) (q (w 0x19420b2c49d02ba 0x8f43754037806e 0x126e5cc82aa8917 0xc22250c3db079d) (w 0x2772184c05b0aea 0xc240a2815114f2 0xca41318165006e 0x42e02d810b029e)))) (q (q (q (w 0x77c5948109099d 0x249c31582d50442 0x10dc19581d105e2 0xdc0a781590652) (w 0x42e085893502ca 0x10a0e8c2f11251 0x2a7c39a8293118e 0x7460e886dd006e)) (q (w 0xe40d785bb17f5 0x98e2bf872e835f 0xe6406581d1035d 0x7c0a7810b0d1e) (w 0x42e0b280370072 0x5320d7c53104c5 0xe4154808d141e 0x129c36e41af835e))) (q (q (w 0x32c5fd8283035e 0xdc01c801f029e 0x16c08580a102ca 0xdc2638398806f) (w 0x6be227888282cb 0x131c0e8c2890969 0x5940e84263835e 0xdc1cc81af029e)) (q (w 0x1a3c2428934806f 0x2bc1d94165806e 0x31419d83910936 0x5040b284b5096e) (w 0x28401b89350d1e 0x2f6a01bc14f0216 0x70433940c588a6 0x8c44df410b8cf2))))) (q (q (q (q (w 0x53c0a9863d0c7e 0x11e42ba81418216 0xdc0628453096a 0x132425c4165829e) (w 0x114c0a784b502ca 0xe4a0b2c043006e 0x12e41f6857f0be2 0x5942298043015e)) (q (w 0xda0b2c14f006e 0x1a720d7c14f0d42 0xda0e0c2f705f2 0xf4c19941d197b2) (w 0xcac14182b1161e 0xbe45998043093e 0xdc0a781d105ee 0x2c3a0e8c1af02ca))) (q (q (w 0x7040218311137e 0xdc16a82f705f2 0xdc5ec81d1035e 0x27740ab8b328383) (w 0x5940e081af03a3 0x8c616f866c835f 0x19a4155852f0e45 0xb544bc823102ae)) (q (w 0x8241778039003e 0x6bc05781c102ca 0xc440854209934e 0x8240e0803702ae) (w 0x7c0d782ef0462 0xb540e081650072 0x2b60568043134e 0x6be01b816511ba)))) (q (q (q (w 0x384270802f000d 0x37402c842a805f 0x594056809d006e 0xbe415686b680b3) (w 0x45c21541c1813a 0xcaa104c09d0236 0x2b401b814f0382 0x3ba118c1af02ca)) (q (w 0x3fc018801d1092 0x384017806101e6 0x8c409b813d0412 0x2b404e8037029e) (w 0x297200ec1af02ca 0xca2017c45501c2 0xbc02c81010382 0xdc0a783ef0912))) (q (q (w 0x6bc0b280ad013a 0x2c215401d803a 0x2f40a786a1000e 0x2b404e8037003a) (w 0x53c4a481af02ca 0x760b280ad013a 0x1e12017c4050119 0x6b408283790aea)) (q (w 0xb422a858306a2 0x23c43d080e107de 0xc600e814f0b9a 0x53c01881a30971) (w 0x23c201bc0f70063 0x14cc03b801d01f2 0x1e403d80a10fca 0x53c079805f012a)))))) (q (q (q (q (q (w 0xb447880310086 0x7401b85cd0f42 0x1c1a888568063 0x26c02f805d01de) (w 0x6b407f81050186 0x1e84070802d0062 0x53c01b85cd11e2 0x2f4c3974007803a)) (q (w 0xde21f86dc8063 0x202402cc05b0459 0x114c26584b480c3 0x53c11687a10c82) (w 0x1e60038371003a 0xb42e6805b1011 0x18203cc01d00f2 0x53c0628061803a))) (q (q (w 0x25402a84b4812b 0x384229826501fe 0x1e4002814f00c2 0x2841ce829a80ab) (w 0x160c2ba82b514fe 0x15fc08281ad0782 0x38407f80c30482 0x23c42e68079029e)) (q (w 0x1c00e80550f42 0x3c41e3846e80c3 0x1542e68061089a 0xaea03cc01d000e) (w 0x115c44d831f080a 0x1842268241014a 0x1c02a87a10b9a 0xbc1554095803a)))) (q (q (q (w 0x1e404a8031005f 0x1f9412080a50a56 0x1734030844d09b6 0x15400e80070f42) (w 0x3c41e388f10f86 0x1542e68061089a 0x11c2003c01d000e 0xc1a02ac40b022e)) (q (w 0x23c40038055150a 0x9041bc4055803a 0x1a6439884ff069e 0xd401b82a90a56) (w 0x743f287a10b9a 0xcf404b80a080c3 0x184154852b0a66 0x121c00e87e5006e))) (q (q (w 0x17341f7848901e6 0x46c02a80490116 0x744788007060e 0xfbc07983f680c3) (w 0x122403080dd017a 0x1e8447885cd00aa 0x114439b4055803a 0xfbc01a850280c3)) (q (w 0x98440e40798912 0x102c05c8079026e 0x53c1c68307017a 0x1e8447885cd000e) (w 0x45c1834079803a 0x23c402a80790236 0x126202ac007003a 0x16402a8485029e))))) (q (q (q (q (w 0x202202cc055003a 0x16400e80798452 0xc34050405580aa 0x22e295807680b3) (w 0x28204ac38b0e61 0x50c018409780fa 0x14417d409b8fca 0xbcc09940a58a56)) (q (w 0x4645d540ad8182 0x17417a8375060e 0x173402a8007029e 0x17600e87a111e2) (w 0x8f205cc2d100a9 0x9641a987e50256 0x113422b889b0b06 0x173408c80090086))) (q (q (w 0x23c402a80610f42 0x123c1c240c5803a 0x15d444d40e18ace 0x38600e804301c2) (w 0x182071c0e30549 0x7402180af01c2 0x41c23c82c681c3 0x1734019814f0c9e)) (q (w 0xd2402340f18f42 0x1f9409582aa808f 0x3c406180ef008e 0x314071825901c2) (w 0x2e416a8061015e 0x2c00480430f42 0x17344788119015a 0x1740a78055003a)))) (q (q (q (w 0x4b2005c05503f2 0x2b409a800d0066 0xc1c08a80dd017a 0x154003814f0016) (w 0x743d088f10b9a 0x92c05f400b80ba 0xfdc01980ef001a 0x140c08a80dd017a)) (q (w 0x15c02f830701e6 0x23c43d0805d0016 0x1c00e814f0b9a 0x8cc02d800780aa) (w 0x13a4320400b803a 0x53c02a80070016 0x4c0e14007803a 0x2d0c19880a08017))) (q (q (w 0x7626b83008027 0xc82019c8ad0141 0x4c48c4047873e 0x191c0ba82aa80ab) (w 0xe432380550072 0x15e0a1870c80ab 0xa8a02dc06f0cc5 0x29c4050405d8072)) (q (w 0x6d413885ec80bf 0x2b618b81fc80df 0x18a205cc06707fd 0x147a05fc6c103ba) (w 0x278436540c381fa 0x1b0441782b8818b 0x38641682aa81bb 0x38e36685290d95)))))))) (q (q (q (q (q (q (w 0x1b2a04ac0950e5d 0x2fc36840f18a5e 0x11ec36040bf8fd6 0x243c0a140f381b2) (w 0x18a207bc6c10d96 0x146c1be40fd8636 0x1b4413c875c81ff 0x26c438d41018df6)) (q (w 0x1bb436c87190d82 0x41e1d68648820b 0x159c16e848f0a99 0x1f9421a8226822b) (w 0x19c0a541199016 0x4ae29581388237 0xae2096c57f1021 0x195a099c01f0fda))) (q (q (w 0x1bb209ac37706ce 0x20403f413987ea 0x4f61d6864a80ff 0xea20b2c9e30e35) (w 0x1365ca8447009a 0x2b2427c83130c21 0x3d411b804d03d6 0x1bac2b38b95088e)) (q (w 0x1a0436f84d5080a 0xf2418e86bb0dd2 0x14dc31586dd0db2 0x354138404d8b02) (w 0x167c05640f58222 0x1b443ae81a38f6e 0x44c12741ad8e86 0x34406a81ab04e2)))) (q (q (q (w 0xa3c11a823704de 0x1a6c3a3863f0486 0x3462cf84d50da6 0x1f042c0857f017d) (w 0x13440381ad01a2 0x44c07a40bf8b02 0xaac13c88c70a6a 0x1a1c360882f0e36)) (q (w 0x160429b84d5017e 0x1b1205fc04d0b3e 0x34639a87371362 0x18ba06ac59f0491) (w 0x34405f80d502ca 0xcd2026c581009a 0x22429b823b039a 0xba417286810dbe))) (q (q (w 0x1dc0f685330dd6 0xc7437585670b8a 0x160436c86e90d76 0x68c34b40bf809a) (w 0x924368875d0e86 0xe9a07ac59f0e32 0x2de40e5823b0402 0xb742b382730d2e)) (q (w 0x167c363867d0da6 0x8ec0e388b082cb 0x22429b82d905ae 0x24c3a3869b051e) (w 0x59414787b70606 0x22405f80f501aa 0x41429b8581009a 0x160405f80d10b02))))) (q (q (q (q (w 0x1b9404586d8809b 0x1d5205fc04d0113 0x4ac3aa40d18352 0x11a43ab40d58b3e) (w 0x16040d480d1113a 0x412026c0bf009a 0x136046804d0b02 0x40205cc0b9081d)) (q (w 0x125433b84c30212 0x1cd42bf81e701b2 0x27c2c086e90da2 0x11205fc04d070e) (w 0x15fc0f380d19296 0x3d61c3812d0d76 0xb6c369894b0985 0x24c369410185ba))) (q (q (w 0x40608089bf0257 0x79c3cb804f08f2 0x5961c3809f0afe 0x11e402780b908e9) (w 0x5942bf81e70202 0xe1c04f858101ea 0x79a05cc0bf009a 0x1b143f6857f0572)) (q (w 0x160405c80bf8dba 0x19dc08b82568173 0x15fc0f380d9092a 0x1d5423e87970c12) (w 0x28a437486d10e6a 0x79a07ac049070e 0x40623c857f07fa 0x101405081690431)))) (q (q (q (w 0xe1c080804f0f2e 0x160405c80f5017e 0x112026c08d009a 0x110406840b984be) (w 0x160435e857f03ce 0x2fe02686f10df6 0x110406c80c30555 0x160435e857f03ce)) (q (w 0x1bb437886fb1796 0x2fa026c08d009a 0x12ba026c04d070e 0x2fe263848109fe) (w 0x24cc32d84350ced 0x1ba436880d9034e 0xb6c04940c383ce 0x34421a83bc81a3))) (q (q (w 0x30c0f386bb0dd6 0x30e02685810afe 0x3d633189550571 0x12c41f681b70291) (w 0x3d4087884707a2 0xebc15c40f585b6 0x3d421a81990203 0x15fc0f380bf0186)) (q (w 0x1ba205fc581009a 0x1b32061c71901aa 0xb6c0878847025e 0x3641cb40d58216) (w 0x22406e80d50332 0x2fc061857f03ce 0x2fe046804d0b02 0x26f2061c09f0659)))))) (q (q (q (q (q (w 0xefa06ac4c708ba 0x11d41ab8109082a 0x2fc1c380d5009e 0x24cc33340bf809a) (w 0x3d608086bc81bb 0x37636a843501b9 0x3d406e83f50ded 0x1af42bf81e701b2)) (q (w 0x1b540268bcb0b02 0x1bf206ec0bf0dda 0x37404640f587ae 0x4065e582aa81bb) (w 0x1bdc05083550a5a 0xadc5b887970672 0x354475846f0fae 0x2fc06e83870092))) (q (q (w 0x1604099404d809a 0x58c00380370bca 0xfbc15b4037809a 0x27e1c383df013e) (w 0x2fe1a583d9076d 0x1e3402780b50785 0x2d61c380bf07de 0x13a01bc0370119)) (q (w 0x1c420140dd87de 0x22c1bb4071829e 0x22c32b412f91a6 0x56c09783191016) (w 0x13403c848500e2 0xa7c050408b806e 0x1e5c09a862b025f 0xe1c15b804f07ba)))) (q (q (q (w 0x56c0af84050116 0xdc03c848500e2 0x152a01bc08d009a 0x159c27f83eb01fe) (w 0xfbc13686fd067a 0x1bb437887a108f2 0x2c401a85f28117 0x11cc054881d026e)) (q (w 0xaac21e8117017a 0x1e842e68007029e 0x814202808b0de2 0x2d402680370df6) (w 0xdc1028007029e 0x23402687a10b9a 0x1c409c86f6806b 0x101401a8205090a))) (q (q (w 0x4ba045c04d006e 0x22c1c3804f0f2e 0x1c437b86d5080a 0x13401a8205090a) (w 0x1b4a01ac08d006e 0x79a01bc4690572 0x1f4143404d8086 0x2a608484ee8117)) (q (w 0x1ac416e89bf1169 0xdb427e40b1927a 0x45412d83f10182 0xa0c14c864d01be) (w 0x275414e8bf703da 0xf41858583000a 0x2d7c0508699080a 0x2d649e86b105ba))))) (q (q (q (q (w 0xb7429780930d95 0x2c40e780b5020a 0x1dc49e86b1116a 0xe52058c0350776) (w 0x2db402780b588f2 0x1b4205ec38705ba 0x2de434b80bd015a 0x2841c385130a36)) (q (w 0x1d3c374875d0a62 0x101401a83bb0e86 0x37e5b6803c8183 0x12423b80fb0d05) (w 0x4160ce81e681ff 0x3fc3948ae10cc9 0xe1c06f810501f6 0x1b8c2b385310142))) (q (q (w 0x30420280350dd6 0x8e207fc0b100ee 0x102c23b88d905b6 0xdc0f380fb0322) (w 0xe9a01bc049051e 0xdc369899705ba 0x144c28c851b01be 0x30407f825d070e)) (q (w 0x2c420280350776 0x2f43f6403780ee 0xe1c289851b16f2 0x1cbc39b85310142) (w 0x2c403b80370dba 0xde20280350776 0x2bac14080491611 0xeec15580b18ec6)))) (q (q (q (w 0xde01b8405006a 0x2f633884350ca9 0x160c24280631405 0x231a031c3db0776) (w 0x18c36940c182d6 0xa6421a86eb0182 0x40a031c4350cba 0x43c09280bb0746)) (q (w 0x14841c088d708f2 0xd9c11f854d03b6 0xf6c14182990cba 0x28400186eb0cf2) (w 0x43c42386d302e2 0x14c403182db0cf2 0x1bac3a882ab0d62 0x18e01b875d006a))) (q (q (w 0xd403189030555 0x2ee2228063880a 0x196c33b86171821 0x3fe24281bc8183) (w 0x69c36880030182 0x22d437480a10cb6 0xd43a78531006e 0x2d446b40c18176)) (q (w 0x153428d85210702 0x22d416e83db0182 0x18c2cd80350dd2 0x8fa05ac0bb006e) (w 0x3062b388230956 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,123707340480647),(3,1761313),(5,247725468772589575),(6,98967590600851),(7,657604719695413264),(8,68177975582745),(9,6899474140169354084374),(10,14362787926),(11,105562713768000),(12,7859245322787246628978),(14,36574101684445491195469849),(15,12214255649),(16,131956831797370),(17,62264255011647071046721553),(18,8301877106365375635479),(20,69521130766660912129826958),(21,8301904116413368852534),(23,15503671406),(24,1035951072483262497),(25,12550520878),(26,136354945564858),(27,74961665822245421465477152),(28,1581239),(29,1085459878837821574),(30,1035928528602734689),(31,549472143847866379),(32,123707273224246),(33,1761394),(34,909811793634459680),(35,309522188754847181956343857184),(36,1695883),(37,1013431425079377953),(38,12483182678),(39,120960172245126),(40,16107331696),(41,75264524637605817443016904),(42,3914881416596413291893719637884950),(43,1008919574416777312),(44,11677941863),(45,55011880739619910470516768),(46,126456790638765),(47,124258371461166),(48,123158188228641),(49,74960485203569021429489696),(50,51989713904173907562283144),(54,4169428079254035619857),(55,252553672137058329290067755014),(56,1085491220019937313),(58,6715051740376267489309),(59,12483190894),(60,123707944304673),(63,8855369496720516964464),(68,1080977172749770810),(69,1040448076048097425),(70,1892466),(72,4464575984431777832985),(73,544971293066715168),(74,1080990369439498336),(75,113809185431598),(77,8486511193485508296737),(78,123155772473377),(79,1085494517682118801),(80,1425454),(81,132506722246801),(82,8855364972779118911567),(84,13892698139),(86,2474738728080083262023820852469806),(87,14429413491),(88,131956832223343),(89,67077591801903),(90,614091104350567857571316113440),(92,909780456948629526),(93,74960485203564073291620384),(94,8892366595144202551320),(95,1040445326933696657),(96,337600155542998700564887815877090708299834),(97,8892371098751481798858),(98,1035941176207597622),(99,72543814137957075554582560),(103,2147696662),(104,58035302232925687024902176),(106,1040455223813464266),(109,113812876869786),(110,932356186963157126),(111,8486434619646318420065),(112,1080990366889361466),(113,1080990366620835894),(114,132506654728365),(115,869293695874343065),(116,216198623455920142),(117,1008923972597653593),(118,1013424279059439769),(119,14228750536),(120,1035927977303072822),(121,7600896327962235428887),(122,105560498765883),(123,1035941176476614710),(124,120960037904541),(125,118211392954503),(126,6715263404610951577622),(127,123708950945926),(128,864793390754938944),(131,56220658967262052693262391),(133,1117024659453141020),(134,8892267506062165663886),(140,1085480772779491361),(141,9596780566),(147,2039922),(148,9150598484287764537398),(149,6715173355708886777888),(150,9150625515231645474874),(152,123709555335328),(157,74962293083605374415929496),(158,58034047696683996455370807),(160,614090802155871347266760179745),(161,8188125263),(162,106115422855328),(163,2147663886),(164,2147696654),(165,1745010702),(166,30790016876566),(179,131951865233441),(181,123705259122711),(182,391848905400385550),(183,127005808066583),(184,35738154893344),(186,33551270559020860517572640),(187,58337127706334036440309786),(191,131955288072304),(194,123708951240857),(196,30225064158939170161885194),(199,1017916332405285031),(201,1013428677374115997),(202,124804368777350),(203,131951194357894),(205,1035941174194331672),(207,1035930730847658157),(210,131956831371311),(211,517949695235383321),(216,136905372737696),(219,927841588460568591),(221,1085494517078286505),(223,614087780985137541250898649135),(225,30239925518358),(226,1035927981128999046),(231,16175087821),(232,8264952087524081369121),(233,1035919732711039073),(234,5030631860934666132269773872103568),(235,106114214789257),(240,9596829718),(242,1121520013012082833),(243,14362820694),(244,111611772813446),(247,72544035688058040643354720),(249,13892796431),(253,1121520016837656691),(257,990902981179441290),(259,1085497268071907495),(261,1013431426085945377),(264,549472143847866410),(266,562985691307573277),(267,495422350444281870),(269,118211392782450),(270,1035913683047555097),(271,1035941176878776384),(277,122105197422654854925770786),(278,105563317993505),(281,12886179873),(287,132506722246863),(288,132505379938449),(290,113811198787729),(291,132506251952273),(292,8187928623),(294,102816485367922),(295,53331615760401),(296,842273747041992818),(297,1035933477075992609),(298,102816350888050),(299,932329791099953184),(300,819754100241612915),(302,124258706997422),(303,85218660974614),(305,1013428126611669137),(308,8523328116590300037175),(314,123157785567328),(315,123709421101171),(317,103916399616155),(318,7600927847665693360206),(319,8486466157489234174016),(320,131956563632263),(328,4095614081361433067545),(336,131949650665584),(340,7718420539),(341,999534),(343,126457662619695),(345,68727195099215),(347,14765654223),(352,1499250),(353,136347697217651),(354,16711630958),(356,13892771987),(365,105565599793213),(368,47830903496718),(369,15235440754),(371,123708749348897),(381,8855364977177434046575),(383,15235178610),(384,544983387358937113),(385,544971292731113504),(386,105561304449071),(390,8188125231),(391,13893034094),(393,14942425704640249831496),(396,123705595469969),(397,43432856961041),(398,9150449853955188408377),(401,14430101658),(407,25840670949393),(409,66528238829624),(412,123709286916303),(415,1117015867252506713),(416,132506252378321),(417,68727664943207),(418,14094393483),(422,963870379506663438),(426,14295916658),(429,123315045737123898165157920),(431,8486430117692468551751),(432,132506654941329),(433,1085491219147604110),(434,106112536551457),(435,123708950913169),(437,113262180917326),(439,14161174642),(441,119309226336310),(443,1080969473349779489),(447,463918594133516335),(448,123709622419609),(452,7600617066851046457376),(457,131956832059514),(460,123155772538913),(461,8188207151),(466,10402136086),(467,563017031416119356),(468,53332488618016),(469,1117019165787865203),(471,1116998272919207993),(472,463918595677175855),(473,120960709116018),(474,563013732813996092),(476,837753100084658209),(477,15436898419),(482,111063224967282),(485,4169428079254035374094),(486,1080988169745850483),(487,132506252345504),(488,119309226369078),(490,4482917660280064795871778228568211),(491,8389509179),(496,43435675926575),(497,123709286916241),(498,869287097595772944),(499,35738154819601),(500,8154402232965555208239),(503,14832697501),(508,72543814313632103021019278),(510,544988887400505376),(511,10402136078),(512,136903761952921),(513,132504037228577),(514,12483256435),(515,1008908580777058337),(516,117657073311859),(518,7121163874714197819408),(519,7637789811713487462515),(520,1035941726232363123),(521,851280397144834163),(524,16443416783),(525,7121276472951219290128),(526,8154420235271450837128),(527,6899902032168378056819),(528,83571139043352),(530,963881381267652723),(531,8338838115515615297562),(532,1035941176476123194),(534,48384350666774),(535,47834259308566),(536,8486430117694683340827),(537,15101272279),(538,132506251927705),(540,98968060395688),(541,1080994216724144288),(546,8389550190),(549,6899870498173819601010),(556,68727194902575),(557,6715317436811363745814),(558,123709890896079),(560,7896138809285666750528),(561,74961001739456566415196192),(562,136902150979737),(563,544998780790300697),(564,4612230989720387518496),(565,463901551636111382),(566,1013416029835419671),(571,118211392807059),(581,837736058862813242),(582,819741454247182390),(584,4612231017210728374301),(585,544988886527975456),(587,132506251952281),(589,131955220758575),(592,132506252337312),(593,100063813460022),(595,106115422748829),(596,74962256262186367517638710),(598,132505379938511),(601,98967791960232),(606,1013423729303625881),(607,98967590625448),(608,136355079839911),(609,111064097464474),(611,15101305032),(612,132506252452049),(614,1121502422503907500),(615,123705796829338),(616,106115422871712),(617,47832447057946),(620,4243142982560129671193),(621,116562259992721),(625,1121528812595175628),(626,9187491979582747443345),(628,123707608793245),(631,13892796558),(632,14564319436),(633,1085491219684491424),(637,33853944681719847509622818),(640,15100747921),(643,927843786074480655),(644,4538444013425616412704),(646,106114617417881),(655,544988887064903712),(658,14564319433),(669,309521886228307428464094838833),(671,963884132261617799),(685,13893181582),(690,1121523865061097589),(692,123709018054801),(693,463919145969901590),(711,4612231007314452414493),(715,1049465169229766826),(720,131956563468463),(726,106115422724241),(735,4501523500381562552346),(742,123158188458017),(747,463901001343385614),(752,15089887040847405711394),(754,14362001441),(759,355814610286411798),(763,1035951069798907937),(764,8265069139324829958166),(765,1035908187906162790),(768,1080944184179867760),(772,1116972981198831736),(774,15168258091),(782,927827295346475041),(792,1080969472007086127),(831,819735405792378934),(833,837749804301860922),(834,1085491219147604166),(839,123155504037921),(843,562985691509030944),(844,1035951073422860384),(846,98967590600828),(848,106114214789273),(852,8486371557154893905944),(856,126457662636143),(857,842273747645841542),(865,126456320450662),(910,30238314774542),(932,1035951070939758625),(945,131956832059503),(947,136905372737737),(948,12953493664),(949,131956831797359),(953,9150621011629736509529),(955,113813211979918),(956,113813212225681),(959,132505043869838),(963,35736275566606),(966,14765670607),(971,1040445326933483655),(972,32437740740622),(974,16174932173),(976,123158188392481),(978,30238717460502),(982,8892375605099619737734),(983,74961887183172657987985472),(993,120959836577949),(1000,105561304449088),(1001,86322065752122),(1002,80273610948732),(1008,64683139718089551261589536),(1009,8301989711202151415872),(1010,1008919579114192929),(1011,123709555318944),(1012,7600617052554576388128),(1013,9150593984536427307062),(1014,9150593972441799458873),(1025,66801121396443998319747208),(1028,105563586494497),(1031,105563586265121),(1032,9150593984536695742522),(1034,927847083804196911),(1035,1013430876934512797),(1039,1022377595532795942),(1043,113812004266123),(1044,106114483200153),(1046,1080990366889271354),(1047,9150512907648506642489),(1048,1035930179346415643),(1052,9150598488137598763160),(1054,1080990369439408224),(1064,65289705903524282327285908),(1070,102816753819802),(1073,1035941176878686272),(1077,8053899350),(1078,16710942806),(1082,8486466158039661658246),(1088,770182610516664346),(1089,1013428676904624273),(1094,113259563843727),(1095,869296995013304476),(1097,131956563747018),(1098,355814610286411801),(1100,8892393616199191724176),(1105,869281048066981904),(1108,13893157006),(1113,819708464468508697),(1114,1117019165250486383),(1118,124807523049625),(1123,517946396499173398),(1125,120960373448851),(1129,927847086018904097),(1132,14094557338),(1133,905332938857848998),(1135,132506319282349),(1142,15101214925),(1144,123158188490785),(1145,1080990367291924544),(1146,1085485721589465289),(1147,13960339654),(1159,102266796204086),(1160,123709823721632),(1161,131956563632332),(1163,9150548933144977547322),(1164,102264782938136),(1165,4538335941879778246681),(1166,123156644888609),(1171,102264246067216),(1173,32437740716054),(1174,102265051373596),(1176,11745468558),(1178,85772108693537),(1182,1035941176476033082),(1183,16711630971),(1187,102816284008602),(1188,106114483224733),(1189,85217990074400),(1196,106115020071065),(1201,463918595744325646),(1202,6641602578040792293393),(1208,36574175471421786570547247),(1212,132506990534801),(1218,130307229155533),(1226,7084391996402779259034),(1233,123709354033359),(1234,869297544366366874),(1239,436896997308817433),(1240,4612230989720387510304),(1245,116006597615641),(1249,102816485294234),(1252,96218677207186),(1254,114363102257297),(1261,127005338247303),(1266,8597119600884155211944),(1268,7637771781922016583734),(1269,127005338452137),(1273,869296444452053046),(1276,7084391993653597536410),(1279,8486367043658990870592),(1281,15168299178),(1282,8855274904080005603375),(1284,3837386685927263756335),(1285,1080988167933608090),(1287,8486511180284925698087),(1290,113811198886023),(1291,1049465171377447046),(1295,113259361722383),(1296,463901001544753174),(1297,106114214731921),(1303,62266764079580672197779488),(1306,837768498281513018),(1317,102816082641051),(1319,111063292403859),(1325,101716571013289),(1327,136355616964781),(1328,11745468582),(1332,136902151209141),(1335,1117024664419237999),(1339,136902151053472),(1342,11745239179),(1351,106115490029747),(1352,819723307741085722),(1354,13960339598),(1358,1117015867252736089),(1361,1035945575999725768),(1363,4169428084752130891790),(1364,47832514355238),(1367,3800466176732373311510),(1376,927841582420713487),(1382,12953518113),(1383,4058576456583313965070),(1386,47832447057934),(1387,833229156942012438),(1389,123155772309537),(1391,123708951093393),(1395,4464621008332886638617),(1397,131956563632275),(1403,1035941172315086919),(1404,467997858884264306003884032134),(1405,391856601981902880),(1410,1117019159747502185),(1411,13892968587),(1412,8855473063568490938479),(1413,35737282199569),(1414,131956563345578),(1425,927840490828922958),(1426,96218677321863),(1427,8486430115490425069607),(1431,15168037003),(1435,117659959230487),(1436,123154966257689),(1438,1035926881885814886),(1439,132506722099345),(1441,43433863675926),(1447,1008919572671488015),(1448,43433930907686),(1453,1035911484024561697),(1455,126457662529583),(1461,14765645971),(1463,13960339591),(1464,132506252337287),(1465,1121528812259319953),(1468,562985691509096480),(1472,7084369427269700288538),(1476,1035951623716331725),(1478,355820107844550678),(1482,544999333096521784),(1484,131955220668463),(1491,7600707124547123798048),(1492,391845606865502237),(1496,131953878589552),(1499,463914196019839023),(1509,864793391291850816),(1511,837755299107913761),(1512,4464575989931483717687),(1513,1035933474257379361),(1514,4464575989931483717654),(1518,106115221364881),(1524,4612235490020338933786),(1530,1116978477548707933),(1533,106115221397649),(1542,1035952173472145547),(1546,124258371461259),(1549,136351925100664),(1554,117655999504470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573549 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb426088db13c9 0xadc47b8481098e 0xc7400183db070e 0xb6c0b880350506) (w 0x14c405080c1086a 0xdc01a86e3127a 0x30603180b50176 0x13ec0c5818d0aa9)) (q (w 0xe9c1da838f0402 0x159c29b859b0d2e 0xa5403180c105ba 0x30423480b5052e) (w 0x1d5205ac063016a 0x3062cd874f0686 0x2c22082c59b01c1 0x38c0018b0715d6))) (q (q (w 0x1d8c06083bb051e 0x41405d84690ed6 0xdc03180b50182 0xde0808003806a) (w 0x1af4031cad503cd 0x27fc26187af11ea 0x13bc1c3866700ce 0x23cc36a8109021e)) (q (w 0xc01a803710c6 0x37c2df86bc816b 0x2d41c3851903be 0x1bec5e586d50776) (w 0xdc29880a110c6 0x2d601a80030dea 0x43c5b880ff0ccd 0xb6c44040bb8daa)))) (q (q (q (w 0x2dc41c380ff0a32 0x218c05a86f10176 0x1b545e5803711e6 0xe01a83bb0006) (w 0xb0201bc0bd0e5d 0x36402640b58006 0x1d74284890e809b 0xaac37582bd016a)) (q (w 0x30626981e68177 0x40636880df8086 0x147c23c83c1056d 0x37c369410587fa) (w 0x2ee00180bb016a 0x24a08ac0030085 0x20441558b950b46 0x10ba049c6e90dba))) (q (q (w 0x11d41fd838706be 0x34406c848508e6 0x4540f380930556 0xd437480bb0212) (w 0x24e05a831d0d76 0x1aec04981150181 0x24e05d83d7016a 0x13bc1b780810d05)) (q (w 0x24f4084804911b2 0x37c37185310142 0xc01a82c10d76 0x3c441740b58126) (w 0xb6c09540bb851e 0x1cdc5b880ff0582 0x1d5c02181e7020a 0x1d743a886b10a52))))) (q (q (q (q (w 0x3060498003006a 0x2ee16080bb16f1 0x34616089b101c5 0x13bc1b780810c11) (w 0x402078c04911b2 0x28407881090582 0x4063a788b50a62 0x24c05a80c10176)) (q (w 0x1fb205dc0350006 0x10c0f38b79020a 0x30408080bb0582 0xd40018093016a) (w 0x10c50b823e8203 0x2ec1c38b710d0a 0x2ee0808003006a 0xc06080d10169))) (q (q (w 0x24c01a80bb14de 0x1bf205ac7d10127 0x24c36a80b50b3a 0x640218874816b) (w 0x2e0205dc017070e 0xecc5b581e708c2 0x2ec25684db07f2 0xe1c2778a950212)) (q (w 0x2d2060c0170092 0xc06080b590c6 0x1b52060c0350126 0x2ec3f140d181ea) (w 0x2d400b83a1152a 0x24c00180350182 0x46429780bc8007 0x24e0ad81550ec6)))) (q (q (q (w 0x24c129836716b5 0x2ee1b38402816b 0xc155816304e9 0x249c18c89188183) (w 0x56c15580c10466 0x282060c00302be 0x1a6429883df139a 0x3d601887a1107a)) (q (w 0x14a43b58adf06ed 0x121404980b500e2 0x58c06080f50466 0x344038c003006a) (w 0x2640e986f08127 0x28403e8225079e 0x218c298840307be 0x1bec37a809311e6))) (q (q (w 0xd4001814f00e2 0x1ba038c2c50007 0x131a037c1c9030e 0x133a049c4b51106) (w 0x60c049409982f6 0x18840b9840c8127 0x44403781c2816b 0x4c2037c243118e)) (q (w 0x143433140c18302 0x51c3cc80d1966e 0x4140f340f58072 0x44601c86d10203) (w 0x97c277406380c6 0x44406c806300ce 0x5bc22d406383ce 0xdcc36280c10252)))))) (q (q (q (q (q (w 0x252c27740c18072 0x304088cad500ce 0x18e0f3802f00c6 0x35427888170405) (w 0xe1c08286dd04ee 0x1ba404681e70092 0x70a031c57f00c6 0x3641218ad50426)) (q (w 0x30601c85330d82 0x198c314810f049d 0xe428689f317ba 0x1b4c2488662822b) (w 0x276c1ac81bb07ca 0x2cdc18d80fd06c2 0x1b4425480e5022a 0x39624e80390d82))) (q (q (w 0x134c037c11300dd 0x90c26a8ad50016 0xbc03180c101b2 0xbc06080a101ca) (w 0x5d2060c1e700c6 0x30436c86bb1022 0x18c0178039093a 0x60424b40c183ce)) (q (w 0x6dc07a80a081cb 0x1b0436280930a66 0x193207ac03906e6 0x1c6438680e508ce) (w 0x1cc207ec5331732 0x1ba089c70d0a56 0x134c06c82430016 0x79c07a80fd15aa)))) (q (q (q (w 0x18ac27380a28017 0x2b54033806b044a 0x14ac29986e50142 0x2c36c86bb0dba) (w 0xbc26a80390182 0x2342bf81e700c6 0x1ec3e9400b8ae6 0x9a405f88a901b6)) (q (w 0x1b745e781610c56 0xbe1c3801f025a 0x53c13b84f10261 0xaa40174063800e) (w 0xd9403d840e805f 0x14b40bf87310c02 0xe40248063005e 0xbe2b980a10016))) (q (q (w 0x2142035c0070799 0x236447b868f0156 0x45c1a58525017e 0xb241c3814f07de) (w 0x22c21183d480df 0x27403e87791262 0x654164806f0732 0x53c1c38797009e)) (q (w 0xbc005806b0092 0x1ae08b84ce805f 0xbe0058063005d 0x25244ac86a10965) (w 0x54c085406f829e 0xbc5cc80768117 0xaa424586e88147 0x19a4037864c8157))))) (q (q (q (q (w 0x29f417d80510a56 0xd940ab815d13b6 0xbc00580ab0226 0x2ae2b980a30142) (w 0x24c272845f098d 0x294035861c8127 0x14044ed8a7d05f6 0x24441f9406b829e)) (q (w 0x12140a040a5896e 0x9dc03580a508f2 0x2841548007029e 0xbc00580ab0146) (w 0xbe01780890ae6 0x7c06c8ad71599 0x2c00385e50072 0x14cc04f86d880d7))) (q (q (w 0x1bc31580a100ee 0x1b745e783b902c2 0x1de017800b00d6 0x18ac33283ed0ad1) (w 0x394324815902a2 0x1ac01780770113 0x2cf2005c08d0016 0x256441481730d42)) (q (w 0x11dc12b81e6805f 0x12427780810bf6 0x1b2c41882ab0ec6 0x1ae084800b0072) (w 0x1de03384ef0e19 0x1d8c028807f09dd 0x42403582ab0a52 0x90c213406b8016)))) (q (q (q (w 0x40203fc3870776 0x1fc0938a6f0086 0xe400580e30ec6 0x2c155806b107a) (w 0x306c082838880d7 0x1d5c0f3893f067e 0x1ac2ce859f0086 0x70a035c06b04ea)) (q (w 0x1ac010407f964e 0x141c0a3409f8016 0x1cc03f40a38436 0x41460d407f95aa) (w 0x24fc05181e700fe 0x167c02682bf0212 0x1fc510872e80ff 0x1fe2cf82bf009a))) (q (q (w 0x33c04f859f0099 0x1ac050803900fe 0x2d0a03fc09f0016 0x79c08286c101e6) (w 0x1fc36286d10086 0x28404f859f127e 0x892035c03900d6 0x1f41c388a90052)) (q (w 0xaac1b287630053 0x8403580070016 0x8600580950016 0x2c418802f0bed) (w 0x1fe05a809c805f 0xdaa04ac93f1835 0x4fc00385e5154e 0xbc03f8bb1048a))))))) (q (q (q (q (q (q (w 0x5740b081090042 0x2884361402f80d6 0x364005802f0142 0xe400f80070bca) (w 0x9d401082bf00d6 0xd7c216402f8042 0x1fc04a80290882 0x179406c816102ba)) (q (w 0x2c01c801f000e 0x101c010402984ea 0x2c361407f80d6 0x3bc00c835c812b) (w 0x1ddc00cc55b1152 0x1fc0a580670a0e 0x1c2f280d90016 0x2840178039003e))) (q (q (w 0x1ac010859f0052 0xf7c03e810c8043 0x10c4286819a8053 0xa4c199402f8016) (w 0x88a035c4490ace 0x12cc2878b25010a 0xc9422182f7008a 0x22d42ba84cd03ce)) (q (w 0x226401786b100d6 0x73c084805d0862 0x8400583bb165e 0x11d420b84e280fb) (w 0xc8c1c388d90756 0xe40e7807d00ff 0x2c1dd81090042 0x1ac403588b480fb)))) (q (q (q (w 0x10c40178bfb099a 0x8401c807d0052 0x1ae155800b00ba 0xa44389801d135d) (w 0x76005802f116a 0x74017c10501e1 0x1ac093804303ce 0x5dc00ec1090556)) (q (w 0x1b0200ec01d01be 0xe1c360406b8286 0x2c3658143008a 0x143432388b30212) (w 0x7401c810f0cc6 0x198c5f486d2808b 0x3ec501848d03be 0xe403580390646))) (q (q (w 0xeec022801d0d96 0x2852035c00b0072 0x40c360803b0036 0x223c17e8267049e) (w 0x2f7431483250a1a 0x32459b803913e6 0xf4403580cf0072 0x2c00e805d0042)) (q (w 0x198a00dc0450072 0xe459b850d00ea 0x49c02187eb019e 0xe400e80450036) (w 0x28412e8b5e8037 0x2c00d83bb0556 0xaac10d8b5e803b 0x2d7a01dc1090016))))) (q (q (q (q (w 0xec0f382ab04ae 0x7400580a10212 0x7402680cf0036 0xee18686ca803b) (w 0x2c00d801d0142 0x1fc34c401b8072 0xeec0e780390556 0x8400d800b0212)) (q (w 0xe40bb86c4803b 0x1cbc02c801d0036 0x236200ec00b0036 0x79c0a1870d1376) (w 0x49c02186510e6a 0x116005872f0a1a 0x2845a18077028d 0x43c336804d008a))) (q (q (w 0x6c01c86c50212 0x37c3624045803a 0x74022801b0072 0xa40a1864c8037) (w 0x12cc3a4891d055a 0x53c566805d0ed2 0xda4551401d8072 0x1161ef8b3f11ee)) (q (w 0x1c155836516be 0x6c0ae801d0142 0x15a026c00b0042 0xe400e8b390052) (w 0x13439780590e5e 0x6e010800b0036 0x7601c80d901a1 0x3ac28689af00a9)))) (q (q (q (w 0x306c1af892d06d6 0x742ce893f0016 0x167c02181e7021e 0x42401780f70036) (w 0x79c49f800b0072 0x7600d859f0086 0x364368810501e5 0x10c0f3893f0072)) (q (w 0x167c00e80cf005f 0x3cc0f3401d8036 0x364487404d8086 0x15601c804303ce) (w 0xe43618a21121d 0xafc02a80a10016 0x167c01740558b3e 0x15e283814a805f))) (q (q (w 0x7402a802f019d 0x9d400d401d8036 0xbf4073865c805f 0x2c52f83290ed2) (w 0x8400d859d127e 0xbc00e815d029e 0xafc510809480ab 0x1c2f280d90036)) (q (w 0xe4017801d003e 0x15a035c0550142 0x7c00385e501b2 0x28401c802f003a) (w 0x156035801b00aa 0x1e742cf811b0031 0x7c06c806b00aa 0xbc00e80070bca)))))) (q (q (q (q (q (w 0x2c01c80210036 0x6c00580e08037 0x5240848322803b 0x1aec06c81e7127a) (w 0x6c00582ab0072 0x71415681028043 0xc8c07d8123014e 0x74c286800b0072)) (q (w 0x7dc22685750dd2 0x4341118225095a 0x79c324802100ce 0x1aec06480d90196) (w 0x14c4050893d0dba 0x7400586e30556 0x7ca00ec01b0072 0x7406781470212))) (q (q (w 0x6c00582ab127a 0xee40378058803b 0x2c371801d179e 0x10a00ec01b0dba) (w 0x1aec06c81e7080a 0x8600e801b0072 0x4140f383a50435 0x1ba436e8021080a)) (q (w 0xbe00d801d127e 0x2aba02ac4050039 0x15402181e71022 0x1b7401786d90042) (w 0x7449f800b0dc6 0x207c12e40218036 0x2f3c03783b8805f 0xba02ac01b0dba)))) (q (q (q (w 0x16e402a80a10366 0x2c37186e509ee 0xe435d893f0dd2 0x15600e801b0042) (w 0x15402ccbd50db1 0x24fc374800b0dc6 0x1aec00385e501b2 0x6c36e80210072)) (q (w 0x13d40174055803a 0x2840d985b9167e 0x18ac02c80390d76 0x2f3c1dc806f01b2) (w 0x8400385e502c2 0xe435d800b0dc6 0x7449f86e90dba 0x4c200dc0550036))) (q (q (w 0x5ac23681e708a6 0x192200ec01b01b2 0x6425e806705c2 0x101402181e71712) (w 0x6c005882d0556 0x1a843b48a348043 0x1ba2017c01b0302 0xd1c01781e7020e)) (q (w 0x1b8c02e804303ce 0x24fc01c86bb0016 0x28142808648805f 0x2840d98b51112a) (w 0x8436c8405005e 0x1b8c35d882d0556 0x8600d800b0072 0xe1c28989851225))))) (q (q (q (q (w 0x7ec21983aa80ab 0x6c01c838700aa 0x78202ac00b0776 0x2e2425e8019166e) (w 0x154021800b0072 0x117407640198036 0x10c1018b89166e 0x2c01c801d0082)) (q (w 0xe4a00ec01b0092 0x7200cc00b0032 0x7601c804d070e 0x64010859f0085) (w 0x6c4a58098809b 0x154087892c80ab 0x1340f38055819e 0x64010859f003a))) (q (q (w 0x134020845a809b 0x167c00e801b0072 0x8fa00cc0190042 0x23dc15b84c706d2) (w 0x6c214802187b6 0x1b02026c0190016 0x2cdc0b584f30056 0x10c2015c0e50072)) (q (w 0x6c00581090132 0xac155892b00b3 0x2c1dd81cf009a 0xae00d80190042) (w 0x741558059019d 0x6400d80210056 0x6a026c4050057 0x15aa02cc0190042)))) (q (q (q (w 0x2c37186d9122e 0x79c02a81e7127e 0x740728043121e 0xac00c801b0072) (w 0x6a00cc059009a 0x2c1c9801900c6 0x6c0d883aa803b 0xe400c8007029e)) (q (w 0x13c200ec01d0016 0x2c015c1311712 0x64003814f0036 0xa9c4b2841a809b) (w 0xdc449a88030d42 0x12d43f383f3090a 0xe4a02ac14f0972 0x152202cc00b009a))) (q (q (w 0x296c1aa846f0a1e 0x12cc1a084c903b2 0x17409d832b0ed2 0x6c4072800b0072) (w 0x1ae00c814f0036 0x24d438e81090131 0x1ac0508247143e 0x53c00d805901ca)) (q (w 0x7c00385e501b2 0x13400e80390032 0x1a8425f8b0c803b 0x1b62026c8bd12b2) (w 0xb9a017c01d005e 0x140441c802f0b3a 0x1c0158405127e 0x2c00d8019029e)))))))) (q (q (q (q (q (q (q (w 0x1340ea402f803a 0x10ec289404d890a 0x23b41c184b705c6 0x13449a83810906) (w 0x174202802f00aa 0x1c015801d127e 0x2c00d8019029e 0x2640848056805f)) (q (w 0xe400f85e501b2 0x53c003802b003a 0x136005801b0032 0x13449681511231) (w 0x18aa02ac01d0032 0x15e37186d900da 0x16615f8a211061 0x52a02ec1530ce1))) (q (q (w 0x1340b3805700b2 0x28402a8501143e 0x53c00d802b005e 0x1c2f280d90016) (w 0x7401c8019003e 0x167400889188017 0x6400d80e50112 0x12b2005c00b003a)) (q (w 0x6615b878d06aa 0x3541c380490405 0x7d4050401b870e 0xae04080a0803b) (w 0x20a017c1b90141 0x884050404d841a 0x15e106876a80ab 0x28202cc20d010d)))) (q (q (q (w 0x2724050406b93d6 0x1d611180a080df 0x2be203bca4b0141 0x165c050407d841a) (w 0x2064a380a080ff 0x282041c4d10141 0x112c050408584f6 0x22641380a0810f)) (q (w 0x28204ac5a10141 0x2984050409993f2 0x28e0cf80a0813f 0x7ba052c18f0141) (w 0x83420840a7841a 0xa601480a08157 0x1792050c7970141 0x148c10340b5800e))) (q (q (w 0x32602b83048183 0x87a068c27f0279 0x2c00140d58016 0x136206fc2c501b7) (w 0xe1c06e40e1851a 0xa04449804e81bb 0x2c406f40e3870e 0x14ec34b40b18776)) (q (w 0x3ae0bc81e481cf 0x3b600a83a504ad 0x2c606d80b1024d 0x52077c57501b5) (w 0x3bc13580f18222 0xe9c03f856481df 0x2ac01487a081e7 0x3bc005826b0162))))) (q (q (q (q (w 0x14a014c0db024e 0xa406d83db0ece 0x24f403840298162 0x7fc07940538016) (w 0xfc10881df0312 0x9ac387864d0802 0xb7412183bb039e 0x231c142828b0506)) (q (w 0x1ce40568696807f 0x231c0d3803f0a5e 0x1ac42ba801501b2 0x14c155886304d6) (w 0xa406d893f0016 0x24fc005809b0162 0x36c093802901b6 0x36c49f8029055e))) (q (q (w 0x36c49f80d4807f 0x10d432640538052 0x2ea405e852f0cd2 0x24f42ba801501c2) (w 0x36c135805301be 0x49c01f80290162 0x53c0d8402981b6 0x36c058803f0052)) (q (w 0xd600580350053 0x9dc1c384f10185 0x15cc01a403f8afe 0x11fc07340298052) (w 0x57c0f2863e806b 0xd2029c14f101e 0xd54239403585ba 0x198c01a86d280e3)))) (q (q (q (w 0xd62ad80dd0556 0x11e401a8097018d 0x1b341c380a1009e 0x2c35e86bb0d8a) (w 0x2c406d893f0052 0x36a01ac0b10b02 0x25e00f804f8aee 0x6a01ac029006a)) (q (w 0xa401a80b10082 0x166200dc0b10b02 0x10641418aa30a8a 0x144c2718b79066e) (w 0x1e743698575070e 0x1af435d801b0006 0xa41e883bb0016 0x15cc0058003024e))) (q (q (w 0x25c027800b0006 0x15cc01d40038052 0x36c014893f0006 0x312001c0db0aee) (w 0x37c2bb80030052 0xe06d857301b6 0x2e00183bb0129 0xf1402f802b0329)) (q (w 0x74044838700ea 0x214169401b8006 0x2c04a82ff059a 0x6a005c003003a) (w 0xc1c3805f0776 0xa612580028037 0xa015c24d0005 0x7c4001403585da)))))) (q (q (q (q (q (w 0x7600e8002809f 0xa02fc1210005 0x4740014075823e 0x25e16680028113) (w 0xa04dc2cf0005 0x95400140a185a6 0x2b616580028157 0xa058c1450005)) (q (w 0x232c00140bd878a 0x31650580028187 0xa063c85d0005 0x293c00140d5868a) (w 0x1de03b800281b7 0xa03ec07d0005 0x1f0c00140dd932a 0x38660a800281bf))) (q (q (w 0xa073c2510005 0x269400140818102 0x20e041800281df 0xa042c0850005) (w 0x237c00140f3883e 0x3de274800281eb 0xa07dc5ad0005 0x2540014087810e)) (q (w 0x26604c8002812b 0xa07ec53f0005 0x270c0014025804a 0x28e05180028203) (w 0xa07cc0f90005 0x2940014103894e 0x41e3598002814b 0xa019c0330005)))) (q (q (q (w 0x163c33140038026 0x282009c6d10da6 0x262042c097010a 0x90404784870106) (w 0x223405b80c30a9e 0x21403b803301e6 0x7400580a300fe 0xb8c070400b8036)) (q (w 0xbc04381e901aa 0x2ac21c805500de 0x28c00580850056 0xeec052400b803a) (w 0x1dc00e80e700aa 0x1bd2005c00b003a 0x1bec35e86ed17a2 0xae24080708037))) (q (q (w 0xbe2098a8f04b1 0x8b2019c043166d 0x1bea037c80901d6 0x17c2fd407181a2) (w 0x13b402a405f80ea 0x156005801d012a 0x40421c80c1013d 0x2c02a806b0102)) (q (w 0x1d40cb400b803a 0x7403b800a80ab 0x761dd80e28017 0xa8439b84410711) (w 0x2bc1618c250b36 0x2d3c2eb406b834a 0x1ac00f81570e5e 0x98c1d5406b8216))))) (q (q (q (q (w 0x77c005806b0306 0x8c31f4077803a 0x30942cd82a10ea2 0x1da011c1a5015e) (w 0x2c00e802301de 0x3ec011407784b2 0x1ae035800a80ff 0x1ac0c181d700c9)) (q (w 0x34002800900b2 0x1fc0ef8023009e 0x26005801d00ee 0x166c15087e10e35) (w 0x15d459b85f90556 0x60c0a78a2300ae 0x12fc00e802314ee 0x26004800b009e))) (q (q (w 0x2600483bb0189 0x52006c1a50015 0x282438d4023945e 0xa843698751160a) (w 0x38c0578c250b36 0x15d400a404f8776 0x2edc38d405981b2 0x38c36986310ea2)) (q (w 0x2c1dd81a50b36 0x14c03040098012 0xc8c5af40538dfa 0x1961d5800b0556) (w 0x2d7c56a83230029 0x2dcc31f406b8016 0x2a03bc69d0e36 0x2dcc31b407f861a)))) (q (q (q (w 0x20603980690e26 0x2cf40408059028d 0x19407a800b00fe 0x2c01d83bb0012) (w 0x5540ad803680b3 0xeaa01bc6f517a6 0x1fc59e803714ee 0x53c00483bb01ea)) (q (w 0x1da02cc059000e 0xeac56a807300d2 0x1de0578065984a 0x2060578ad51849) (w 0x3d42cd80770015 0x128c02c40778776 0x1de004805900ee 0x4434e86a10841))) (q (q (w 0x1082041c14f0b36 0x44030880f086a 0x1dc04180858b36 0xeec004805901ea) (w 0x26c014802e8013 0x3a2014c009006a 0x21b2017c00b03e6 0x2d7c017821302da)) (q (w 0xa415586f50016 0x6844f283b6805f 0x164287810080b3 0x2d7c1ef8b3f12f2) (w 0xaac005822f0c6e 0x1bd40068009005e 0x77c080400d8052 0x1d3a006c009001a))))))) (q (q (q (q (q (q (w 0xa437a800d0606 0xaac107806a801b 0x2c186800b001a 0xa601a8a68801b) (w 0x36005800d0075 0x19c03984ef0e35 0x342cd800b0102 0x36006859b0da6)) (q (w 0xbe01a80c7064d 0xbc005830d006d 0x214004800d029e 0x340a78009005e) (w 0x166c029804e80b3 0x53c004802f0556 0x2c02c8057001a 0x32c35486368013))) (q (q (w 0x3600580cf065e 0xa0c15387731729 0x3425083270e5e 0x5443585750ace) (w 0x1d4412487131296 0xd400481090016 0x2c01d800b061a 0x2bc01483aa805f)) (q (w 0x341944029805e 0x2b4501400d8212 0x1b2c1248713001a 0xc341dd80090016) (w 0x194369400d8016 0xa4006859b015e 0xa61dd800b01ea 0x30941e687e90da5)))) (q (q (q (w 0x2c006859b015e 0x18da006c0290776 0xffc03380690efe 0x2400582490e26) (w 0x2c064800b061a 0x2a44612400d801a 0x424006859b015e 0x414368400d8012)) (q (w 0xd32017c6c50053 0xee00680358afe 0x2a027c5730019 0x111438d40539686) (w 0x15e005803b00e6 0x5f451180b104f9 0x5423183010c9a 0x15c109820f0afe))) (q (q (w 0x34039804f0e32 0x13e005803b143e 0x22a403a83570fa9 0x1024040806709de) (w 0x13c155859b015e 0xd5c0ca4057801a 0x12407180511152 0x19c00580570a5a)) (q (w 0xd6006804f006a 0xd5c1ef8075001d 0x1244548a9509de 0x2c01d806700d2) (w 0x3e01a804f001a 0x2c36084590da5 0xe6c3664035801e 0x3c369859b0016))))) (q (q (q (q (w 0x542b980288077 0xec01f86c50afe 0x36006800f006a 0x32007c59b0735) (w 0x160c00640298b02 0xee2bb800c806b 0x3422280390df9 0xfe014800b16be)) (q (w 0x1092027c37b0761 0x1cc027800507fe 0xdec3068216800b 0x14612404f87c2) (w 0xf40058751015e 0x1cdc00582490eba 0x18fc117804e800b 0x14c06684210a02))) (q (q (w 0x1cac1a3800b00e6 0x1d4400285830492 0x1c6c0058b5f0776 0xfc014803b001a) (w 0x2c0148b5f088a 0x12402a84ee800b 0x341878004807f 0x36c03e80dc809f)) (q (w 0xe1c02f82c901fe 0x17ec39780390016 0x1d3c606803d020e 0x14c401d80290776) (w 0xd407e800b009e 0x42a002c005001a 0x55c0b086fd1146 0x15cc002873702ba)))) (q (q (q (w 0x22c31f400d8b36 0x4432e850101ee 0x140a7859b001a 0x140431f400d8ae6) (w 0x3415540118cba 0xb9a006c00b1732 0x166c030802984ee 0x2c24d8005000e)) (q (w 0x742006c00d062a 0xaaa01ac14f0162 0x2c40a803b810a 0x1da401a403d800a) (w 0x2741cc80359446 0x91c49a404f829e 0xf4081804f092e 0x13a01ec005029e))) (q (q (w 0x32027c14f0206 0x14cc01d403d807a 0x1401e83150232 0x2b6a006c00b001a) (w 0x119449a403b888a 0x4201ec14f0126 0x42c0a88153088a 0x2d7c044803b007a)) (q (w 0x1400680090016 0x1404482328023 0x1c7201dc00d0012 0x22424b861d00e6) (w 0x2d400f80d9029e 0x4402781090016 0x1400680090076 0x1c2cd80288013)))))) (q (q (q (q (q (w 0xacc03040118556 0x4401c80310fca 0x345af8009000a 0x2fc26140098016) (w 0x1e8400483870112 0x74006c00511e2 0x1403c80118012 0x44002814f01ee)) (q (w 0x59c0078ada8023 0x53c08180050016 0x240318011000a 0x22402c400f800a) (w 0x3c002800d11e2 0x3401b8531061e 0x1400780090016 0x2ec02584b6801b))) (q (q (w 0x53c20183df001a 0x36004800f000a 0xf6c123820b096d 0x24007800d009e) (w 0x49c002c005029e 0x3600282c08013 0x232007c0050085 0x22543764011800a)) (q (w 0x1b0200ec64b0d7a 0x72014c64d051a 0x169c48d40318b9a 0x193438d80b302e2) (w 0x2c5af8b8d0e1a 0xdc0298028806f 0xc40078015166e 0xc6008800b0b9a)))) (q (q (q (w 0x198a00ec01d0015 0x943698041042a 0xde00580730f0e 0x1b0459380250299) (w 0xc400e800b006e 0xcc02940258022 0x740128029000a 0x1c42358b5a803b)) (q (w 0x8b459b81e5075e 0x1c05a8233003e 0x44018801d029e 0x2a00ec00d0016) (w 0x24437d4025855e 0xa632586bd0dea 0x32c3d280170151 0x74160864b0d7a))) (q (q (w 0xb040764031800a 0x1b32019c005003a 0x2b9c4f486c506c6 0x191c3688629020a) (w 0x541c380bd0066 0x1400e82c11616 0x240078b370016 0x7601880050582)) (q (w 0x2d400580110051 0x173403780050582 0xdfc5ad4029803a 0x7c05a800b0022) (w 0x742e6806f075e 0x7601480050582 0x191a014cafb0c99 0x1c62018cac105c2))))) (q (q (q (q (w 0x2c0018b270602 0x3c59b8009002a 0xa4008801d0072 0xe400780150016) (w 0x3c00a8031003a 0xe00e80390016 0x2c0df83870171 0x2cdc00a80110006)) (q (w 0x2454e801d0072 0xce45b74029801e 0x2f417181951346 0x124010838701c6) (w 0xa4018c0050043 0x87432a40038006 0xcac141814c8053 0xa40d98007166e))) (q (q (w 0x14046814f0206 0x7401c8003003e 0x122407c40038016 0x7600780f0800f) (w 0x14a014cb430dd9 0x2bda019c01501b2 0x1104199842d0b46 0xcc417871902e2)) (q (w 0x364012800b0052 0x44004800f002a 0x942f7870c804b 0x3c00a800b01b2) (w 0x8ac0f18ace804b 0xd6c18980010bc2 0xa5c14a849307fa 0x35c36982ab008e)))) (q (q (q (w 0x1b045608b4301a6 0x1af436286d10fd6 0x54012867d0d8e 0x440058b5f001e) (w 0xbc00e80018012 0x24000800f002a 0x1cba000c0050582 0xf2c360401d80fe)) (q (w 0x9636586290d9a 0x8e005800f0045 0x2a5419c83551345 0x400280170046) (w 0xc2808ba68047 0xf9c31440298016 0x10433182eb0a02 0xc00580290da6))) (q (q (w 0x8c00780150042 0x141608001000a 0x5c04484ee8003 0x6c05a4017800a) (w 0x4400480170002 0x5e00082330de2 0x283c00487ed1551 0x2c00b81630022)) (q (w 0x5e00080b5003e 0x234c039896304a5 0x64c1e083e3011a 0x37c0158381070e) (w 0x2c2428089000e 0x3400b80b5029e 0x1400082330006 0x1e03686688003))))))))) (q (q (q (q (w 0xa9c4f98afb1645 0x2c5ee86a10162 0x3c00a800302fa 0xd2006c0010072) (w 0x3ec001800102fa 0x40a006c001001a 0x4001801782e6 0x2c0068ba68037)) (q (w 0x401c800f002a 0x8400986c48043 0xe4004800f002a 0x6c04e80010036) (w 0x10743c6400d801a 0x136c4548355004e 0x6545b7802d00f6 0x140718387017a))) (q (q (w 0x124001800102fa 0x13401f4013801a 0x3402480130016 0x240828bf48043) (w 0x540058011014e 0x401c800d001e 0x2dbc1e083a90026 0x2c00880a70042)) (q (w 0x4c0008039001a 0x260018001002e 0x2740a781030001 0x112004c0130012) (w 0x140068043011a 0x4e0028018801f 0x2f433f83e916dd 0x2c1c381110026)))) (q (q (q (w 0xe40028043002a 0x3c04e800d0092 0x4e00080090036 0x49c36987eb00b5) (w 0x1400080430072 0x3402180f0802f 0x6c00b8039000a 0x6c007809d0002)) (q (w 0x234009801d0012 0xe41a64009800a 0x140218031143e 0x400480030a02) (w 0x394012400d8016 0x242808043002a 0x401c8003000a 0x440188a1f001a))) (q (q (w 0xc00485010016 0x3e02e8636801b 0x49c31e89710c5d 0x242808043002a) (w 0x401c8003000a 0x54c00340138016 0x10c00a800b0026 0x59c01c801f000a)) (w 0x34008800f01ca 0x2400d80030a02 0x61400440058002 0x280010006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h15 h79 h88 h95 h97 h109 h111 h117 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1089 18),(R u109 Z2091 109),Z3639⟩,⟨Z345,(R Z1388 u95 95),(R u109 Z2356 109),Z3985⟩,⟨Z614,(R u63 Z1557 63),Z2680,Z4081⟩,⟨Z822,Z1882,(R u127 (R u123 Z3062 123) 127),Z822⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2160 98),Z3895⟩,⟨(R u1 Z421 1),Z1426,(R Z2456 u176 176),Z4018⟩,⟨(R u109 Z664 109),Z1644,(R u117 Z2782 117),Z4117⟩,⟨(R u82 Z907 82),Z1958,Z3183,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1247,Z2229,Z3918⟩,⟨Z497,(R Z1469 u157 157),(R Z2513 u53 53),Z4038⟩,⟨(R u15 Z729 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2883 u184 184),Z4148⟩,⟨Z962,Z2011,(R u63 Z3245 63),Z962⟩⟩,⟨⟨Z293,(R u82 Z1319 82),Z2267,Z3943⟩,⟨Z547,Z1509,Z2623,Z4058⟩,⟨(R u15 Z786 15),(R u34 Z1802 34),(R u123 Z2953 123),(R u15 Z786 15)⟩,⟨Z1025,Z2051,Z3328,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u109 Z2102 109),Z3771⟩,⟨Z353,Z1398,(R u109 Z2364 109),Z3994⟩,⟨Z618,(R u63 Z1566 63),Z2697,(R Z4101 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1893 109),(R (R Z3092 u59 59) u188 188),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1184,(R (R Z2191 u59 59) u171 171),Z3901⟩,⟨(R u65 Z440 65),Z1433,Z2472,Z4023⟩,⟨Z705,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u63 Z2811 63),Z4122⟩,⟨(R u82 Z914 82),(R Z1979 u167 167),(R Z3198 u190 190),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2242,Z3924⟩,⟨Z512,Z1478,(R u34 (R u18 Z2557 18) 34),Z4043⟩,⟨(R (R u15 Z748 15) u143 143),Z1777,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4152 u126 126)⟩,⟨(R u18 Z972 18),Z2020,(R u63 Z3266 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1332 82),(R u109 Z2307 109),Z3949⟩,⟨(R Z564 u79 79),Z1515,Z2630,Z4063⟩,⟨Z791,(R u98 Z1828 98),Z2969,Z791⟩,⟨(R Z1048 u53 53),Z2055,Z3495,(R Z1048 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1142,Z2117,Z3799⟩,⟨Z392,Z1403,(R u63 Z2388 63),Z4006⟩,⟨(R u15 Z630 15),(R u63 (R u15 Z1572 15) 63),(R u117 Z2745 117),Z4107⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R u123 Z3099 123),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z176,Z1191,Z2198,Z3907⟩,⟨(R u65 Z447 65),Z1439,(R (R Z2482 u111 111) u128 128),Z4028⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),(R u63 Z2824 63),Z4137⟩,⟨Z934,(R Z1984 u167 167),(R u63 Z3232 63),Z934⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2255,Z3931⟩,⟨(R u15 Z524 15),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z4048⟩,⟨(R u15 Z778 15),Z1781,Z2912,(R Z4157 u126 126)⟩,⟨(R u82 Z998 82),Z2040,(R u63 Z3270 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1366 u59 59) u155 155),(R (R u109 Z2324 109) u111 111),Z3955⟩,⟨Z595,Z1529,(R u123 Z2640 123),Z4070⟩,⟨Z814,(R u98 Z1838 98),(R u127 (R u123 Z3045 123) 127),Z814⟩,⟨(R u117 Z1058 117),Z2059,Z3524,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1154 u151 151),(R u98 Z2151 98),Z3824⟩,⟨(R Z404 u88 88),Z1413,(R u63 (R u15 Z2401 15) 63),Z4014⟩,⟨Z652,(R Z1628 u160 160),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4112⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R Z3123 u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z189 u66 66),Z1202,(R u123 Z2212 123),Z3914⟩,⟨Z455,Z1446,(R (R Z2486 u111 111) u128 128),(R Z4033 u126 126)⟩,⟨Z721,(R u98 Z1737 98),Z2862,Z4141⟩,⟨Z949,(R Z2006 u111 111),(R u63 Z3238 63),Z949⟩⟩,⟨⟨Z281,Z1285,Z2261,Z3937⟩,⟨(R u15 Z531 15),Z1502,(R (R Z2615 u59 59) u179 179),Z4053⟩,⟨(R u15 Z782 15),(R Z1794 u97 97),(R (R Z2938 u59 59) u185 185),Z4165⟩,⟨(R u82 Z1011 82),Z2044,(R u63 Z3274 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z332,Z1375,Z2329,(R Z3960 u126 126)⟩,⟨Z607,Z1540,Z2670,Z4076⟩,⟨Z818,Z1850,(R u127 (R u123 Z3055 123) 127),Z818⟩,⟨(R u117 Z1069 117),Z2063,Z3560,(R u117 Z1069 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),Z2094,Z3641⟩,⟨(R Z347 u79 79),Z1394,(R u109 Z2357 109),Z3986⟩,⟨Z615,(R u63 Z1560 63),Z2690,Z4091⟩,⟨Z823,(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3063 123) 127),Z823⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2161 98),Z3896⟩,⟨(R u1 Z423 1),Z1427,(R Z2458 u176 176),Z4019⟩,⟨(R Z665 u79 79),(R (R Z1653 u88 88) u95 95),(R u117 Z2783 117),Z4118⟩,⟨(R u82 Z909 82),Z1964,Z3184,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1248,Z2230,Z3921⟩,⟨Z498,(R Z1470 u157 157),(R u117 Z2525 117),Z4039⟩,⟨(R (R u15 Z745 15) u143 143),Z1746,(R Z2884 u184 184),Z4149⟩,⟨Z966,Z2013,(R u63 Z3246 63),Z966⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1325 82),Z2268,Z3944⟩,⟨Z548,Z1510,Z2624,Z4059⟩,⟨(R u15 Z787 15),(R u34 Z1813 34),(R Z2963 u125 125),(R u15 Z787 15)⟩,⟨Z1026,Z2052,Z3488,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1126 u88 88),(R u109 Z2103 109),Z3773⟩,⟨Z380,Z1399,Z2368,Z3995⟩,⟨(R u15 Z619 15),(R u63 Z1568 63),(R u117 Z2732 117),Z4103⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 Z1894 117),(R (R Z3093 u59 59) u188 188),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z139,Z1187,(R (R Z2193 u59 59) u171 171),Z3902⟩,⟨(R u65 Z441 65),Z1436,Z2474,Z4025⟩,⟨Z713,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u63 Z2814 63),(R Z4123 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1980 u167 167),(R Z3199 u190 190),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1267,Z2250,Z3925⟩,⟨(R u15 Z518 15),Z1481,(R u34 (R u18 Z2560 18) 34),Z4044⟩,⟨(R (R u15 Z749 15) u143 143),Z1778,(R (R Z2908 u88 88) u119 119),Z4154⟩,⟨(R u18 Z981 18),Z2021,(R u63 Z3267 63),(R u18 Z981 18)⟩⟩,⟨⟨(R u15 Z309 15),Z1341,(R u109 Z2311 109),Z3950⟩,⟨Z565,Z1516,(R u123 Z2634 123),(R Z4064 u126 126)⟩,⟨Z794,(R u98 Z1829 98),Z3007,Z794⟩,⟨Z1051,Z2056,Z3496,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1148,(R u34 Z2128 34),Z3800⟩,⟨(R Z400 u88 88),Z1404,(R u63 Z2390 63),Z4010⟩,⟨(R u15 Z632 15),(R u63 (R u15 Z1573 15) 63),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4108⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),(R u123 Z3105 123),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z184,Z1192,(R u123 Z2199 123),Z3909⟩,⟨(R u65 Z449 65),Z1440,(R Z2483 u111 111),Z4030⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),(R u63 Z2826 63),Z4138⟩,⟨Z935,Z1985,(R u63 Z3234 63),Z935⟩⟩,⟨⟨(R u65 Z239 65),Z1277,Z2256,Z3933⟩,⟨(R u15 Z525 15),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z4049 u126 126)⟩,⟨(R u15 Z779 15),Z1789,(R (R Z2933 u59 59) u185 185),Z4162⟩,⟨(R u82 Z999 82),Z2041,(R u63 Z3271 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1367 u59 59) u155 155),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3957⟩,⟨Z599,Z1532,(R Z2643 u119 119),Z4072⟩,⟨Z815,(R u98 Z1839 98),(R u127 (R u123 Z3049 123) 127),Z815⟩,⟨Z1063,Z2060,Z3546,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1155 u151 151),(R u98 Z2152 98),Z3854⟩,⟨(R Z405 u88 88),Z1421,(R u63 (R u15 Z2402 15) 63),(R Z4015 u126 126)⟩,⟨(R u109 Z653 109),(R Z1629 u160 160),Z2753,(R Z4113 u126 126)⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),(R u63 Z3125 63),(R u82 Z901 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1205,(R u123 Z2216 123),Z3915⟩,⟨Z459,Z1447,(R Z2487 u128 128),Z4034⟩,⟨Z722,(R u98 Z1739 98),Z2863,Z4142⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),(R u63 Z3239 63),Z950⟩⟩,⟨⟨Z282,Z1286,Z2262,Z3938⟩,⟨Z541,Z1503,(R (R Z2616 u59 59) u179 179),Z4054⟩,⟨(R u15 Z783 15),(R Z1795 u97 97),(R u123 Z2941 123),(R Z4166 u126 126)⟩,⟨(R u82 Z1012 82),Z2045,Z3317,(R u82 Z1012 82)⟩⟩,⟨⟨Z333,(R u123 Z1376 123),Z2341,Z3982⟩,⟨Z611,(R Z1548 u126 126),Z2673,Z4077⟩,⟨Z819,Z1852,(R u127 (R u123 Z3056 123) 127),Z819⟩,⟨Z1070,Z2064,Z3613,Z1070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),(R u109 Z2096 109),Z3706⟩,⟨(R Z348 u79 79),Z1395,(R u109 Z2359 109),Z3988⟩,⟨Z616,(R u63 Z1562 63),Z2691,Z4097⟩,⟨(R Z825 u79 79),(R u117 Z1888 117),(R u123 Z3068 123),(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2166,Z3899⟩,⟨(R u65 Z434 65),Z1428,(R Z2459 u176 176),Z4020⟩,⟨(R Z694 u142 142),(R (R (R Z1654 u88 88) u95 95) u128 128),(R u117 Z2789 117),Z4120⟩,⟨(R u82 Z910 82),Z1968,Z3185,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1260,Z2233,Z3922⟩,⟨(R Z506 u66 66),(R Z1471 u157 157),(R Z2538 u97 97),Z4041⟩,⟨(R (R u15 Z746 15) u143 143),Z1751,Z2897,Z4150⟩,⟨Z967,Z2016,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z967⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1328 82),Z2269,Z3945⟩,⟨Z554,Z1513,(R u123 Z2628 123),Z4061⟩,⟨Z789,(R u98 Z1826 98),Z2965,Z789⟩,⟨Z1037,Z2053,Z3489,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,(R u109 Z2109 109),Z3774⟩,⟨Z383,Z1400,Z2370,Z3996⟩,⟨(R u15 Z620 15),(R u63 (R u15 Z1569 15) 63),(R u117 Z2733 117),Z4105⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 (R u109 Z1898 109) 117),(R (R Z3094 u59 59) u188 188),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z172,Z1188,(R (R Z2195 u59 59) u171 171),Z3903⟩,⟨(R u65 Z443 65),Z1437,Z2476,Z4026⟩,⟨Z714,(R u34 (R u1 Z1663 1) 34),(R u63 Z2815 63),Z4134⟩,⟨Z917,(R Z1982 u167 167),(R Z3200 u190 190),Z917⟩⟩,⟨⟨(R u65 Z233 65),Z1268,Z2253,Z3928⟩,⟨(R u15 Z519 15),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z4046⟩,⟨(R (R u15 Z750 15) u143 143),Z1779,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4155⟩,⟨(R u18 Z983 18),Z2031,(R u63 Z3268 63),(R u18 Z983 18)⟩⟩,⟨⟨Z310,(R (R Z1363 u59 59) u155 155),(R u109 Z2320 109),Z3952⟩,⟨Z593,Z1527,(R u123 Z2635 123),Z4067⟩,⟨Z796,(R u98 Z1836 98),(R Z3016 u126 126),Z796⟩,⟨(R u117 Z1053 117),Z2057,Z3505,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1150 u151 151),(R u98 Z2145 98),Z3813⟩,⟨Z401,Z1407,(R u63 (R u15 Z2392 15) 63),Z4011⟩,⟨Z650,Z1606,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4110⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R u123 Z3106 123),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z185,Z1196,(R u123 Z2204 123),Z3911⟩,⟨(R u65 Z450 65),Z1442,(R (R Z2484 u111 111) u128 128),Z4031⟩,⟨Z719,(R u98 Z1735 98),(R Z2829 u53 53),Z4139⟩,⟨Z940,Z1988,(R u63 Z3235 63),Z940⟩⟩,⟨⟨Z244,Z1280,Z2258,Z3934⟩,⟨(R u15 Z529 15),Z1500,Z2594,Z4050⟩,⟨(R u15 Z780 15),Z1790,(R (R Z2934 u59 59) u185 185),Z4163⟩,⟨(R u82 Z1000 82),Z2042,(R u63 Z3272 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z329,Z1369,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3958⟩,⟨Z601,Z1534,Z2647,Z4073⟩,⟨Z816,(R u98 Z1840 98),(R u127 (R u123 Z3050 123) 127),Z816⟩,⟨(R u117 Z1064 117),Z2061,Z3553,(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1167,(R u98 Z2154 98),Z3866⟩,⟨(R u1 Z417 1),Z1423,Z2435,(R Z4016 u126 126)⟩,⟨(R u109 Z654 109),(R Z1630 u160 160),(R Z2776 u53 53),Z4115⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),(R u63 Z3128 63),(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1235,(R Z2218 u111 111),Z3916⟩,⟨Z486,Z1457,Z2488,Z4035⟩,⟨Z723,(R u98 Z1740 98),Z2869,Z4146⟩,⟨Z960,(R (R Z2009 u111 111) u119 119),(R u63 Z3240 63),Z960⟩⟩,⟨⟨Z287,Z1288,Z2265,(R Z3939 u126 126)⟩,⟨Z542,Z1504,(R (R Z2619 u59 59) u179 179),Z4056⟩,⟨(R u15 Z784 15),(R Z1796 u97 97),(R u123 Z2942 123),(R Z4167 u126 126)⟩,⟨(R Z1021 u88 88),Z2046,Z3325,(R Z1021 u88 88)⟩⟩,⟨⟨Z336,Z1381,Z2343,Z3983⟩,⟨Z612,(R Z1551 u126 126),Z2678,(R Z4078 u126 126)⟩,⟨Z820,(R u109 Z1880 109),(R u127 (R u123 Z3057 123) 127),Z820⟩,⟨(R u18 Z1077 18),Z2067,Z3633,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1119 82),(R u109 Z2097 109),Z3756⟩,⟨(R Z352 u79 79),Z1397,(R u109 Z2362 109),Z3993⟩,⟨Z617,(R u63 (R u15 Z1563 15) 63),Z2692,Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 (R u109 Z1892 109) 117),Z3071,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1181 u95 95) u119 119),Z2170,Z3900⟩,⟨(R u65 Z437 65),Z1432,(R Z2460 u176 176),Z4022⟩,⟨Z703,(R (R Z1655 u95 95) u128 128),(R Z2805 u126 126),Z4121⟩,⟨(R u82 Z912 82),Z1977,Z3187,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1262,Z2240,Z3923⟩,⟨(R Z510 u66 66),(R Z1473 u157 157),(R u34 (R u18 Z2551 18) 34),Z4042⟩,⟨(R (R u15 Z747 15) u143 143),Z1763,(R (R Z2906 u119 119) u128 128),(R Z4151 u126 126)⟩,⟨(R u18 Z971 18),Z2019,(R u63 Z3265 63),(R u18 Z971 18)⟩⟩,⟨⟨Z300,(R u82 Z1331 82),Z2273,Z3946⟩,⟨(R Z559 u79 79),Z1514,(R u123 Z2629 123),Z4062⟩,⟨Z790,(R u98 Z1827 98),Z2966,Z790⟩,⟨(R Z1046 u53 53),Z2054,Z3491,(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1139,(R Z2114 u97 97),Z3794⟩,⟨Z388,Z1401,(R Z2381 u126 126),Z4000⟩,⟨(R u15 Z621 15),(R u63 Z1571 63),(R u117 Z2736 117),Z4106⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),(R (R Z3096 u59 59) u188 188),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z175,Z1190,(R (R Z2196 u59 59) u171 171),Z3906⟩,⟨(R u65 Z446 65),Z1438,Z2479,Z4027⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R u63 Z2823 63),Z4135⟩,⟨Z922,(R Z1983 u167 167),(R Z3201 u190 190),Z922⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2254,Z3929⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z4047⟩,⟨Z777,Z1780,(R (R (R Z2910 u88 88) u119 119) u128 128),Z4156⟩,⟨(R u18 Z985 18),Z2039,(R u63 Z3269 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1364 u59 59) u155 155),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3954⟩,⟨Z594,Z1528,Z2636,Z4068⟩,⟨Z797,(R u98 Z1837 98),(R Z3017 u126 126),Z797⟩,⟨Z1057,Z2058,Z3521,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1153 u151 151),(R u98 Z2148 98),Z3823⟩,⟨(R Z403 u88 88),Z1412,(R u63 Z2399 63),Z4012⟩,⟨(R u109 Z651 109),Z1617,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4111⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),(R u123 Z3107 123),(R u18 Z890 18)⟩⟩,⟨⟨Z186,Z1199,(R u123 Z2210 123),Z3912⟩,⟨(R u65 Z452 65),Z1444,(R (R Z2485 u111 111) u128 128),Z4032⟩,⟨Z720,(R u98 Z1736 98),Z2859,(R Z4140 u126 126)⟩,⟨Z948,(R (R Z2005 u111 111) u119 119),(R u63 Z3236 63),Z948⟩⟩,⟨⟨Z275,Z1283,Z2259,Z3936⟩,⟨(R u15 Z530 15),Z1501,Z2613,Z4051⟩,⟨(R u15 Z781 15),Z1791,(R (R Z2935 u59 59) u185 185),(R Z4164 u126 126)⟩,⟨(R u82 Z1010 82),Z2043,(R u63 Z3273 63),(R u82 Z1010 82)⟩⟩,⟨⟨Z330,(R u123 Z1371 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3959⟩,⟨Z605,Z1538,Z2652,Z4075⟩,⟨Z817,(R u98 Z1841 98),(R u127 (R u123 Z3051 123) 127),Z817⟩,⟨(R u117 Z1065 117),Z2062,Z3559,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1176 u88 88) u95 95),(R u98 Z2158 98),Z3868⟩,⟨(R u1 Z420 1),Z1425,Z2448,Z4017⟩,⟨(R u109 Z663 109),(R Z1631 u160 160),(R Z2778 u53 53),Z4116⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),(R u63 Z3137 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1236,Z2223,(R Z3917 u126 126)⟩,⟨Z489,Z1466,(R Z2511 u53 53),Z4036⟩,⟨(R u15 Z726 15),(R u98 Z1742 98),(R Z2880 u184 184),Z4147⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),(R u63 Z3244 63),Z961⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2266,Z3942⟩,⟨Z546,Z1507,(R (R Z2620 u59 59) u179 179),Z4057⟩,⟨(R u15 Z785 15),Z1799,(R u123 Z2952 123),(R u15 Z785 15)⟩,⟨Z1023,Z2047,Z3327,Z1023⟩⟩,⟨⟨Z342,(R u123 Z1387 123),Z2345,Z3984⟩,⟨Z613,(R Z1552 u126 126),Z2679,Z4079⟩,⟨Z821,(R u117 Z1881 117),(R u127 (R u123 Z3061 123) 127),Z821⟩,⟨(R u18 Z1083 18),(R Z2089 u45 45),Z3635,(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
