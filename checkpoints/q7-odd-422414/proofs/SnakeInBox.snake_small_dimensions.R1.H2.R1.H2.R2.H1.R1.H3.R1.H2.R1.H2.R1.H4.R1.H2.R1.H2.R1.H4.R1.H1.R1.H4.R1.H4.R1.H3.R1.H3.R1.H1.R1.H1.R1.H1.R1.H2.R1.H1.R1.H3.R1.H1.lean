import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 1138823) (lf 576496490189815840) (lf 7986896951) (lf 1138823)) (node (lf 47832447000599) (lf 13893165199) (lf 133050571571216) (lf 47832447000599)) (node (lf 1008911880453062800) (lf 136904298930377) (lf 136352327729216) (lf 1008911880453062800)) (node (lf 102816619585683) (lf 1925227) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 110511187370119) (lf 113812943986823) (lf 8255332459) (lf 110511187370119)) (node (lf 101715094446217) (lf 132506252353737) (lf 123155772080156) (lf 101715094446217)) (node (lf 11745452171) (lf 15101305037) (lf 133055940280416) (lf 11745452171)) (node (lf 101167352135830) (lf 15906726093) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 43433863553039) (lf 14027399305) (lf 1007727) (lf 43433863553039)) (node (lf 102264984453258) (lf 16443449557) (lf 2031736) (lf 102264984453258)) (node (lf 1548429) (lf 15101304993) (lf 1548429) (lf 1548429)) (node (lf 136901614297241) (lf 7449731119) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 7674638256168252850312) (lf 15906480331) (lf 3342697) (lf 7674638256168252850312)) (node (lf 53330676293661) (lf 66526963769431) (lf 133053121708086) (lf 53330676293661)) (node (lf 62125695688721) (lf 128108608413863) (lf 62125695688721) (lf 62125695688721)) (node (lf 35738222026781) (lf 134156727894226) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 4764917767) (lf 106115490054304) (lf 2039929) (lf 4764917767)) (node (lf 118209782161559) (lf 53331750412305) (lf 100065759117336) (lf 118209782161559)) (node (lf 56628003282983) (lf 8265118743802991411352) (lf 131955220676686) (lf 56628003282983)) (node (lf 102266796662930) (lf 4501501008774590709802) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 10403029131) (lf 127008023044231) (lf 8255266875) (lf 10403029131)) (node (lf 7969714099905612644488) (lf 8265082710607389065360) (lf 136349911810076) (lf 7969714099905612644488)) (node (lf 15771984011) (lf 1008927826794610844) (lf 133056342933606) (lf 15771984011)) (node (lf 35737953558581) (lf 1974509) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 113809185431687) (lf 8560262142083443769480) (lf 8658034785) (lf 113809185431687)) (node (lf 121508719763613) (lf 9003002018649834406036) (lf 126455514972206) (lf 121508719763613)) (node (lf 1433647) (lf 133606435250403) (lf 1433647) (lf 1433647)) (node (lf 136351858475160) (lf 132506990739664) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 12013707411) (lf 14832738445) (lf 83572547584016) (lf 12013707411)) (node (lf 53330676293649) (lf 53332287234073) (lf 123157785346106) (lf 53330676293649)) (node (lf 11879702673) (lf 127558852591782) (lf 11879702673) (lf 11879702673)) (node (lf 12953559227) (lf 2007157) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 13355786375) (lf 1679561) (lf 4722911483302723125304) (lf 13355786375)) (node (lf 963853893275631750) (lf 114912858316945) (lf 123155503644696) (lf 963853893275631750)) (node (lf 127005338427527) (lf 67076383981594) (lf 126458199326806) (lf 127005338427527)) (node (lf 531455546046693414) (lf 129758144512202) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 13624270987) (lf 1035945575865442438) (lf 16443482301) (lf 13624270987)) (node (lf 7969822190145161560200) (lf 133604958691475) (lf 1572928) (lf 7969822190145161560200)) (node (lf 129205167022219) (lf 15034138830) (lf 136355146301546) (lf 129205167022219)) (node (lf 66524279136281) (lf 7584211047) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 927820697673220230) (lf 113813212455051) (lf 8657838145) (lf 927820697673220230)) (node (lf 8117414155484147122316) (lf 531473140380385302) (lf 102266795671606) (lf 8117414155484147122316)) (node (lf 96768768688294) (lf 1892455) (lf 96768768688294) (lf 96768768688294)) (node (lf 549472143847800858) (lf 1085497268139327664) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 14161240211) (lf 495439944778072078) (lf 100065222246416) (lf 14161240211)) (node (lf 106113677893777) (lf 123709622509769) (lf 133053390143546) (lf 106113677893777)) (node (lf 132503030849681) (lf 13282196226605859799080) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953559197) (lf 16712114389) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 13355901063) (lf 1630279) (lf 136905574121688) (lf 13355901063)) (node (lf 1253401) (lf 132505178595473) (lf 136349643374616) (lf 1253401)) (node (lf 126456052375686) (lf 6510321749) (lf 136353804124246) (lf 126456052375686)) (node (lf 101717107957927) (lf 1941613) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 86321394720907) (lf 14564270279) (lf 15839494332) (lf 86321394720907)) (node (lf 102814874558603) (lf 14832804051) (lf 1884262) (lf 102814874558603)) (node (lf 1941675) (lf 576514084792041504) (lf 1941675) (lf 1941675)) (node (lf 66524816023593) (lf 7449960527) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 6493974569610265067656) (lf 1679437) (lf 3277117) (lf 6493974569610265067656)) (node (lf 35736342732825) (lf 14430134471) (lf 123157516910646) (lf 35736342732825)) (node (lf 1450033) (lf 4353927054535982366758) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 4501537041969656250418) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 117108525703317) (lf 114912858300559) (lf 123154966773776) (lf 117108525703317)) (node (lf 123708011454617) (lf 136903762043033) (lf 126456722931776) (lf 123708011454617)) (node (lf 132504104607889) (lf 136905372803273) (lf 132504104607889) (lf 132504104607889)) (node (lf 1581121) (lf 8121147479) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1204359) (lf 106115557171377) (lf 7986798679) (lf 1204359)) (node (lf 100615582834835) (lf 936862535504150670) (lf 136349106503696) (lf 100615582834835)) (node (lf 1008911880453030032) (lf 123709622395033) (lf 123159127523406) (lf 1008911880453030032)) (node (lf 133603213631667) (lf 4501501009324950700106) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 110511187435657) (lf 127008023060679) (lf 1007731) (lf 110511187435657)) (node (lf 101715631349897) (lf 123709085524113) (lf 126454307012636) (lf 101715631349897)) (node (lf 15772016811) (lf 15101304989) (lf 136354475212896) (lf 15772016811)) (node (lf 101167352037526) (lf 1941739) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 96216999387275) (lf 15638143177) (lf 974959) (lf 96216999387275)) (node (lf 1286173) (lf 16443482325) (lf 105564793733166) (lf 1286173)) (node (lf 1941693) (lf 1013430876934635680) (lf 1941693) (lf 1941693)) (node (lf 136902151184537) (lf 1974385) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 7674638256168252833928) (lf 13758980237) (lf 3342701) (lf 7674638256168252833928)) (node (lf 35736342700049) (lf 53332287348761) (lf 136351656640566) (lf 35736342700049)) (node (lf 35737416572945) (lf 127008828350631) (lf 35737416572945) (lf 35737416572945)) (node (lf 1423171021246464028) (lf 134156727894194) (lf 1423171021246464028) (lf 1423171021246464028)))) (node (node (node (lf 9597689991) (lf 106115489988768) (lf 4722911483303528562776) (lf 9597689991)) (node (lf 118209782145171) (lf 62127843434513) (lf 105563317338136) (lf 118209782145171)) (node (lf 56628540203047) (lf 9150593986187708924056) (lf 133054732320846) (lf 56628540203047)) (node (lf 133053122240658) (lf 130307900334283) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 13624254603) (lf 963883583378350214) (lf 1007675) (lf 13624254603)) (node (lf 7969822190145161576596) (lf 1728595) (lf 1425454) (lf 7969822190145161576596)) (node (lf 102816082649227) (lf 1843415) (lf 136354877866086) (lf 102816082649227)) (node (lf 35737953558569) (lf 16175177933) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 113811198713999) (lf 1663051) (lf 8658034753) (lf 113811198713999)) (node (lf 6936696433977169445004) (lf 47834326425623) (lf 128654538260526) (lf 6936696433977169445004)) (node (lf 495422350444281894) (lf 15705358563) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 136352328261784) (lf 132506990739632) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 10403111059) (lf 8707854109071898132620) (lf 85771570872336) (lf 10403111059)) (node (lf 88521223381137) (lf 66526963769369) (lf 126456320278586) (lf 88521223381137)) (node (lf 16174686383) (lf 127008761233574) (lf 16174686383) (lf 16174686383)) (node (lf 12685107357) (lf 16712114419) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 10134610055) (lf 1745097) (lf 136905641238745) (lf 10134610055)) (node (lf 963870386017198226) (lf 132505178595529) (lf 126454038577176) (lf 963870386017198226)) (node (lf 127005875298439) (lf 67076383916058) (lf 128657222615126) (lf 127005875298439)) (node (lf 531455546046693398) (lf 129758144512170) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 11476885643) (lf 5436416071) (lf 16376496348) (lf 11476885643)) (node (lf 1269787) (lf 133605092909203) (lf 1687630) (lf 1269787)) (node (lf 1450155) (lf 1843297) (lf 133057014022256) (lf 1450155)) (node (lf 35737953542169) (lf 7584211023) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 927837190347636870) (lf 129206509461643) (lf 3350935) (lf 927837190347636870)) (node (lf 8117414157133615890572) (lf 531472590289027094) (lf 105565330604086) (lf 8117414157133615890572)) (node (lf 96768768688270) (lf 61029808136231) (lf 96768768688270) (lf 96768768688270)) (node (lf 103916399648923) (lf 1990771) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 14161436819) (lf 495439944778039310) (lf 105562780467216) (lf 14161436819)) (node (lf 123708011454621) (lf 136904298930391) (lf 136351925076026) (lf 123708011454621)) (node (lf 12953460881) (lf 136905372803303) (lf 12953460881) (lf 12953460881)) (node (lf 1581245) (lf 136355885498580) (lf 1581245) (lf 1581245)))) (node (node (node (lf 13356032135) (lf 56630687948871) (lf 136905574121656) (lf 13356032135)) (node (lf 48932092846089) (lf 132506252353741) (lf 1277980) (lf 48932092846089)) (node (lf 1400875) (lf 6510321741) (lf 126458870415456) (lf 1400875)) (node (lf 101717107957911) (lf 200118633341004) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 10537279629) (lf 15638012103) (lf 134156258083004) (lf 10537279629)) (node (lf 85772310036618) (lf 16443416787) (lf 1917034) (lf 85772310036618)) (node (lf 1548465) (lf 576514084523606048) (lf 1548465) (lf 1548465)) (node (lf 66524816023577) (lf 7449960495) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 7674566190327676371080) (lf 7315497035) (lf 3178821) (lf 7674566190327676371080)) (node (lf 53328528777241) (lf 14430134423) (lf 126456051843126) (lf 53328528777241)) (node (lf 35737416622121) (lf 4353927053985891008550) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366643761306) (lf 134706483716307) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 116558434312338) (lf 14027448519) (lf 126453501706256) (lf 116558434312338)) (node (lf 123708011454609) (lf 136904298930389) (lf 128655746220096) (lf 123708011454609)) (node (lf 1080969475564880016) (lf 131957033582792) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 576496490458316848) (lf 8121147447) (lf 576496490458316848) (lf 576496490458316848))))) (node (node (node (node (lf 1204363) (lf 106115288670369) (lf 7986798647) (lf 1204363)) (node (lf 118207768879251) (lf 1712209) (lf 1245208) (lf 118207768879251)) (node (lf 19596214312) (lf 136904298930329) (lf 126457662455886) (lf 19596214312)) (node (lf 133602945163411) (lf 4501501009324950700074) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 109960827576454) (lf 127008023109831) (lf 8255332411) (lf 109960827576454)) (node (lf 119309428072601) (lf 132505178546321) (lf 131951865233436) (lf 119309428072601)) (node (lf 12550758539) (lf 14832803997) (lf 128658296356966) (lf 12550758539)) (node (lf 100617260679318) (lf 15906726093) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 113809185431691) (lf 14564270217) (lf 70376932425838) (lf 113809185431691)) (node (lf 121506840682651) (lf 14832803989) (lf 113261375242286) (lf 121506840682651)) (node (lf 1941645) (lf 1859683) (lf 1941645) (lf 1941645)) (node (lf 105565532897432) (lf 62129856716849) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 10134659219) (lf 14832771277) (lf 3285391) (lf 10134659219)) (node (lf 53328528744465) (lf 66526426882073) (lf 105565599039546) (lf 53328528744465)) (node (lf 62126769446929) (lf 127558852821190) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953559227) (lf 134156727763122) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 10134560903) (lf 106115221553312) (lf 4722911483303528562744) (lf 10134560903)) (node (lf 118209782145159) (lf 62128917192721) (lf 113259898847256) (lf 118209782145159)) (node (lf 100617059360903) (lf 8255152203) (lf 136353267253326) (lf 100617059360903)) (node (lf 133053390676114) (lf 130307900137643) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 10403045515) (lf 1035941177416278150) (lf 16443613405) (lf 10403045515)) (node (lf 7969822186296669536392) (lf 7718232147) (lf 1490998) (lf 7969822186296669536392)) (node (lf 129205167055019) (lf 1843407) (lf 131957099724906) (lf 129205167055019)) (node (lf 35737953558553) (lf 1941709) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 113811198697611) (lf 7181295691) (lf 8657969249) (lf 113811198697611)) (node (lf 8117414157133615939732) (lf 531473140380483654) (lf 131953073193006) (lf 8117414157133615939732)) (node (lf 495422350444281870) (lf 16242229475) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 1531963) (lf 132506990543024) (lf 1531963) (lf 1531963))) (node (node (lf 12013723795) (lf 1695823) (lf 1179664) (lf 12013723795)) (node (lf 106113677893785) (lf 136903762043093) (lf 128655343566906) (lf 106113677893785)) (node (lf 106114751783057) (lf 1908841) (lf 106114751783057) (lf 106114751783057)) (node (lf 1548475) (lf 136905641320661) (lf 1548475) (lf 1548475)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 136905641238713) (lf 11208351879)) (node (lf 963870386017198214) (lf 114912858284177) (lf 128653061865496) (lf 963870386017198214)) (node (lf 100067236438150) (lf 67075712827418) (lf 131955757547606) (lf 100067236438150)) (node (lf 531455546046595094) (lf 129758144315562) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 13624369291) (lf 7047028807) (lf 16376496316) (lf 13624369291)) (node (lf 3959660571) (lf 117661972979858) (lf 1753174) (lf 3959660571)) (node (lf 1548459) (lf 576514084792107088) (lf 136355548954736) (lf 1548459)) (node (lf 66524816023605) (lf 7584210991) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 2951695242168969052168) (lf 113263389532298) (lf 3260709) (lf 2951695242168969052168)) (node (lf 1318945) (lf 14564384979) (lf 113261912113206) (lf 1318945)) (node (lf 96768768655502) (lf 4353927054535982596166) (lf 96768768655502) (lf 96768768655502)) (node (lf 102816351084699) (lf 4501537042520553046066) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7748434236364146507923) (lf 495439394686681102) (lf 113259361976336) (lf 7748434236364146507923)) (node (lf 106113677861009) (lf 136903762043081) (lf 113262583201856) (lf 106113677861009)) (node (lf 16174817457) (lf 132506789404873) (lf 16174817457) (lf 16174817457)) (node (lf 12953559197) (lf 8121147507) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 7305658333200028598407) (lf 12027736546106405347334) (lf 136905573990584) (lf 7305658333200028598407)) (node (lf 101715631349911) (lf 123709085556881) (lf 105563585773596) (lf 101715631349911)) (node (lf 58827831894059) (lf 6510321693) (lf 128657893703776) (lf 58827831894059)) (node (lf 100617327796375) (lf 16175177963) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13758603405) (lf 14564335817) (lf 1056879) (lf 13758603405)) (node (lf 102265051635858) (lf 14295916693) (lf 1966192) (lf 102265051635858)) (node (lf 1450125) (lf 15101305049) (lf 1450125) (lf 1450125)) (node (lf 106115288719513) (lf 7449927759) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 7674638247921714299016) (lf 14027432139) (lf 3342661) (lf 7674638247921714299016)) (node (lf 35736342732817) (lf 972895731106496662) (lf 128655075131446) (lf 35736342732817)) (node (lf 35737416622097) (lf 128108608643271) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816283967642) (lf 134706483716275) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 116558702747794) (lf 14027448463) (lf 128652524994576) (lf 116558702747794)) (node (lf 1008894837687255184) (lf 123709622493337) (lf 131954281152576) (lf 1008894837687255184)) (node (lf 1466419) (lf 136355080093896) (lf 1466419) (lf 1466419)) (node (lf 576496490458316832) (lf 7986896999) (lf 576496490458316832) (lf 576496490458316832))))) (node (node (node (node (lf 9799024774) (lf 106115490054320) (lf 7986667575) (lf 9799024774)) (node (lf 100615582834823) (lf 62128917192783) (lf 95667712540696) (lf 100615582834823)) (node (lf 1368103) (lf 136903761928345) (lf 128656685744206) (lf 1368103)) (node (lf 133603213598867) (lf 4501501009324950503466) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 109961364447366) (lf 127007486173319) (lf 1007723) (lf 109961364447366)) (node (lf 6789122479188201341064) (lf 132506252353681) (lf 133051376877596) (lf 6789122479188201341064)) (node (lf 15772115115) (lf 14832738461) (lf 131956831289446) (lf 15772115115)) (node (lf 1515577) (lf 16175177933) (lf 1515577) (lf 1515577))) (node (node (lf 96216999387271) (lf 15638012041) (lf 8658034801) (lf 96216999387271)) (node (lf 121506572230805) (lf 16443416725) (lf 123156980039726) (lf 121506572230805)) (node (lf 1062952877965000844) (lf 63229100089443) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 136352328261814) (lf 132507057856721) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 10403094675) (lf 15906611405) (lf 3187075) (lf 10403094675)) (node (lf 53330676293657) (lf 53332287332377) (lf 113262180548666) (lf 53330676293657)) (node (lf 12953460911) (lf 127558852821158) (lf 12953460911) (lf 12953460911)) (node (lf 106115557187741) (lf 133605831098546) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 11208302727) (lf 178126521466952) (lf 4722911483303528431672) (lf 11208302727)) (node (lf 819738705199775878) (lf 132505178595533) (lf 117657945423896) (lf 819738705199775878)) (node (lf 127005875364007) (lf 67076383981642) (lf 123159664394326) (lf 127005875364007)) (node (lf 1499191) (lf 129207851638955) (lf 1499191) (lf 1499191))) (node (node (lf 11476787339) (lf 1035945575462789254) (lf 16443613373) (lf 11476787339)) (node (lf 7969822190145161576584) (lf 133605092925651) (lf 1523770) (lf 7969822190145161576584)) (node (lf 129204361715851) (lf 1761487) (lf 133056611369066) (lf 129204361715851)) (node (lf 66524816023607) (lf 7584211051) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 113811198697607) (lf 129206509478091) (lf 8657969217) (lf 113811198697607)) (node (lf 8117414157133615939724) (lf 531473140380483606) (lf 136351119769646) (lf 8117414157133615939724)) (node (lf 495422350444249102) (lf 16242262243) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 549472143847866394) (lf 132506722107568) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 12013756563) (lf 495439944778072134) (lf 95667175669776) (lf 12013756563)) (node (lf 123705863938201) (lf 119311441764505) (lf 131953878499386) (lf 123705863938201)) (node (lf 132504104607919) (lf 66528037642343) (lf 132504104607919) (lf 132504104607919)) (node (lf 12685107357) (lf 16443662549) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 11208417415) (lf 14228750536) (lf 136904835801273) (lf 11208417415)) (node (lf 963870385950048390) (lf 132506252353743) (lf 131951596797976) (lf 963870385950048390)) (node (lf 126455515504774) (lf 1810525) (lf 133055269191766) (lf 126455515504774)) (node (lf 531454995955236886) (lf 129207784521898) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 13624500363) (lf 14027399367) (lf 16376365244) (lf 13624500363)) (node (lf 102814874558611) (lf 133055135768722) (lf 1835104) (lf 102814874558611)) (node (lf 1400973) (lf 576514084792107040) (lf 136355683172466) (lf 1400973)) (node (lf 35737953443865) (lf 7449960551) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 114908697059465) (lf 128656552321162) (lf 3326245) (lf 114908697059465)) (node (lf 18143888220177) (lf 14564384919) (lf 117659958689846) (lf 18143888220177)) (node (lf 96218677297294) (lf 4353927054535982596134) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826858) (lf 4501537042520552914994) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 86321931657363) (lf 14027448523) (lf 117657408552976) (lf 86321931657363)) (node (lf 123705863905425) (lf 119311441666201) (lf 123158187999296) (lf 123705863905425)) (node (lf 16174686353) (lf 136904835915977) (lf 16174686353) (lf 16174686353)) (node (lf 1548445) (lf 8121147495) (lf 1548445) (lf 1548445)))) (node (node (node (lf 84122371432583) (lf 127007486189767) (lf 136904768684216) (lf 84122371432583)) (node (lf 101715631349909) (lf 132505178579089) (lf 113260167282716) (lf 101715631349909)) (node (lf 12550791339) (lf 15101305045) (lf 131956428636256) (lf 12550791339)) (node (lf 101167352135846) (lf 16175177963) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1171471) (lf 15638077641) (lf 1007735) (lf 1171471)) (node (lf 102265051635850) (lf 14832836821) (lf 1982578) (lf 102265051635850)) (node (lf 1941681) (lf 15101305041) (lf 1941681) (lf 1941681)) (node (lf 136902151184567) (lf 7449927727) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7674638256168252850316) (lf 14832738507) (lf 3162439) (lf 7674638256168252850316)) (node (lf 53328528777233) (lf 1777753) (lf 131953610063926) (lf 53328528777233)) (node (lf 62126769446959) (lf 128108608643239) (lf 62126769446959) (lf 62126769446959)) (node (lf 1548349) (lf 134706483585203) (lf 1548349) (lf 1548349))) (node (node (lf 1237015) (lf 13893197967) (lf 131951059927056) (lf 1237015)) (node (lf 1008911880453062808) (lf 136903762026649) (lf 133053792796736) (lf 1008911880453062808)) (node (lf 63225878470707) (lf 136355549880520) (lf 63225878470707) (lf 63225878470707)) (node (lf 576496490458251296) (lf 7986896983) (lf 576496490458251296) (lf 576496490458251296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5960b081650985 0x594237815f08e5 0xec41d9850482cb 0x14e611e821688df) (w 0x14ee29383b50991 0x14ec1d883bf0999 0x14f60ae82008a77 0x14d428f82eb092d)) (q (w 0x15061a483648a7f 0x111217bc2f7042d 0xec422245438856 0x6bc0c8454587ee) (w 0x152608383568a8f 0xa561488295042d 0x52a2a5c12d02ad 0x46c0a5454d8216))) (q (q (w 0x15460af82008a9f 0x14422a9c2e1081d 0x149a2aac3f707f2 0x14622abc3af076e) (w 0x15662aa852b0806 0x156e1fc840709c5 0x156c28c83fb09ad 0xfdc1fd84da89af)) (q (w 0x138c202852a8abb 0x4740a6455d8aba 0x15860c380068abf 0x158e11d836106f9) (w 0x159600d8223022d 0xe522b3c36f06b1 0x15ae0a985698062 0x15b609a81390869)))) (q (q (q (w 0x107a2b7c39d0791 0xfac1f2457185f2 0x15d61ce83908ae7 0x15de0fa81ef09c9) (w 0x12c22bcc1f50961 0x3b42bdc4b708a2 0xc7c10b457d81de 0x4fc105457f8642)) (q (w 0xbda2c0c1f30872 0x43c0a842f785de 0x2fc00280bc8b07 0x14341fd84d4817b) (w 0x12b420384b4817f 0x48609081528b0b 0x7cc2c3c1670415 0x162e08781a48b13))) (q (q (w 0x136427b81af0a45 0x116e22d820e8b1b 0x13022c7c1f30415 0x13022c8c4b507f2) (w 0x12ca2c9c4ad07f6 0x115a2cac4bd0766 0x55a229c10508a6 0x55a22bc12b009a)) (q (w 0xfac20e4597805a 0x81c09981d68b33 0x7a40ec459b83ca 0x76401981d68b3b) (w 0x16861d383c88b3f 0x168e26983fb0a01 0xe4a2d2c3eb07c5 0x112c26045a78692))))) (q (q (q (q (w 0xc422d5c4b10b53 0xfac20c45ad855a 0x12dc22484c08b5f 0x111c22685228b63) (w 0x13dc22485008b67 0x114422585228b6b 0x5d410545b58b6a 0x8322dcc1f30b6f)) (q (w 0x16f610485bb8276 0x17060de85bf81f2 0x170e213842b09d9 0x171625e83af0975) (w 0x55a2e3c10f06d1 0xef425945c9821e 0xee425d45cb8972 0x78425145cd8966))) (q (q (w 0x115c00344a389d6 0xf0427a4457895e 0x4e40a844c38986 0x76a2e7c3cd09d7) (w 0x1f22cbc12b0b2e 0x174603382c5018e 0x174e25f83470975 0x3422eac3470a39)) (q (w 0xdf22ebc32703ee 0x17661e683cb047e 0x176e1db83b10a59 0x177620183fd0a2d) (w 0x16cc28f84490a69 0x20c0c081a08b67 0x8f412183ce8bbf 0x14b41dd84cc8bc3)))) (q (q (q (w 0xed41d784ca8bc7 0xeec28e45e38bc6 0x50c1ca45e5898e 0xb9420745e7826a) (w 0x17ae0bf81ce8bd3 0x17b608d817d03ad 0x922f7c17d07a9 0x6bc27d45f1848a)) (q (w 0x6c40ca45f38a62 0x17de0ac81fe8beb 0x6522fcc1df03f9 0x56410045fb820e) (w 0x6b40d784988bfb 0x17fe0d8840e835b 0xaa2300c293042d 0x180e1e583cd047e))) (q (q (w 0x802302c10b029d 0xe741c94607835e 0x182e08581908c13 0xca2306c1e103f9) (w 0x5fc0c8460f8586 0x184e1ce84328c23 0x10da30ac1af0961 0x186618b861787d2)) (q (w 0x186e09a813b02a5 0x64230ec3750791 0xb0c21c461f82fa 0x188e0f484368c43) (w 0x1896266815d08fd 0x1892313c14902be 0x6c4280462582ca 0x18ae15f82168c53)))))) (q (q (q (q (q (w 0x85a1bec37d0791 0xae410b462d8602 0x18c608583568c5f 0x103a319c37b0831) (w 0x724104463587d2 0x18e615082168c6f 0x77231dc1830349 0x7940ed463d8306)) (q (w 0xb0616084328c7f 0xf82320c28d0675 0x7840ff46438586 0x191e17183368c8b) (w 0x16b2324c18307cd 0x8dc1b4464b8856 0xd241f0464d847e 0x19460a184328c9f))) (q (q (w 0x1112329c3df07e5 0xa1c1384655889e 0x3b410446578766 0xc0c17e82168cb3) (w 0xbee17d862c85fb 0xe22181c29b0c71 0xbac208462d849a 0x2c013463986de)) (q (w 0x111232dc06300be 0xfdc222465d8782 0x19860c183e28cbf 0xb42331c3a30725) (w 0xc7419b46658102 0x19a61f783e08ccf 0xcda335c2eb066d 0x86c168466d862e)))) (q (q (q (w 0x19be2f381d685a3 0x83a338c1e70cb1 0x7d432c420f88ba 0x19ce142833888bb) (w 0x158233ac3c70831 0xb942ff46778262 0x19e607c82088bff 0x8be197822f0505)) (q (w 0x67c0d08017022d 0x19f614383348cf7 0x8aa328c651086d 0x8ae1b283670036) (w 0xd9233fc22706d5 0xdcc20c468186fe 0x1a1605983108d07 0xcda343c3eb0865))) (q (q (w 0x2d4189468985be 0xb22346c42b0d17 0xdc12a42c980f2 0xce201bc3930722) (w 0xdb41e5468f862e 0x1a4e09a84388d23 0x9ca34ac3730791 0x5c0cf46978432)) (q (w 0x6fc20e46998342 0x1a76034807c8d37 0x175a312c1f90c49 0x1134320403d807a) (w 0x1a7e22883368baf 0x1992350c4490c71 0x101c22246a385c6 0x41622a81048d4b))))) (q (q (q (q (w 0x41222ac46708bd 0xaec329410588ca 0x11961fd854688bf 0x1a8a233c3f70d41) (w 0x44c0c44547880e 0x1a860cd81888ca7 0xc3a351c4270889 0x99c1e646a7849a)) (q (w 0x1aae1d3837c8d53 0x764356c0330175 0x77409a81d88d5f 0x190e15c86428d63) (w 0x1ace1f182bb07cd 0x10da35ac3b90d45 0x7c410546b78286 0x1aee03982b48d73))) (q (q (w 0xf3235ec1130345 0xaac1f245fd8bfa 0xeb421c46bf82fa 0x1b0e0e581a08d83) (w 0xc52362c3fb0889 0x17dc1e746c78166 0x7a421c45f786e6 0x1b2e0f984388d93)) (q (w 0xf5a366c0b50621 0xecc22246cf82fa 0x1b4e00a80068da3 0x11122dbc1e50b6d) (w 0x69c10046d58842 0x1b6621284448daf 0x9be1dc824d04dd 0x111236dc1e50415)))) (q (q (q (w 0xff422246dd87fe 0x1b861f886508dbf 0x1962371c423061d 0x97c1c846e5837a) (w 0x1ba60fb84388dcf 0xf32375c0e10d3d 0x49c1c946ed8276 0xc9c10b46ef8746)) (q (w 0x1bce21c86f1864a 0xf3437ac13b0871 0x1bde1c8825d04be 0xb2237cc3a3006e) (w 0x118a164c3ef055e 0x5dc1e6446388a6 0xb0615f82c08df7 0x1bf6111837506c9))) (q (q (w 0x82a37fc34507a9 0x88c1b2470182f2 0x8ec11b83c88e07 0xf3411f83ca8e0b) (w 0xe461a483908e0f 0x1c261f782af07c1 0x8ee1b5823b06cd 0x762385c2870675)) (q (w 0xda386c3e50862 0x1c3e1a4839104be 0x15ba388c3dd0869 0x119a389c23d0486) (w 0x7b421c44678362 0x2e40ed47158746 0x76a38cc1310e2f 0xdd41a6471b824e))))))) (q (q (q (q (q (q (w 0x1c761ce856f006e 0x15ba38fc183033d 0xee426484cb06ea 0x19403e44cb877a) (w 0x1c32032c0af0162 0x2ec15a80a90d3a 0x8c400080030032 0x2c610980230492)) (q (w 0x1332118c24d04e1 0x17da124c3b30996 0xa1c19c44cb8ce6 0x1c360df82068bef) (w 0xd9c1b2801b0229 0x1c8e16f833a8e43 0x85a392c379042d 0x1c0a393c2f505da))) (q (q (w 0xbfc10b470386ee 0x70c1064729860e 0xafc13285388e57 0xe8c2f384388a73) (w 0x76c037818a8e5b 0x1b72398c1d70e5f 0x6040d247338846 0xaec1b082dc8e6b)) (q (w 0x22420f841d0346 0xe8c37442bb8382 0x1a1618b86848dd3 0xf4234fc0e70d3d) (w 0x21c35e473782ee 0x1ce60c181d88d7b 0xca239dc03b00b1 0xfac343843503de)))) (q (q (q (w 0x1cfe1d484348e7b 0xf8a35bc6b70d0d 0x81a35dc3e10d76 0x60c33d474183ca) (w 0x1d1615682cc8e87 0x85a3a3c5390865 0xe8c21a474987e2 0x1d361cf86fa8e97)) (q (w 0x872370c6e1042d 0x2616782cd0012 0x85a10ec2130651 0x6fc10442cd8562) (w 0x1d4612f862a8e9f 0x7a43a9c1730415 0xa3e14786008eab 0xe7438982c1042d))) (q (q (w 0x180612f862e8583 0xda2317c1130cfd 0x1a0233fc113044e 0x10e2389c3650486) (w 0x1d660fb87578752 0x4fc1e4475b862e 0xab4167475d879e 0x1d7e2ac8444859f)) (q (w 0x10623b0c56103b1 0x10b435d4763885a 0x10dc1d387488ecb 0x1d9e1bc81f30872) (w 0x1da61d481750799 0x99421a82c3042d 0x8fc1e3876703e6 0xea40ba83ca878f))))) (q (q (q (q (w 0x2d432543c7878e 0x1d9e09f84348c97 0xdfa1e3c3c70ed1 0xa3419c47698486) (w 0x1db621384dc8ed7 0xce23b7c1bb09c5 0xb8c19d4771863a 0x1dd633584888ee7)) (q (w 0x1baa3bbc15f03fd 0x5ac0a946eb863a 0x1dee1d483cc8ef3 0x55a3bec1ef03b5) (w 0xdcc2d0477f8232 0x55409981568b43 0x1e0e0b881548f03 0x9523c2c16b0799))) (q (q (w 0x1e1e1cb839304c2 0x1e26067806701a5 0x196e03182470cb5 0x1e2e09d813f0871) (w 0x1e360ed806f03ad 0xb3a3c7c26706f9 0x93418942cf87fe 0x1e4e06f849a8f23)) (q (w 0x53a1c2c11d0709 0xd141c44795820e 0x1e661b683568f2f 0xe222fdc5fb06d5) (w 0x5ac2ec479b823a 0x1e7e12e82a88f3b 0xf9a3d0c06d000d 0x43c0d147a38312)))) (q (q (q (w 0x1e9e09c83ca8f4b 0x19123d4c11506d5 0x99c194464581ba 0x1eb621b84350f57) (w 0xd623d7c3e303a6 0x41c0a543598216 0x17d604085f48f63 0x19823d9c361022d)) (q (w 0xde41e447b587d6 0xe8c0f684348f6f 0xf8c1f080730312 0x9841cb47b987d6) (w 0x10423642618726 0x1c2a3dec4b30f77 0x34c05d470b889a 0x1f06070849a8f7f))) (q (q (w 0x54016878d000d 0x1f0e0ed815302a2 0xb436947c5823e 0xf5a369c15302a2) (w 0xb0c1f947c7855a 0x1f2e21c87c9886a 0x723e6c2890671 0xd241b547cf844e)) (q (w 0x1f4e1a483668fa3 0x7b41d187c90e29 0x1f5610c836a8f93 0xfca3ebc1ed0e61) (w 0xea43ce46218c42 0x1f6e09186628fb3 0x1f76144828d0a11 0x6923efc303079d)))))) (q (q (q (q (q (w 0xfac21a47e1821a 0xa7415182168fc7 0x4c00b8154853b 0x68c0cf82a38f42) (w 0x9942bf83288f43 0x12e23f2c2c30de2 0xeec1db84ab021e 0x1fa609186088fcf)) (q (w 0x10743f5c24306f5 0x85415447ed8836 0x4e409f81508fdf 0x101c0e084ac8fe3) (w 0x12fa3f9c4b50b22 0x114410047f58846 0x1fe613283288fef 0x1f9621a87e50871))) (q (q (w 0xce23fdc3730795 0x5d425880e908a2 0x11b415084b7050a 0x10e418b8707054a) (w 0x4ec38347fd8752 0x12ea3fec3a90ffa 0x9940a6811d0e5a 0x7b425782a90f3e)) (q (w 0x5743de84b30782 0x1f940f984b108da 0x19123ffc3a90ffa 0xc0c21983f10b56) (w 0x12bc0ae87ff0afe 0x7dc24d846d03da 0x1ff43f281f30962 0xd7c0a845ab8752)))) (q (q (q (w 0x4ec1e581350c12 0xc0c1f8879d0fca 0x12ac3fe857f0866 0x54a322c3a90b56) (w 0x12ec2e68231007e 0x12cc09a82850c8a 0x1f9409d85ab0956 0x1dc22d5c3a90ffa)) (q (w 0x16ac322c4b708a2 0x126c23680dd050a 0x1f940f984b103ee 0x19122d5c3a90ffa) (w 0x11b406e85ab052e 0x12c40fb849b050a 0xea43fe87e503e6 0x114407087708b57))) (q (q (w 0x12c42d582a7096e 0x1f940fb81f30936 0x16ae1d482850ffa 0x1112322c42b0d99) (w 0x174c1ea46cd88a2 0x1dc61ce84348ba7 0x1ff624d86eb0961 0x85a3ffc2ad07b1)) (q (w 0xdcc25c4801854a 0x200e25a85910806 0x150220bc4170ed1 0xb3211cc2430472) (w 0x4a41c88007049e 0xb3610f82270272 0x94c10b82b1000d 0xd24166839704c2))))) (q (q (q (q (w 0xe42166c21f044e 0x85c2a0c24f074a 0xd2416683e107da 0xed422242cd843e) (w 0x10ac1ce84bd088e 0x19dc09784af0956 0x1c1298391072e 0x19a41a486b30562)) (q (w 0x13042c88541042e 0x894113821f059a 0x1c3c21c421f8692 0x198c1c6821f026a) (w 0x4e41c8421f8692 0x87e10f8349072e 0x1ea2112c653000d 0xdac1128003030a))) (q (q (w 0xac618b8438844b 0x4e41c8824b061e 0xf9c21582ab026a 0x12bc0948123044a) (w 0x4a610f8349024e 0x198a10fc5ab0799 0x1d02094c3490252 0x7dc21d4225837e)) (q (w 0x6fc0cf42cd8de2 0xe3611f837e861f 0xe4617082e50921 0xe4424c82e30a45) (w 0x143c175848e8723 0xf7c039818c891f 0xe4424785188933 0x123e18e86448723)))) (q (q (q (w 0x59c2a0c1f3040d 0x198e3b5846c8ca7 0x194a017c02f02a1 0x1b40c64669837e) (w 0x15aa33bc1a3033e 0xbc0aa412f825e 0x15ae09484be805f 0xfdc1fa87698972)) (q (w 0xb4617182d0900b 0x201e0e181e70411 0x202623680e9096d 0x157a405c79506d1) (w 0x2024258455f8776 0x201e0768806901b 0x1eda124c3c10491 0x2343f0480f8526))) (q (q (w 0xb2617782c88fc3 0x17da177c3ff0e89 0x10a41c245f7889a 0x17fe20385fe870b) (w 0xaea368c44d0da1 0x112419d42bb85da 0x17f622585fc85db 0x2522fdc3fb0bf5)) (q (w 0xb22049c0930006 0xeec1c24095864a 0xe161dc862c8593 0x1542316c2110e39) (w 0x1144265471d889e 0x20461ff86d48997 0x95a409c1c90e81 0x7241034815806a)))))))) (q (q (q (q (q (q (q (w 0x206612e8254902f 0xf9a40dc0130345 0x7cc386481d80e2 0x207e01986d28e1b) (w 0x20861b3823b06fd 0x106a411c6430d75 0xab418a482586e6 0x192e18b864a904f)) (q (w 0x143e29082cf0a1d 0x2ea10fc3a9043d 0x31407e482980d6 0x20b603581d89057) (w 0x1fe2417c0890341 0x87a3fcc3cd07de 0x188439f483182ea 0x4e40eb48338752))) (q (q (w 0x20de00180ba906b 0x1d0241cc10f1041 0xd1c1ec483b82ce 0x4160828458907b) (w 0x1e340ed80350175 0x20fe2fb84bc88b3 0x75a420c04702ad 0x640d148438306)) (q (w 0x1c7c00b81a0908b 0xe4419b471f8306 0x212608f8150908f 0x79409388430f91) (w 0x213619180ba9097 0x3f22e9c5d30971 0x5440d484f82e6 0x8fc11e841e9037)))) (q (q (q (w 0x8861108282847b 0x55a428c3050121 0x7b42574853821a 0x215e09f87ca90ab) (w 0x6820b0c16108d9 0xec425c48598116 0x217610d84b290b7 0x12ea42fc2e1066d)) (q (w 0x218e25f88618252 0x1072432c3730e41 0x47c3c64867838a 0xefc1dd852490d3) (w 0x7cc0ba820690d7 0x21be1f5841a90db 0x10a408e83bb070d 0x21c61268502870f))) (q (q (w 0x10d22f5c4250bd5 0x7a40eb4873882a 0x21de0f4843490eb 0x1096212842109d9) (w 0xce243cc4050a51 0x1004308487b8892 0x21fe05a849a90fb 0x2206271810b0a55)) (q (w 0x542441c1271085 0x15c01248858276 0x93429240258482 0x15e13982710436) (w 0x596313816509f9 0x189e1e083bb0a0d 0x542443c16d0415 0xf92444c1d70332))))) (q (q (q (q (w 0xef4139488b8306 0x10ac18942738436 0x223e08787f0911b 0x22460a2813f00bd) (w 0x1ec2449c0b7000d 0x13c3c048958236 0x226615383cc912f 0x226e1f386b30569)) (q (w 0x54235cc0ed0d71 0x59c35c489d820e 0x227e08d81d08d73 0x1bc2450c4d70889) (w 0x228e1d484390e0e 0xa060aa828106d5 0x111200ac0150231 0xb7c2eb41198896))) (q (q (w 0x229e09c8438914b 0x1a1a35bc3eb0d6d 0xde43ef48a98752 0xfc414e83428fbf) (w 0x227430848ab860a 0x184e1f486128c23 0x1f8a44ec3eb086d 0xefc22248ad8746)) (q (w 0xe1e1268386915f 0xd5c1ad823506e1 0x17841338216846b 0xd243dc4357879a) (w 0xdc6326861c86b7 0x10da039c0730311 0xe741e645e187de 0xd5e15f83568c9b)))) (q (q (q (w 0xe52458c24d1119 0x1c92459c133027e 0xeae1e683cf0756 0xeac392c29f1001) (w 0x200601d805e8757 0x1e940cf802f0545 0xbc3d042a3821e 0xf3438387e4805f)) (q (w 0x145e1fa85168f43 0x11123d2c083000d 0x1fac43748b58852 0x90c37847eb8b32) (w 0x22de2cc886f113a 0x187245cc6f10651 0x4d43f248bb854a 0xe6a45ec64d0e0e))) (q (q (w 0xa941e7439b88c6 0x1a3c21c446386ea 0x22ee45d86f2917f 0x7041bb8307083d) (w 0x230e0f987529183 0x155e2ab85db0a49 0x14da2edc1af03f9 0x2b2462c3f907fe)) (q (w 0x57430348c7801e 0x232e086802e9193 0x76a38bc12b0e2d 0x2042466c1430272) (w 0x13c0aa48118776 0x6ac0b18200919f 0x12f4094885a82c7 0xeec25d41ab8b8a)))))) (q (q (q (q (q (w 0x47c09384ab10b7 0x41608281e291a3 0xffc29486bd000d 0xe941ca41e38806) (w 0x16b62d684be874b 0x172e2e681290b95 0x12f235ec12d1081 0xefc1da84b90996)) (q (w 0x50c09d87fa8997 0x234e02781569083 0x23561dc83af0a11 0x1f7423a828708fd) (w 0x1d04099863e88ff 0xf041df85048fbb 0x32406281d891af 0xafc12183088193))) (q (q (w 0x54a20dc41d0836 0x236e08f88d982d2 0x237626a870b09bd 0x1dbe0d6876f0911) (w 0x6b60d686290915 0x1822245c0810909 0x22740c54629824e 0x237e0f780b7018a)) (q (w 0x14ba3e3c7c70901 0x109c2b6812707d6 0x19cc02e48e18846 0xc5c051813f11c7) (w 0x16643f180450052 0x62c08080bb113a 0x3540e9806f11be 0x12ec21386a48147)))) (q (q (q (w 0x12b409388d111cb 0xb7c0f680a303b6 0x21bc1ae87ae91a3 0x8643a284bf07d6) (w 0x1ca4148822f0506 0xbfc0528001008a 0x2ec0808459060e 0x74c03788df0146)) (q (w 0xfac35d404583aa 0x4e433684388147 0x22743d587e283ab 0x3540ea81da8523) (w 0x116468804503da 0x12dc02284070959 0x75645381d6808b 0x1d160f7866d8192))) (q (q (w 0x1eae21184270a5d 0x15b447083eb0b59 0x7b40ec81d70166 0x1d1425b849b063a) (w 0x108c1eb4045808a 0x5f42d6c4bf055a 0xb7c20e83e90306 0x76a3d7c0450382)) (q (w 0x78c05c88d1824a 0x7042ef87af03c7 0x1ebe022818303de 0xa3619d828d0f8d) (w 0x60c0e085df03c5 0x10741f485ac83c7 0xfa414684bc8b5b 0x1bc421c8437074e))))) (q (q (q (q (w 0x108c2d683070e52 0x1ebc0f184b7097e 0x70406a817d0306 0x19b407581ef008a) (w 0x11641ca41e383de 0x1dea146c1270746 0x16b2336c29902ee 0x12fc18e83ff0d12)) (q (w 0x5f40c184b70936 0x78c02281c101aa 0x1ebe0f6859e8d13 0x1a243d780bb0d61) (w 0x1140e085df03c6 0x85c1d38438808b 0xfc41bc81e38de2 0x13f2344c41d083e))) (q (q (w 0x1f1e228844d0cda 0x13dc227866d0a3d 0x1142be81010f8e 0x18161df8604808b) (w 0x11619780450969 0x11b2336c61d0de1 0x1f1e25684c11192 0x35407588c98962)) (q (w 0x238625580450b6a 0x130424d82e10ccd 0x16d406a88e111cf 0x185c1eb48e1808a) (w 0xab42118337062e 0xe7425d461785c2 0x23a61da83bb097a 0x7bc2608617097d)))) (q (q (q (w 0xe5230bc8c501aa 0x86417748eb84a6 0x60c30b88e691db 0x16d406a817d11c2) (w 0xb842eb4617808a 0x23be0d7855091c3 0x16d406a874511cd 0x20d2022c617008a)) (q (w 0x4c4475461783da 0x1d160f688828263 0x1d3231ac6350869 0xeec25e84bb0532) (w 0x109c28e4835876a 0x12d402284b691cf 0x4e43974045865e 0x141c210850a8e5f))) (q (q (w 0x1c6e0f6871a91d7 0xce2478c0450661 0x109c28348f388fe 0x23de35a851c91eb) (w 0x14223abc1ed0ead 0x11c247cc3c1076a 0x574238c483035e 0x12fa47dc1ff03fa)) (q (w 0x1f2a47ec4bb0daa 0x7b40ec8183119a 0x240635a84ba91ff 0x19e03382c700f9) (w 0x11640c583dd072d 0xb720c5c1d70f1a 0xb1c34e46978d2e 0xf3413282a89207))))))) (q (q (q (q (q (q (w 0xb405d42a98e0e 0x241e3e6846c920b 0x76a484c22d05b9 0x185a453c1ef114e) (w 0xc5c21c88a711be 0x4040f784b3120e 0x12aa453c04501aa 0x6d408248c99192)) (q (w 0x57429e81ff0372 0x229c06a88c8836b 0xe7409383948373 0x9c4125824d09f6) (w 0x11cc27e82890082 0x10f4228844d09ea 0x12dc25580450372 0x6e639786168083))) (q (q (w 0xe8c093818b0869 0xc5c0dc84388317 0x15440d385990bee 0xa7c194443d85f2) (w 0x5dc1f8872f879a 0x229e3ab873f0752 0x229c25e843d0961 0x35419884b303da)) (q (w 0x7b4453443d81d6 0x10f4228844d09fa 0x1cba21ec4b701d6 0x1cfc1d487570586) (w 0x10d414f860e8e5f 0x229e1ce864d0872 0x229a397c1770e5d 0x111421384bb02ee)))) (q (q (q (w 0x164c0d78551097a 0x12ac1e084ad0982 0x1302453c5b50962 0x77c25884ad0bb6) (w 0x10f425985b5114e 0x354255804101d6 0x231c08b4041808a 0x68c17c82bb00f2)) (q (w 0xdea21ec1c10112 0xb742b283610d12 0x68c21e81ef056e 0x2242b881010306) (w 0x114198882f05f2 0xdee02081c10bbe 0xaec1b082b705b9 0x240c056801f022e))) (q (q (w 0x15c40c1841d0346 0x23c441782f90112 0x7042ef837b01d6 0x1e540d142b78082) (w 0x7340da846c8577 0x35426084ab0186 0x6d608082b70b6a 0x10dc30b845f0d2d)) (q (w 0xcec18b82df0872 0x11cc14485770672 0x6d427b84f50986 0x73406a81010f7a) (w 0xadc2da84ab008a 0x6d602088f10112 0x7b42a8872f0979 0xdee0c1882f034e))))) (q (q (q (q (w 0xa1c25e81ed1065 0x126c18e837b10f6 0x35425984b70982 0xadc2da84ab008a) (w 0x6d4075804111e2 0x16ac34a40418962 0xefc47484bd0972 0x10ac2228045876a)) (q (w 0x15f425684af080e 0x10425a84ab0202 0x11442658444836b 0x101c21581e1063a) (w 0x12dc256849b095e 0x12ac06a81b501d6 0xd620dac041096a 0x87c25e421b8436))) (q (q (w 0x1f1a15bc15902be 0x6d425580d50b6a 0x12bc0f085da86b3 0x16d424d84c1095a) (w 0x3540da835901d6 0x12ba0dac4b10082 0x22942cc43598082 0xdec36e84be86f7)) (q (w 0x10e440786f086f7 0xdec25e81f70752 0xdee06a810108da 0xffc21ec599097d) (w 0x126c375844505be 0x10ac022837b01d6 0x117e43184b886f7 0xd640e0837b0661)))) (q (q (q (w 0x6d625584b5036a 0x12da1acc7230b31 0x7dc3e541b5836a 0x130e2e1844486f7) (w 0xcdc18e837b0935 0x23a425c84bb0252 0x130417083bf0776 0x1644215844506f7)) (q (w 0x12d425580d5095e 0x150a0dac1b50082 0x6d425b44cb8782 0x6d422884b6836b) (w 0x1934383879e836b 0x12c22bbc39d072a 0x69c0d141b5836a 0x15f60a78201020e))) (q (q (w 0x12f21b0c3610459 0xfac0d386830aa2 0x12e420084bf0b32 0xf042288605088a) (w 0x15941b0455182ba 0x12640c682dd0006 0x15c420e882f0b32 0x12b404481c10346)) (q (w 0x12cc21582f90aa2 0xd8625784ab065e 0x5741e084510af9 0x130430384ad0112) (w 0x11b43de815d06c2 0x12cc25b845101aa 0x6d402084ab065e 0x12f40bb821e8083)))))) (q (q (q (q (q (w 0x12cc24d831d0bee 0x12dc02080eb065e 0x10625881b501aa 0x1cc20dac373083d) (w 0xd6e1ad8361824e 0x154614c81771001 0xa462cc82ff0521 0x1f3a2b2c1ed11a1)) (q (w 0x7c04380490226 0x176e0f588828afb 0x226c003857d0696 0x2de05b80b90306) (w 0x1df2302c001106d 0x4dc0654689824a 0x30234bc1eb03b6 0x8ba36ec0010006))) (q (q (w 0x674057402d805a 0x85c46082470cf6 0x1ca420f841d07e2 0xc9c360422f8382) (w 0x22dc33b472383ee 0x7040fb8723045e 0x1a2605c86888e5f 0x95416e80010459)) (q (w 0x210c44a863a845b 0x3c3d982dc8efb 0x10740d180af0932 0x15c60e08571105e) (w 0x1e561d181f70fc5 0x15c604482f90ae1 0x228a3cfc3c10d99 0x153c0eb47b383ee)))) (q (q (q (w 0x1f1e22588ee8a9f 0x1f3e2cf8699000d 0xab41eb86190621 0xe8c12a83948c33) (w 0x20061978723024e 0x1ad2407c65f0a35 0x114472483788a2 0x218c456836090c7)) (q (w 0xeec3514361896a 0x6bc30f4863880e 0x12e41df810b0a9e 0x12ec25a84070252) (w 0x12f445d84b88a9f 0x11141da83bf11d2 0x218c2a784bf0846 0x1fdc07088090936))) (q (q (w 0x101c1b084c1035e 0x11aa1b0c451096a 0x12aa235c0e101d2 0xd8625784ad06c2) (w 0xffc3e78183097d 0x153e0e085df096a 0x145e46285170a31 0xfa421a8267086d)) (q (w 0x16b4156872907ae 0x1f3c0c184bf02fa 0x23f21ebc1c10bbe 0x153c2ef87cf0306) (w 0x12ec1dd84510382 0x202405b849a8a33 0xcc418b833701c2 0x60c0ec86170872))))) (q (q (q (q (w 0xc5c0ea40b788a2 0xab430c831102fa 0x18663d881a28b5b 0x16b62d680b311fd) (w 0xb8405b8811097d 0x114425d85190982 0x108c1eb40b7896a 0x177c3e78183097e)) (q (w 0xf5e25a854f0382 0x16b228cc0870f49 0x164444184bf0846 0x12ac25a80b707ae) (w 0x12ea05bc361095e 0xd8619784b3106e 0xddc2fb86f10f81 0x1cfc20c8317097a))) (q (q (w 0x12fc17c83eb113a 0x101420085930972 0x12b419784b306c2 0x11942f6814a86c3) (w 0x1014200876887af 0x12e408d854c88cb 0xf04456835b0e62 0xd6e256832f0966)) (q (w 0xf5a2a7c4650f3d 0x12fc09484b90216 0xd6c260854f0846 0xf0425784ad06c2) (w 0x12fa094c32f0966 0x8ba1adc3f50efa 0x20bc0d189030e46 0xbe40e0841d0156)))) (q (q (q (w 0xd6c3cf422f8112 0x12ec213822f0982 0xcbc25983c1095e 0x2014222435b8112) (w 0x12fc211822f0982 0xf04094835b1106 0x2dc19784af0966 0x2de02084ab08a2)) (q (w 0x14b2094c6270889 0x109c289422f884e 0x2dc15b84aa86b7 0x13540d7850c816f) (w 0xf5e47c844486c3 0x12ea2a7c31d0bed 0x215405b45ad884e 0x14441ff8528816f))) (q (q (w 0xfdc25c45118bba 0x8c37945dd8982 0x17b601d805b1122 0x127a30fc4510a85) (w 0x5fc3ff40e181c2 0xdec41a88088de7 0x11441e080450966 0x12ac05b84b50c3e)) (q (w 0x187e09a839286f7 0x1ce1f0807307c5 0x10e438382c31171 0x132c2594769886a) (w 0x12ac228837b065e 0x1cbc24d437b816e 0xb7c2c281cd0dd6 0x12fc2c887f30b32))))))))) (q (q (q (q (q (q (q (q (w 0x2dc02084b507fe 0x1e5c03944cb86f6 0x12fc08e824d07d6 0x164c23284010976) (w 0x10fc22181cd095a 0x1862232c32f0966 0x19b424d46198112 0x7841d485ab0872)) (q (w 0x18640d381fb03be 0x19b608e84b908a2 0x1d9a30cc11d0c31 0xd9416e805907b6) (w 0x85c1c682370046 0x1c8c2f6803b05ee 0x77c0f0849b012a 0x1eec30c81a703f6))) (q (q (w 0xadc336814d007e 0x12e4044844308a2 0x201425d811d07ee 0xfd425f832f0966) (w 0x11942b884650982 0x2dc0e6837b0996 0x75a020c0410956 0x46c1cc80958e22)) (q (w 0xd141a783890706 0x5361ff883c816f 0x12da0fdc7450f91 0xfac03940418082) (w 0xe3c1c58094856f 0xadc0f6873e86f7 0x10425842b787d6 0xe0e08387d48083)))) (q (q (q (w 0x12721c5c2990719 0xb7c476438d863a 0x1004256446586ca 0x136a2b8c4bf0997) (w 0x138226dc40107fa 0x4a226dc4db10f2 0x4a425544e18f56 0x13c4214852e8bdb)) (q (w 0x4cc3984425884a 0x53e3de814e8c33 0x1f2a212c4250889 0x20ca0dcc1e90372) (w 0x1bae2d9866d83e6 0x1386255857109c1 0x12f22b8c6d50a39 0x1b5622685b1078e))) (q (q (w 0x138625b804109c2 0x189c388c55d0889 0x1df60f980408e5f 0x10e41e682650ed1) (w 0x1043be81750752 0x4a62c981288ed3 0x11fc09481c306b1 0x16f2094c0d501ea)) (q (w 0x164c2f643598386 0x1043b4812906b2 0x1b542e184e10956 0x109c29841298082) (w 0x17b62d6872e86b3 0x45412380170151 0x1c84410841706fe 0x21dc2e883dd0bda))))) (q (q (q (q (w 0x4cc09f863f10ea 0x82c0e185b70b02 0x105e0f484ab0412 0x5d41d482a90ead) (w 0x195c18685f68553 0x189c222822f11ea 0x12ac3de80d5061b 0x3d415487eb0aba)) (q (w 0x1042708129082e 0x195e34786c88bdb 0xf7430281151041 0x166c3ee813f10ee) (w 0x7a43a085ed0522 0x105c07a82a901da 0x17b602084e10252 0x12f2186c7bd0619))) (q (q (w 0x1574186416182c2 0xf743478436861b 0x233430281151042 0xc340f486570c2e) (w 0xaa423f85ed0386 0x105c06a80ed01ea 0x10409484e10956 0xaa407a820a861b)) (q (w 0xa42154c1e902ea 0xaa42d981c3100e 0x10409481e9061a 0xb54055412989c2) (w 0x4a425b42a985b6 0xc360de85bc8253 0x10409481bd0a81 0x22fa20bc04102ea)))) (q (q (q (w 0x11fc3be8207027e 0xc3406a80f5082e 0x13860948041037a 0x1384226855f09dd) (w 0x12ec3be820702b2 0xc3407a87bd082e 0x10409481bd0956 0x105e3c9846c861b)) (q (w 0x1ef415d80890661 0x1d04104815901ea 0x6f4255862703d2 0x12dc18680410252) (w 0xaee2de80408253 0x12bc215887f03a1 0x15dc103811b03be 0x3d4076812902ea))) (q (q (w 0x126a186c0410576 0x150619c84e1863a 0x15022f6c42b095d 0x3d423f80ed01aa) (w 0x113425e45418082 0xaec18685410caf 0x22f42bb42bb896e 0xe742dc80f5040a)) (q (w 0xc3602082bb0252 0x150602080f50b1d 0xc5c25b85b311e5 0x82c06a83a30872) (w 0x70c186812903e6 0x15062a080410576 0x15de21a825f0c1d 0xd242ae85ed07ad)))))) (q (q (q (q (q (w 0x80c2d984350c42 0x150409f81330726 0x4a425582bb0386 0x82a101c30d0082) (w 0x1e1a15dc1e701da 0x49c459873106f6 0x80c0f487190576 0x7a40c580410252)) (q (w 0x62e10180410252 0x130423688e10969 0x15dc21c4203897a 0x1964094813f1166) (w 0x62c0de877d040e 0x16cc22241298082 0xc360e188a08317 0xc5c3314393840e))) (q (q (w 0x35407a813f0872 0xcbc1c984bd0412 0xcbc18680410252 0xc362f180410252) (w 0x1da43be85c30cae 0x5d432643d7896e 0x10e421a82c3051e 0x1041eb839d03e6)) (q (w 0x17b422245418252 0x16cc19784d70aef 0x4fc2d387ca8b1f 0x70c2c7853b0266) (w 0x4a4076845d0416 0x1df42a083d70082 0x10d4127860e88bb 0x81c09f88b30872)))) (q (q (q (w 0x93c0e1858e849f 0xf5c2a0877d08ba 0x12f2127c0410252 0x1504255824f076a) (w 0xf5e07685b6849f 0xe4e0f481750725 0x1d041d481a70c69 0xe4c1ac82e102ea)) (q (w 0xa341e384d703d2 0xf5c094832f03d2 0xf1c2d88041049e 0x4a419784b50082) (w 0xe4e255885b096e 0xe4c1eb81e90519 0x22821c9c24f0082 0x154c1ad43d7865e))) (q (q (w 0x10d41f483d706b2 0x135c2d981a7027e 0xcbc40386710576 0x1864103435b83d2) (w 0xa460f481c30522 0xa442d981e90619 0x93c09485e306b6 0x4a62d683930082)) (q (w 0x6e4459837b0ddd 0xa340f488070576 0x4a425b41b983d2 0x4a612780410372) (w 0x12f20dcc32f0405 0x167c05d42038cc6 0x354101424f83b2 0x10e418b820901ea))))) (q (q (q (q (w 0x4fc32b81bd03e6 0x6f40f98769040e 0x10625b80410252 0x4a624b80e709f9) (w 0x14d2073c0e70909 0x2272146c4df07f6 0x1342148c3eb0836 0x11442342bb8856)) (q (w 0x1d4a022c32f09c2 0xd6e0fa830d81e2 0xffc0df8291097d 0x11b2148c4b50b22) (w 0x82425e80f10c82 0x12d417181bf10da 0xdee19781f5090a 0x7d418688310371))) (q (q (w 0xccc0a4804106f6 0x15dc42585ac8373 0x8240df8291088a 0x1040fa81b901aa) (w 0xa4619783330292 0xdee103884f0411 0x12d424284e10c8d 0xa4419781490082)) (q (w 0x36c24d43938666 0xa441c983d7890a 0xa4619981490082 0x824103817901f9) (w 0x52402080448727 0x1041eb83330522 0x6e4022c3330292 0x82c0ba84bc8373)))) (q (q (q (w 0x1140fa81b901aa 0x1162588291076a 0x6e624682eb0a19 0x1e42148c04106f5) (w 0xbac333437b884e 0x117624281bf0982 0x11740f983330521 0xccc0a480410936)) (q (w 0xccc0a4804107ae 0xea40ba86028523 0x11760fa8723061a 0x117409f847f117d) (w 0x11a226fc1f50666 0x6e4144848305d6 0x12f2234c3370672 0x1174175846d0bae))) (q (q (w 0x7d40df84c1061a 0x52402084850522 0x3c426f430d8666 0xc340fa82070412) (w 0x5cc236430d8522 0xc3406a80e50416 0x10414881f5090a 0x11425883330292)) (q (w 0xa463fc8438808b 0x14fa186c2570441 0xcdc19c81b9050e 0x394242445d8666) (w 0x36c24f40e588da 0x36c25244df891a 0x3c438040db892e 0x14d60fc804489c3))))))) (q (q (q (q (q (q (w 0x14a229fc1e51105 0x14da294c3f507ee 0x14de294852b07fa 0x150628283fd0a15) (w 0x139a2a9c1f30e95 0x10ac27745778856 0x163e1ff84b489df 0x16de24b82e30a29)) (q (w 0x16402f8241004d 0x175e12f88148483 0x592005c00b0049 0xf1c33640258292) (w 0xe16213838482cb 0x17a2301c06d1059 0x1a2440045e987f2 0x17d61fd85f48c1f))) (q (q (w 0x86a30cc2130fbd 0x108c379421b877a 0x103e224840e8c6b 0x2da0a6c4210299) (w 0x100c10d40b78702 0x18d620386348437 0xeaa225c44b0c0d 0x84c3f743ab82ee)) (q (w 0x190642e84b88c0f 0x12d41ffc3ff097d 0x195e099820a8c8f 0x1a32cc1e91086) (w 0xef428446638302 0x12ea237c46f0a4e 0x105c25b46678fce 0x161e0f88586882f)))) (q (q (q (w 0x154206809b0815 0x146a02ac36f0516 0x1afc322409b8a8a 0xee4282440b839e) (w 0x11b402a84b28a8b 0x12f426084b9090a 0x11b202ac7bd02c2 0x35e242849b01ae)) (q (w 0x10a627484290a39 0xdea336c87f039d 0x196442b4671816a 0x2162347c1e90416) (w 0x66442446bf8302 0x1bce0c288588dab 0x9060a981370481 0x9ba38cc0e70961))) (q (q (w 0x45c39a426f850e 0x1cbe21384fa8e43 0x142a3a5c1831135 0x3ac05347538846) (w 0xabc1f2476980ee 0xcec1e28200855f 0x13ec21084fe878b 0xf161e284448843)) (q (w 0x29a3bec7c10961 0x85a2f8c0ab0be2 0xe7c3ce46ab8d56 0x14962a285248f0f) (w 0x14941db83bd0a0d 0x12e41db84ba8a4b 0x1516037881c876f 0x12ca13cc27904a9))))) (q (q (q (q (w 0x11ca3c8c4bb06f6 0x37e235849d01be 0x55a235c10d112d 0x189436b4793823e) (w 0xabe1f782ae8c4b 0xf9a090c1670241 0x1e5e0c286d78566 0x19da3cfc1cb0345)) (q (w 0x122c25a45498a92 0x1ec6083887c8f4b 0xda095c12b0efd 0xfec26e477f873a) (w 0x134e0d684d289bb 0x1eee46a83b30a59 0xdee25d887f06f5 0x14123e0c9010965))) (q (q (w 0x12da3e7c50d07ee 0x39425b446988d2 0x13d4074847481cb 0x137429840e98a06) (w 0x13d41dc84fa89bb 0x1aa613286a88773 0x1aa23c7c2650f1d 0x24223eac25f1166)) (q (w 0x141a3efc00300da 0x6223ddc8d50f76 0x19c425247e78566 0x101426a44a58a5a) (w 0x1b435044058a0a 0x994134865a89ab 0x10641ae83e084d3 0xf843f383e28cb7)))) (q (q (q (w 0x17dc25b46718d36 0x1a9c25d469b897a 0x1a9e36884bc8d43 0xc42261c1cd0985) (w 0x21c434646d190fe 0x12da346c51d0942 0x16d43e047e78efa 0xc5c1bd84b28fd7)) (q (w 0x15b4442843486f7 0x20e40d283dd111e 0xcac0208089021e 0x1fde0b884628fdf) (w 0x1faa3fcc17708d9 0xdd42e347eb8656 0xcdc0dc80410fde 0x1f3c05f86f10446))) (q (q (w 0x1f3e19583170a06 0x171c1a2879b0955 0x93411183750dfa 0x110c25d85930de2) (w 0x1f3c25b8317107e 0x1fac2ee832b0b6a 0xdee0e685c306f6 0x164a2e3c32b096d)) (q (w 0xcac02087f70fde 0x171c38c86f10bba 0xdec40687e70fd6 0x172c222437b8656) (w 0x1f3e1ce87068f37 0xd2413387090651 0x84410e47eb8e1e 0x12cc14384bc843b)))))) (q (q (q (q (q (w 0x1c3a3ffc3390fef 0x1e6a1bdc37b0746 0x177421583330b6a 0x1a1bdc37b0b8e) (w 0x10b403945dd8086 0x113422884fc8f37 0x21fc0f0840a89fb 0x15ca400c4f70942)) (q (w 0x10226ac2db09aa 0x71409d856d02a2 0xd7416e82b90f5a 0xd7e195807306be) (w 0x23ca32dc65b05b9 0xca43d6813b04d2 0x70407f865b0572 0xdcc40084fd06be))) (q (q (w 0x13541f58419062e 0x1f9c0e685c30b32 0x4ec35442698656 0x18cc38483290f5a) (w 0xfac10e82690696 0x1c6438e42698656 0x12dc27e8045097a 0x15b43b381510956)) (q (w 0x1cc0cc81c103ee 0xde41bb834b07c6 0x69c0e682690de2 0xdec1f584190b32) (w 0x180411642698656 0xe743f185e704be 0xfac10e87eb0c66 0x135413487950656)))) (q (q (q (w 0x8b60e6837b0b32 0x9a60e685c30da1 0x12f21afc11d0709 0x1f021c2c4c1088e) (w 0xcac2d886018b26 0xabc3ef81888da3 0x1fac3c783290572 0xcac10e81cd0da2)) (q (w 0x18062d98600855f 0x11bc2a1c5b30a85 0x1fac2ae832b0fd6 0xabc368c32b0c02) (w 0x3c40768468855f 0xc5c0b7820b01aa 0x8b415781f50656 0x1f7e21683e48f2b))) (q (q (w 0xb741b480170229 0xb72400c3750446 0xf9c216806d0e0a 0x20041a583e10f46) (w 0x1a8425947058de2 0xc5c3ca87050556 0x16c40e685c3055e 0x221c07246a18656)) (q (w 0x16cc22e870581aa 0x1eec2d984c28f2b 0x130e19586a10b26 0x12da350c1750f9d) (w 0x1ae4400c3170f2a 0x7d437886a10656 0x150e47c8542900b 0x157438783490f35))))) (q (q (q (q (w 0x73440284ab0a86 0x150e37886a10656 0xabe11682af0986 0x7cc3f887e50b9d) (w 0xca4321834b021e 0xcac10e816f0d52 0x12dc2d885348987 0xcac26184ab0b9f)) (q (w 0x190e215866c8987 0xe741be81f30fc9 0xcac10e84c30fd6 0x12dc1eb845c8987) (w 0x1a8618b832b0b66 0x1a843cdc1bd0ca5 0x201602284b68d43 0x7e435088078956))) (q (q (w 0xabc261832b0b66 0x5bc3d944c3845a 0x20160fc88048d43 0xabc35084ab0656) (w 0xcac2d8822d0986 0xabc37288008d43 0x8b426181f50656 0x8b40fc88070d42)) (q (w 0xcac35085b3055e 0x130e0788886855f 0x1c1426188f3096d 0x16cc0fa86e5062e) (w 0xae426a82dc8987 0x99c1bb835d042e 0x7cc2a987e30696 0xfac2cc84190ce2)))) (q (q (q (w 0x8b60e6822d055e 0x17f2157c2f10afd 0x38427a42f1835e 0x8743f5878e81c3) (w 0x13d434f848c89ab 0x26e11c809a8aa7 0x2fe05f867d0519 0x8b418b82af0d19)) (q (w 0x8e419184b68473 0xb0419384d48473 0x10ac3f5880e851b 0x147c1d985b30a46) (w 0x8e41958503051a 0x26c37842af845a 0xa342d9851f055e 0x8b411c832b0a46))) (q (q (w 0x5bc1ab409b8856 0x874185837b0082 0x8b415f832904ca 0x180211cc09b0666) (w 0xc2c11c80410f36 0xdec11682bf043a 0x39211cc09b0666 0xc5c19b80d50e02)) (q (w 0x16c419981f505be 0x8e404d8333045a 0x8e419382f706f6 0x1a9c259428d845a) (w 0xccc2d9842b017e 0x1143ca84aa817f 0xbdc14685b3017e 0xc5c11c832703ea)))))))) (q (q (q (q (q (q (q (w 0xdec0fc822d05be 0x1b4205fc09b0666 0xc2c26a80410f36 0x8b415f821d0652) (w 0x2fc04d833306f6 0x11426184aa8473 0xc9c16085b30a86 0x26c19980bf0472)) (q (w 0x26e1bd81f9045a 0x9a205fc2f30d19 0x1a541a583e10556 0x99c13283eb062e) (w 0x26c17982bf0652 0xa1c0944239845a 0x13f419b833501c2 0x2fc17c82df0472))) (q (q (w 0x4a618b822d0136 0x102a11cc4df066d 0xa1c06d4269816a 0x36e11c8337066a) (w 0x36c22684a50a11 0xc5c05f8129078e 0x8b404d82f905be 0x8b404d82f50de2)) (q (w 0x36e2158268817f 0x10ac1ca887f113d 0x1eb4133825f03be 0xfac17982bf0652) (w 0x1bc405f822d0136 0x26e116809b05ea 0x12c424280d90935 0x26e04d84ae817f)))) (q (q (q (w 0x154a094c7170ec1 0x76a0dcc5030372 0x1584358422d823e 0x44c046863a8473) (w 0x1ce4019889284d3 0x4441b540339086 0x224c09442878452 0x3b40e441298e2e)) (q (w 0xabe062820a851b 0xb0615c82c31115 0x13ea179c2c310cd 0x99c2fe42f58d46) (w 0x1cfa17bc1af04ca 0xb0c19ac1fd03be 0x13040d782f70652 0xcac3f385b50962))) (q (q (w 0xd5e2da86b485ef 0x16d43f387ff096d 0x12b4195831705ee 0x126c06e846c85ef) (w 0x386070850286f7 0x102e29187c70a3d 0x12962fb86b50a59 0xa1c08f87f10129)) (q (w 0x2560f781290222 0x57423186a308f9 0x1dbc100862702b2 0x137412680b688c7) (w 0x189c37e8463087e 0x2dc22e840a816f 0x138c3ba84d8816f 0x12ac02081b9016e))))) (q (q (q (q (w 0x2562da81ef012a 0x12942ae85b511ed 0x157425985b50fb2 0xbdc19186f1012a) (w 0xd5a05bc3170136 0x1040dc84bb0aba 0xc8c18b8095016e 0x25617b809b0de2)) (q (w 0x7bc094804711b5 0x10407384b6816f 0xc8c04a880d016e 0x26c30782f70136) (w 0xee417a409585ee 0x25430785a30b6a 0x25604d82f70646 0x21d205bc4270929))) (q (q (w 0xf7c073c1e90d5e 0x7241c941b98566 0x117217ac32b03d2 0x16cc31b84b701aa) (w 0x2540f4831705ea 0x1f1217ac32b0136 0x7a417a804102ce 0xbd6195809b012a)) (q (w 0x26c04a81751025 0x354078846885ef 0xc5c17b85b30c6e 0x2540f482f50656) (w 0x161c02042f78136 0x25417a82f701da 0x59c3e140958656 0xafe15f82f281db)))) (q (q (q (w 0xfac15f81ed0f59 0x4fc3e142bf8656 0x1040f6811f0fc6 0x25404d832b057e) (w 0x196c302808e857f 0x8743d686330572 0x4e431f878d0656 0x99c39385990386)) (q (w 0xafc1e381e910ee 0x99e04a83eb0136 0x4e443387c30081 0xfac0f787270ece) (w 0x18fa15fc3270646 0xafc09c8767055e 0xc9419181ef0e7a 0x2541f58267064e))) (q (q (w 0x1ab442140958136 0x1e5c33084310e72 0x72c379800684cf 0x9a40b580410f5e) (w 0xb040c186a90d56 0x1eba157c2650656 0x60c36142bf8306 0xbcc04580ba85e7)) (q (w 0x9a43f782bf0472 0x8e41a582668473 0xcac10e8329055e 0x8e604a809b0582) (w 0x1c7c133c0410395 0xc8c0f780330fc2 0x25404d81830472 0x26c3a280948067)))))) (q (q (q (q (q (w 0xc2c16e40338066 0x1cd40de834b06c6 0x6e435f808b0f2e 0x60c3d6821d01ce) (w 0x1962045c1e90582 0xcc195808b0192 0x14fc04a809b0306 0xce04a80330136)) (q (w 0xacc13482bf000d 0xd2a045c3eb1116 0x26c3da808b0e8a 0x214a019c0950066) (w 0x4fc3db408b8026 0x1e9425640958c32 0x6e00d88448137 0xc7c18180950afd))) (q (q (w 0x3260c984ac812b 0x560a8801502a5 0x15e12680570a25 0x83a073c1070469) (w 0x16820dcc2e705d2 0xea434a420f8536 0x56415184aa846b 0x7fc3bb81fd034e)) (q (w 0x9a62dd874e8473 0x3fa071c0e30a79 0x22a157c05d0076 0xea4376408b8266) (w 0xabe1578060857f 0x18a160c3f10d05 0x207a173c0a90a72 0xbf41a142e9800a)))) (q (q (q (w 0x97413c42f381ee 0x9e61da865484bb 0x152a17ac1bd0cf1 0x13c3c942f7821a) (w 0xd5e02680068617 0x1ac0ee436391a6 0xab436341dd8302 0x68408686628727)) (q (w 0x11427b43b98346 0x65c1c182d28817 0xe0e1a686ee832f 0x18a213c2ad091d) (w 0x209a031c13b0282 0x1d24219443f849a 0xafc19f829b0542 0x50c2bd84b10b52))) (q (q (w 0xcfc3db857e8537 0x16a414d83a90872 0x113c25e84b10af6 0x97c12a429b8962) (w 0x5ac3d3877888bb 0xb4e04d82d288c7 0x19da234c76f09a5 0x1412a44a5882a)) (q (w 0xc0e18186948987 0xf42115c3730455 0xfc41d544d38ec6 0xc0a26ac3a9059a) (w 0x14f426243038582 0x1fec23a80e902d6 0x13d41d483ab0606 0x6d40d382c10536))))) (q (q (q (q (w 0x3a4147823481d3 0x136c47e40e98582 0x5ac255886b0536 0x4cc3f1834d0c12) (w 0x6d61d482bf079a 0x12fc1fe84a303fd 0x203401681db11fa 0x94413586f10afe)) (q (w 0x1f8c14d83f1042e 0x35c100402d90d6 0x107416681a70382 0x56414d81b5005a) (w 0x5ac255813d02ee 0x4cc3f1834d0c12 0xea415f8007079a 0x1b7a016c75d06f2))) (q (q (w 0xb427c84ff0842 0x5ac14d84ab10d6 0xafc3f1834d0c12 0xb61d483cd0266) (w 0x1e343f184a50869 0xa6c21240d7822e 0x35c255886b09b6 0x18240b5875d005a)) (q (w 0x4cc15f87e3069a 0x35c3eb83a9079a 0x5ac099875d005a 0xea415f87e3079a) (w 0x21ac3988424805b 0x18240b5829b0956 0x14441e68133069a 0xea415f87e3065e)))) (q (q (q (w 0xafc439869881af 0x10e43788604836b 0x35c0da818d03b6 0x4cc3f1802d0006) (w 0xde41d483cd057e 0x21ac222402d8eba 0x63614d844481af 0xb20dac0d70955)) (q (w 0x17e4258402d81d2 0xa6414b880d0536 0x107433a81a70fca 0x806149828f07e2) (w 0x94614d833909ed 0x13dc274860d0941 0x804016426b8536 0x9ac0fe838c805b))) (q (q (w 0xe743f242018536 0x127c06c83348527 0x69c0e082cd091a 0xea420c841d06f2) (w 0x235c3f484c481b3 0x38c23a42978a4a 0xb063f483ab098a 0xe6c0ad81090295)) (q (w 0x474164838904b6 0x56e0b587c48213 0x134c0be84150cf5 0x11d40bb872507aa) (w 0xb04283834701c6 0x56c26283a90872 0xa5c36c84e703da 0xfac1a685410a16))))))) (q (q (q (q (q (q (w 0x141406c83e907e2 0x38c31488ea81c7 0x142c2a086d909ce 0x3641f5834d052e) (w 0x96e1d486f681c7 0x15fc28181b90d3d 0x114c1d48439062e 0x85c12c81b3036e)) (q (w 0x69c20f837907e2 0x3a427a80d901c6 0xba0dcc02d0536 0x139c08484c501ce) (w 0xd1c0dc813b03da 0x85c3a9825b0a0e 0x107c229837908c2 0x38c0d381b70366))) (q (q (w 0xfc428283c30812 0xd3414b850b0a82 0xa6c27a80d907d6 0x1522017c0e9005a) (w 0x19ea071c50b068e 0x38c0f6815b0bde 0x1d4c12d8507068e 0x107c1b68379042e)) (q (w 0xa5c017848d0382 0xd341f883e90a0a 0x3641f5850b0a82 0xb414d80e909ea) (w 0x111206cc2b7005f 0x3a4016802f080a 0x38433940e38536 0x2541668503057e)))) (q (q (q (w 0x1f8c3438379062e 0xa6c1a685af07d6 0x3a40718525073a 0xb40718297005a) (w 0x1ee43a940e181d2 0x1f8c0f6857681c7 0xbc1ce80e3069a 0x38e07080e9005a)) (q (w 0x38c1a580d911d5 0xb6074802d01c2 0xcb4387831f0ec9 0x19206cc3490656) (w 0x1172070c57f0046 0x22cc38a871b006a 0x39e1b084f481c7 0x1b02074c12311b1))) (q (q (w 0xcb4259410983da 0x10e418b87908367 0x2cc19681ed0c2e 0x52a0dbc1830d62) (w 0x6fc02f84ab004a 0x46c099813700a6 0x21a43e5833f0682 0x7b430b84390f1a)) (q (w 0x14001832d0f76 0x1ac0d281070342 0x213421c40538d62 0x14c0f687af0c2e) (w 0x1602029c6b1036e 0x1a3a0a5c32301e6 0x15425541b98e9e 0x1b544108517070a))))) (q (q (q (q (w 0x4fc10382250332 0x3ec311843907d2 0xbd40dc80d50682 0x6dc1a7832b065a) (w 0x1f02029c1ed00a6 0xcac02ac29b0c8e 0x9c20dbc1b7065a 0x14c02a405780ae)) (q (w 0x6e6196832b00a7 0xf32112c5bf0661 0x7c03042598532 0x7ac0694061808e) (w 0x9c609f87e284b7 0xcc214bc1330e62 0xb1403e42b78096 0x12dc2a784bc8583))) (q (q (w 0x3b2162c49b0966 0xc22076c11f03ca 0x11343b542c98082 0xcd603882b485eb) (w 0x179a1a3c7290b31 0x22aa1b0c61b04fe 0x3dc20e83f101c2 0x3de08888d281c3)) (q (w 0x9ee2b1827b079d 0x153219ac2b90669 0x10fc25f4389877e 0x6321cdc4b30976) (w 0x6bc27243c383f2 0x1bac14d440589e6 0x10661d485d88813 0x59c08f81e51111)))) (q (q (q (w 0xb9433244219076 0x10961fe84be85cb 0x18aa037c06f1209 0x29e05380ab048a) (w 0x1172018c03104b9 0x1c540a383950056 0x102015c1270746 0x14442224245865a)) (q (w 0xb5c42882c884bb 0x10fe3fa844485af 0x66c331808b1195 0x12f422684b68117) (w 0xf1c255880508a7 0x16c06280fe88bb 0x4fc09e81db0872 0x16e0f682af0266))) (q (q (w 0x16e02d81730e81 0x4fc07e80c50871 0x7b43ee87410b7a 0x175c110833081ff) (w 0x88434b821c8443 0x5143df88cc8443 0x3fc08182210872 0xd3437781ed00b6)) (q (w 0x60c121836900b7 0x34046881b033a 0x1ec0cd823d0032 0x60433180870426) (w 0x107c1bb805a8443 0x23440d81830442 0x1ec0cd823d001a 0x60433180870426)))))) (q (q (q (q (q (w 0xd343778052801b 0xcb420f837906ee 0x60c108800d05f6 0x360cd8663011a) (w 0x14e38a87570371 0x16e00681830afe 0x12da0dcc1730419 0x3940dc82138e32)) (q (w 0xb4425b41b981aa 0x1444043807f090a 0x12e425a8183011a 0x886331805b011a) (w 0xc2420e83e90ba5 0xa141418257042a 0x1fc0be850f0676 0x6e400680191036))) (q (q (w 0x16c198819b010e 0x198c04685110fea 0x19542db423d8306 0x144429a8045005e) (w 0xbe16f87f510d6 0xf5401785d50a35 0x8f416f841d07d2 0x66c043805b02fa)) (q (w 0x1fd4331808d0a22 0xa6a017c1830442 0x11602d808b08ba 0x60c022802f097d) (w 0x22c25581830706 0x1c6c37880ba805f 0x191c22240458e2a 0xdac022834e80b7)))) (q (q (q (w 0x6040c1800d005e 0x363318019033a 0x42200cc13700b9 0xa6c21f402f8642) (w 0x1fd421285d2808b 0xd425c83e9072a 0x4942b28695086a 0x12fc1d481ed0b56)) (q (w 0xd6006818302fa 0x17639387290121 0x1452045c21505ad 0x6742cb408d859e) (w 0x1592084c4ab001a 0x3408481d383a6 0x5ec01580548213 0x17405f80e10112))) (q (q (w 0x60c2b2802f0172 0x52400680010302 0x35410480350212 0x1040dc402b8336) (w 0x4240a4819b0056 0x174108808a8057 0x174c25f402f8002 0x17421284b880bb)) (q (w 0xeb410b83770fea 0x10741f883e902fa 0x4240a4802f083e 0x66c0c18181001a) (w 0x14d2017c4390e2a 0x1a6c259405d889a 0xd401783170056 0x170414d805a8057))))) (q (q (q (q (w 0xcac048402f8112 0x6040c187f5005e 0x42447c800d0002 0x340e9802b006a) (w 0x35402c880c8057 0x1041978090805f 0xac19680010b2e 0x74c0c0819d001a)) (q (w 0x18e4264402b801a 0x133c2638487099a 0x148201ac5370082 0x14dc01a85350ae2) (w 0x10241a785e31042 0x69c0cc81bf0f92 0xd60c181650842 0xd43a0817301fd))) (q (q (w 0x166a01ac4210082 0x12da02cc035037e 0x16ca02dc8050892 0x16c29185350f42) (w 0x7940eb81330272 0x10842558059006a 0x1661978032806b 0xe443828449066d)) (q (w 0x188432981bd00b2 0x7cc21a8439062e 0xbb4175848480b7 0x3541d4804d08fe) (w 0x16240b3813902a6 0xcbc2e1875e8117 0x155c224808b00a2 0x4e40a983a90746)))) (q (q (q (w 0x1e5c294408b82ce 0x11242e184450aaa 0x10c00385570696 0x6f408681530116) (w 0xea444783a30272 0x16c32981670fe2 0xd633484c1006a 0x1ecc1d482910e7d)) (q (w 0x12da02dc40903e6 0x6fc4364035806a 0x12ac02e84bc8117 0x173c25b808b006a) (w 0x16a01ac0350956 0xab40a6405b82ea 0x22e38e84bc80bb 0x9a2048c2fb083d))) (q (q (w 0x6cc01a40b9837e 0xae01581a281c3 0x12c207fc1bf061e 0x4d431e408b8116) (w 0x4e43eb41098e72 0xae015819e8293 0x72a0a6c2e1081d 0xdec2584165848a)) (q (w 0x60601a829a82f7 0xb20ccc3eb07c1 0x164411402d878e 0x6060c0840a833f) (w 0x1c820dcc3b10acd 0x4ec14b41bd8006 0x796223865e83a7 0xf12110c44f0471)))))))))) (q (q (q (w 0xcc058423988a2 0xe7c2b487788163 0xa6c0ff423d8246 0xfdc0dc41f983f2) (w 0x16e02d829a8373 0x9020f2c3b503c9 0x53426041ff82d2 0x91630a84ac8483)) (q (w 0x1112134c1ed086d 0x16541d182918b5a 0xd0436580e104da 0x20c41c2832b0b22) (w 0x19040dc4297806a 0x12d426084bd0972 0x59c30d820a8373 0xb5e14b85b885a3))) (w 0x1d9a184c2970d1d 0x7cc18f820b07e6 0xc3e01a82970b02 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,807172572689278726433099333704),(5,14026924169),(6,9187320822455002652810),(10,1035927981665935530),(12,7674638262215566803080),(13,109413756493959),(18,1080969473349263407),(21,1121499123901980838),(22,136905372663886),(23,67706930240855147390500897),(24,14027415695),(25,133605495595214),(26,15033966775),(27,1062978719843991756),(30,112710479200404),(32,15033811097),(34,133053792829550),(41,1089994819647266999),(42,1089999767047094464),(43,70730646913560511880224782),(44,16309264599),(45,136355616915585),(46,517972787932618802),(48,62870636662092568835793031),(49,936852637080494216),(50,65289816507427531120648328),(51,134700644655253),(55,98416760938639),(57,1099011914909302966),(69,1080969467443666976),(70,8855400988930277572630),(72,1121523865665241272),(73,117659959230615),(74,136905372737757),(77,117659959230487),(81,1121529913046384852),(83,66800678634040638034854036),(88,22199143316502619494665345939691455377325937598609),(91,128653062004760),(92,136902151168160),(94,12483526811),(95,105563586494497),(100,819720007125975062),(107,8634112124787297796143),(108,1094503917571285213),(109,9003105533261274112029),(111,864776900026572833),(112,12953509966),(113,129206442221745),(114,123155504037921),(115,9150512907648506642489),(116,129204361502862),(118,12953542831),(123,1040445325121503367),(127,1121502422638190758),(130,274751466596794396),(132,133603213631642),(140,549505682912428097),(144,106114617294987),(148,8965964399368870273158),(149,69520134529876093897367686),(151,1062978716488294539),(152,1062978718568767627),(164,133056813293750),(165,15101075613),(166,4464643554371925893176),(167,7600707137191037755430),(173,132503769145519),(176,131951059410991),(177,4722659247084745785361),(178,1117006519927775406),(189,105563586428961),(192,1008911881928704047),(197,9150666047623997079662),(198,105561304514670),(203,571996606812477373198469840918),(204,136905506963666),(207,134156727894237),(213,16309420143),(214,1116998270905163831),(217,1843278),(218,8634112150076467921014),(219,1053966020749254839),(220,9150666050928706699302),(222,8486344547653704138899),(233,136901748506801),(234,120958897053874),(238,842273747041968275),(241,1085484071852146845),(242,549505682576826415),(252,35738154827808),(253,136355213959351),(255,6457081085311338004614),(256,554655172902083273448334229536),(257,8855085744102180618272),(263,1121528813870391501),(265,123158188458017),(269,3837386685927263756335),(270,123160135016604),(271,1974448),(272,8523219982912391184416),(274,963883582908465305),(277,75264524642109967228846280),(278,103366643802266),(279,131957099815024),(280,495454788252196878),(282,136905372786896),(284,302093037066712476841127903264),(285,127008761258150),(286,132506923163787),(288,9150116549094152003640),(290,105565331071033),(292,936859235089506383),(295,846779546229506194),(296,8265006086733238370336),(300,1085497266461343889),(301,8117409653533988520076),(302,8929260077246053302382),(304,129207784546474),(307,1117015865776611502),(308,16376365243),(309,67706930285898837292154912),(311,508965588275159110),(312,136905506652337),(313,463918595744325646),(316,549504033309073455),(317,9150670541882943471783),(320,8523413689380864647334),(323,1040455773166362759),(326,9150454357005060808861),(327,132505379938511),(328,128651451351150),(329,1085496716839944380),(330,116562259992721),(331,136352395354273),(333,1572993),(334,123709286916241),(337,1040432681274704047),(340,7933050312382290796692),(343,554660008826812765283393061000),(344,15839232093),(347,1008923976020402319),(349,102266796204086),(351,16174940349),(352,121506505072786),(354,1080987069696933920),(356,8265118743802991411374),(358,134156257919133),(359,63227824889878),(360,106114617442446),(361,64684246648837511509065798),(363,136355616661687),(370,4464643538427195088921),(371,4482848325663525781442146834940040),(372,96768768565387),(374,544988887132012576),(375,63227824889926),(376,72846488431799445993480224),(377,8302025739450220486801),(378,508960090381090833),(379,8670811988390866698375),(381,136904298930380),(382,123709622419609),(385,9187564045975429062872),(388,136352395387063),(389,932347938948300935),(390,579418810166048820720061988999),(391,136355683770551),(410,121510397894811),(419,1121529911569744025),(427,932341339932188806),(428,136355146326136),(429,12953297041),(431,481939041500487727),(432,129206509346991),(433,7637740269920173834383),(440,1085497268072161446),(446,9150670557827942711496),(449,133056679428283),(450,16644964481),(451,486447588930183215),(452,463901001410535466),(453,1117020814719967377),(454,864776896872423488),(456,1117015867252736089),(457,698125020169953354),(461,8929278087246113333274),(466,129206375235754),(469,136905372631185),(475,15705358447),(476,6899911046515867697290),(481,67078129041473),(483,16712081601),(491,85772108308513),(511,16241320023),(514,9150449853946866901047),(523,123155772473377),(524,136355616964784),(525,75264635291046463315312792),(531,517967289300508701),(532,1053965470590263392),(542,136903694680178),(549,544971292731113504),(553,16107962497),(554,3187015),(555,7637740267719808303162),(556,914334090999971996),(557,213310893555784),(559,7651278950),(561,132506721837198),(562,8560329705974532038743),(563,4464621029226963197977),(564,1116998272919207993),(565,113811735830663),(567,131956832059503),(568,9150404794861318774800),(581,83568722632727),(583,53331817357341),(588,134704335896755),(609,113263389532307),(613,12214788211),(618,1121528811789459601),(619,136353804632183),(624,1085473625686122641),(629,130303940485286),(631,131953878589552),(647,8929233055646141317142),(648,133056343752823),(651,136355683942519),(652,100615582834826),(658,128658297176175),(668,14832836817),(669,131956831797359),(670,4722659247634904252433),(674,133605830647955),(675,436896997308817433),(680,8892262976622337073294),(683,131957100691567),(684,136354878636151),(685,136351656632407),(686,136354878374007),(687,481917598943272974),(693,15772475506),(694,1999019),(695,132506923630800),(697,136905506832562),(698,132506923581642),(700,12684861504),(702,8523328107792261324935),(703,15101305032),(704,14765531296),(705,1040432131049119914),(706,14362787959),(707,106114617442461),(708,12953444512),(709,1040432131183337622),(710,9150593972441799458873),(711,14362271859),(712,16644751479),(713,16644489335),(714,16107815023),(716,136905506881720),(718,106115422896282),(719,103366643826827),(722,136905506963634),(723,1094504467595583658),(726,1917051),(727,136905507012824),(728,16644833409),(729,136355549806721),(732,16174817440),(737,15704998011),(738,16108044399),(739,1761376),(740,1040432130981970062),(741,16309141615),(742,15705161839),(744,14832328853),(748,1117025214578606256),(749,1094503914618151069),(750,788210208870621318),(751,842274297670213779),(752,133605428469948),(754,1053965469784858720),(755,15772238013),(756,4722911482202070384665),(757,517946946456313882),(758,1523835),(760,55616491349509745386061958),(761,9150639008432972570679),(762,544983387358937113),(763,508960090381475872),(764,851250702679736352),(765,69823804902845401987997718),(766,72846488431799445993488416),(767,4722911482202070376473),(769,103366643605651),(770,10470252679),(771,1008923428546789520),(772,132506923581610),(773,4353895502947090317359),(776,435807790605486469834040868919),(777,132506923532405),(779,15906332850),(781,12685009038),(782,1085497268072218825),(783,129758144512189),(784,1117027414004564156),(785,134155184119995),(786,72542375255890531606601760),(788,132506923581627),(790,8929309628392195866825),(791,1040455772629557383),(792,35667370430758769427669039),(794,517967839056322615),(795,9150454358654328242328),(797,1094477526070509718),(799,106115422830746),(800,126457662332999),(801,85765933981746),(802,50583038287901),(803,16242098295),(804,1094498968359362743),(805,995358745406431261),(806,132506923434160),(807,1099011915513651410),(808,1999068),(809,12953518255),(811,106115489947808),(814,576527830432210991),(815,576527830633791591),(819,128655142740079),(821,4722911471757045268505),(822,702628616106106930),(823,1058456975657287850),(827,1089973376754573478),(831,1044962121035997319),(832,9150666051479267770566),(834,121506437742674),(835,136905507045596),(836,12550643851),(837,549489737040617501),(840,132506990280809),(841,15839494315),(842,1121528814205984976),(844,101167352135815),(846,116560246309013),(850,576527829895405623),(851,1080930988697854031),(856,12550815898),(857,133605831123122),(858,70376663900239),(859,16712098012),(860,106114617417881),(861,1099011914909532372),(862,8670811983992216232071),(866,576527830633791543),(868,129757137608891),(870,549504033108009025),(871,6604483882421530288210),(873,792729753094414482),(875,1094498968694833299),(877,106115422879904),(878,12483518599),(880,136903963279560),(881,63228093284426),(883,1062978719844114637),(884,15772385437),(886,132506990543037),(887,15772434619),(888,14832697501),(890,15839494321),(892,132506923581646),(893,132506990542993),(894,1085494518957662409),(895,8375371313497647243314),(897,1121523315976626377),(899,132506990485680),(900,133605831139541),(901,508960090113040416),(902,136902151168176),(904,9150620988538381877358),(905,9150666051479267909830),(906,15772385467),(907,846779546028187787),(908,105563317608481),(909,15772115098),(910,508942495779250208),(911,1094477526137757831),(913,1679517),(914,132505379938449),(915,136903762043084),(916,136903761952921),(917,1121502421899804825),(918,15772385482),(919,128655746359360),(920,1089974476467519658),(921,70376462598231),(922,842273746773524627),(923,1085497268139327633),(925,6493974576207536177288),(927,16376537276),(928,106115422945456),(929,8966153550553824026798),(930,133606434889911),(931,134156258058449),(933,8966135550998922846354),(934,132506923434129),(936,121510599155912),(938,106115422748817),(939,16175038651),(940,16175038621),(941,16174522461),(947,16376103089),(948,55616380669045303061651592),(950,128655075270710),(951,1116992773347090489),(952,134156593750204),(953,4722803379867624931353),(957,16174940336),(958,105563586043937),(959,1085496717980844236),(960,11745411214),(961,1085463728604979342),(962,132506990543023),(963,1117025214511497391),(964,8117414157133615882380),(965,1802417),(966,103366643761299),(968,128656685629466),(969,102816082608270),(971,1094498968694874259),(972,8596714223584733315110),(974,1117025214578606255),(975,9150449852304847995030),(976,132506990379184),(977,8966135548799832473746),(980,8523413684433464967302),(981,16242262139),(984,752164363649351735),(985,16174678173),(989,131957100494959),(990,113259361722383),(992,128656685924470),(994,103366643810479),(996,136355684114619),(997,136355684122812),(998,4722803382616336891921),(999,132506923376816),(1000,1094503917571063974),(1001,1094503917638443174),(1002,132506923540685),(1003,133053457809578),(1004,136355616964783),(1005,15772434607),(1007,1094505016411701426),(1008,968374537145409671),(1009,136905507045564),(1010,129756399468732),(1011,123158188490785),(1012,132506923581615),(1014,1121530463741853880),(1016,15906234534),(1017,117660160565367),(1018,1982587),(1019,131955220553809),(1020,16174686224),(1021,1121528814205984944),(1022,105563586043992),(1025,132506789265527),(1029,70126220825183748526301198),(1030,123158188392481),(1035,9150454358654328373400),(1036,114912791191690),(1040,1117024664487215270),(1042,1121530463808970936),(1044,85772310077578),(1045,8265136729060617158800),(1049,136355684163772),(1056,136905372786877),(1057,1094478076094898346),(1071,4722911471757045719072),(1072,16309346410),(1074,9187564043226314096814),(1076,103366643802259),(1077,128658296397871),(1078,16174817464),(1079,136905507012792),(1087,10469466139),(1088,9150620988537844391975),(1093,1099011913835569335),(1094,50582501416986),(1095,130307631538351),(1096,1067467471634702478),(1100,1085497267669303441),(1101,1094498968627724434),(1102,136905506914492),(1104,9150548930944343949422),(1108,136905507086556),(1111,576527830432407599),(1112,481935742965604378),(1113,15772238001),(1114,576525630872313915),(1121,12953321617),(1127,932341891634348167),(1131,126457662529583),(1133,102816082436238),(1134,72543150055144583219036192),(1137,3570063135776119052114335925764128),(1139,128657893843040),(1140,15905710127),(1146,128656685883470),(1149,614073270923579871696223854624),(1153,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc242e1865d01c1 0xcac16b83850b22 0x79425c437b806a 0x13042f684bd10c2) (w 0xe04187830905ae 0x162425541e586f6 0x81a0f2c29703ca 0x6fc0f9867704e2)) (q (w 0x53a07fc1e501fe 0xf040ac826d01f6 0x41c05c80e10956 0x6fc32980ff03ca) (w 0xd40f2870d03ca 0x12e420184b4806b 0x38639280508173 0x223207dc13b043d))) (q (q (w 0x12bc43f824d063a 0x12cc25b84bb0936 0x130207fc32b065e 0x53e25b85b10cd6) (w 0x17dc0a788a90979 0x126c18e84b3096e 0x121425b83d7096e 0x53e02c832b065e)) (q (w 0x5ac1e688190729 0x6fe1cf8123047a 0x34a0f2c32f0b95 0x8f606080bd0052) (w 0x1c641eb81e70c6d 0xbac38541e781aa 0x2dc1ac822f11ea 0x88c38982dc816f)))) (q (q (q (w 0x164328821707be 0xbac36288dc845f 0x9bc24b42978982 0x4a2137c495091a) (w 0xa5c13742d783de 0x8bc10886810432 0xcac19785b3016e 0x61c0c1808f03ca)) (q (w 0x1c2402c86ef0eae 0xb7205bc18303ce 0x10720f3c3e10826 0x7140f382d507be) (w 0x23c1b287a901da 0x662047c1870306 0x23e05b808f05b2 0x7b421c813f0f89))) (q (q (w 0x23c195804100b2 0x1302047c32b096e 0x2de0c881b1113a 0x7ac05b889d0b25) (w 0x41c242814f095a 0xa1c114804106d6 0xcac0be8183011e 0x7b40ea408f80b2)) (q (w 0x23e02c808f030f 0xd42c582670341 0x62e1ba818a8323 0xce415484690401) (w 0x1c940e387e70202 0x77c15f81f3050a 0xeb402d807d0872 0x62c10b86810e46))))) (q (q (q (q (w 0xcac16c8365096e 0xb6c0c885ad0b26 0x187c21c405b8656 0xacc2d2805b0746) (w 0x1c240f2805907ce 0x1264328405b811e 0x1f602d808f00b2 0xeb4410819d045d)) (q (w 0x1040a7418b8752 0x4d409d85830656 0xfac0c5843903ee 0xf8402d870900b2) (w 0x3ec21c418b80fa 0x85c1f583ad1042 0xf8438480590476 0x38430d40fb80fa))) (q (q (w 0xe9c21c8115057e 0xb12070c6fd042e 0x10e40f981998fce 0x384117803d075a) (w 0xcac19783eb01f6 0xc1f0870900b2 0x1b40348545000a 0x23c03e818b0f46)) (q (w 0x48c00a403d80b6 0x40c06980fe80b7 0xcac09e813b02ee 0x10403d803500b2) (w 0xf9a036c32b02d6 0x1b5a03ec19d05b6 0x392034c07b00d2 0xea437a407b8082)))) (q (q (q (w 0x16403983eb0832 0x1a1c2ec408f807a 0x1c2402c83a900da 0x1b60478797007a) (w 0x12cc25d8387095d 0xcbc0fb8198811f 0x8c2070c0350656 0x12cc25b84bb0fee)) (q (w 0x35406787e681f7 0x1b7406880fe827b 0x54c020811700d2 0x4e401e87090656) (w 0x38421c813f028a 0x3ea034c05900da 0xfc195832f03ca 0x1043cf40d180da))) (q (q (w 0xcac068815300d2 0x10e409f8139006a 0x16435b806d01c2 0x13ac04784aa80d3) (w 0xe6409f806900fa 0xcbc02c80e10872 0x16cc388406980da 0xfac0f285c3007a)) (q (w 0x1a4036832b00e6 0x1b612284c080d3 0xda03ec40509a1 0x1a4a047c32f0746) (w 0x16404782610742 0x16435b406980d2 0x121423384bc811f 0x12dc25c84ad0982)))))) (q (q (q (q (q (w 0x124c305848881a3 0x3ee3b6844481c3 0x3ec25c810b016d 0x157414d846901c2) (w 0x1c540f684ab0e82 0x61c0be81830392 0x5205bc0410f16 0x47c0c18439027e)) (q (w 0x23c05b818703da 0x164195803d00d2 0x98c12a403d83ca 0xa60a28029072a) (w 0xf402c83dd04d1 0x1ea034c059030e 0x1ee06a835b0b0e 0x294111809d05b9))) (q (q (w 0xd2c10382170392 0xeb409f83db07de 0x10e421b889d0746 0x16401a81f30b02) (w 0x464260408f807a 0x1adc2f684b10b26 0x23c03481e500b2 0x12bc1af8860813b)) (q (w 0xd2c15184ab0966 0x2961a283a3027e 0x29421c81f7029d 0x16435b81cb065e) (w 0x162c1ee8432814b 0xcac0208059111e 0x27c03140b78112 0x1c02880750142)))) (q (q (q (w 0x4ec30d812f0062 0x2f421c81a10fc2 0x1ba41d183dd07b6 0x2dc1a586510e5a) (w 0x27405280410112 0xcac1978069011e 0x1da2018c03d00b2 0x8f4066403d810a)) (q (w 0x16601887f480a3 0x162a031c36302ad 0xd141a683d902fa 0x37423c406987a6) (w 0x1d606f84a109ee 0x2261d185e70fc5 0x23e24281bb0981 0x27624d81e10c85))) (q (q (w 0x27e023801f0e75 0x15fc18083770b5d 0x2182050c0b90b22 0xcb423740a58462) (w 0x12ac04a8786816f 0x2dc19688d70a4a 0x9341ca852e812b 0x2f618980b78496)) (q (w 0x4fc3f1832d0a15 0x4cc05a80bd0276 0xc8c25387f5062e 0x4ec09f87e30f16) (w 0x3361ff818c817b 0x33406ec0350fad 0x4cc04a80bd09e2 0x4ec09f87e30fea))))) (q (q (q (q (w 0x4cc06e40958f16 0x4ec09f87e3031a 0x2f434584f0817b 0x14cc28583b3016e) (w 0x129c04a8303065a 0x1fd419183170266 0x4fc3f183ff0f16 0xc8c24d40958276)) (q (w 0x1e2c04a864b0f16 0x2cc0ed84ae816f 0xc5c09982ad0622 0x4fc3f1878b0fea) (w 0x12d404a80b70276 0x3e42c040958656 0x2f61d48898816f 0x12fc08d87df0729))) (q (q (w 0x1e440e8817d0496 0x27418982ab055a 0x17b432280b503c2 0xc5c24d84af0962) (w 0xcac19684b5013b 0x10b401b40cd8646 0xdb41aa83450d76 0x2c432084b90172)) (q (w 0xc8418f832301b2 0x12d419e8341067e 0xcb42e5857f0656 0x16b40508444806f) (w 0xcac19685cb006e 0x5c405e40378536 0xffc22285950492 0x12cc2bf80370fea)))) (q (q (q (w 0xcac19680cd096a 0x93a01bc29b067e 0x1bc0eb40a18c06 0x17440ec40b183b6) (w 0x322054c0a90d3a 0x1fc050817d0336 0x1943f981a70152 0xa6c03281a70bf2)) (q (w 0x12d404e84b102f6 0xd0418f832b065a 0xde1918037067a 0x15fa032c5af038d) (w 0x286191817b0046 0x25c42187c9036d 0x91c19e80a7083e 0x1409281ed0582))) (q (q (w 0xcac19083410042 0xdc066857f0646 0x19603287d68153 0x70442181fb00a9) (w 0x2a40f6812500ca 0x91c066833d0656 0x15619680370afe 0x7b4434853d0955)) (q (w 0x33414d81a700cb 0x1c011846d0142 0xdc2bf802100aa 0x177c03680648153) (w 0x1c054829b083e 0x33419e846d00aa 0x8401182470142 0x8625880370afe))))))) (q (q (q (q (q (q (w 0x10d425c80a50c41 0x1ef4145813f04e6 0x11b425e81c30416 0x8940f984ab0492) (w 0x15fc2c488c30b72 0xcb401084b50966 0x861a0833f0656 0x7cc10580950c6d)) (q (w 0x8419e8341006a 0x18b42ca8732806f 0x15fc32384bf0f82 0xcfc195832d096a) (w 0x51a02ac0370536 0x1c6c09380e30052 0xa440f6832d0746 0xc8c14d83f9013a))) (q (q (w 0x172c01b832b096a 0x1d1404e4029865a 0x28c1bb81c50696 0xa426085af0b32) (w 0xc7c19684b50afe 0xc8c0108037067a 0x1be2010c32b00aa 0xbca014c525069a)) (q (w 0x218405c4037853a 0x5741e1855f0c8e 0x11b425983c10f7a 0x19635b859080ab) (w 0x12bc2e58861116a 0x16540df85cc812b 0xf0a050c32d013b 0x12d4010809507fe)))) (q (q (q (w 0x15425580a10536 0xcac25884af0bda 0x2e41e14095865a 0x15425580a1012a) (w 0x12bc2f6832d0656 0x200c22240558962 0x17b414d832b079e 0x1540bb8055054e)) (q (w 0x12c42f68278812b 0x191a051c095097a 0xb2c0ca406580ca 0xfc256806d04ea) (w 0x5440a98107021e 0xc54155857302d2 0x542052c861049a 0x1adc0dc810702d2))) (q (q (w 0xcb425984b5014a 0x73c0be809500aa 0x21fc2f681d10236 0x12c424d84af03c2) (w 0x8403280a30956 0x10c28c40a58656 0x1a411085c9017e 0x12b41258397069a)) (q (w 0xe6c15685eb062a 0x46c25580a5097e 0x25425e81d10146 0x21fc2f684b5065a) (w 0x12c424d84af03c2 0xcac010806500aa 0xf0405084aa80ab 0x15619684b300aa))))) (q (q (q (q (w 0x65a034c021016d 0xab401a80690136 0x1a60bf832b096a 0x19403483450c69) (w 0x12fc19584b50042 0x1a601a84ad095e 0xab4010806505a5 0x8405b832b096a)) (q (w 0x1a432084bf006a 0xcb419584b500aa 0x25609f881680d3 0x7cc21c80a1816e) (w 0x84034865107d6 0x28202ac055006a 0x1a60108439006a 0x15401086e90975))) (q (q (w 0xcb425983ff0d6a 0xcac25a80350536 0xd40c640a1895a 0x19425685cb0147) (w 0x284195832d0bda 0x7d431b40658042 0x7d4079889d006a 0x17a429840a18042)) (q (w 0x1fc42558387092a 0x10e41cc8195020e 0x7dc1f481ad0366 0x8432886b70dd2) (w 0x12d4032848b080e 0x154050829b0656 0x173430985fe8143 0x11424284c10b2a)))) (q (q (q (w 0x101c010832d0536 0x28419584b500ca 0x7d40798636814b 0x1940c78055014a) (w 0x2a60c781c4814b 0x2941f883a1042d 0x11205bc0210872 0x8ac29240bd880e)) (q (w 0x2dc1a780bd0f76 0x19419584b5065a 0x154052814b0142 0xddc23780bc816f) (w 0x2dc108809106f2 0xcac25a832d0152 0x1540a580a100ca 0xcb42ca4091814a))) (q (q (w 0x83c17d8302816f 0x10bc05e80b70052 0xcac25a832d0122 0x2940a580a100ca) (w 0x2094014409180aa 0x52c04880a9016e 0x1940508055014a 0x2840a58045065a)) (q (w 0xcac25a8065080e 0x152014c4af00aa 0x51406940458296 0x15a032c3f300f2) (w 0x94142823f1016 0x12ac1a182370f7a 0x1b4c17e8217006e 0x6cc3dd80cf0f12)))))) (q (q (q (q (q (w 0x1ba409f81450272 0xcac19687590e46 0x11402a802901de 0x8421b83ef0872) (w 0x8421c843700ca 0x7dc02a802901de 0x2cc1cd402580aa 0x22743748145019e)) (q (w 0xcac25a832d0872 0x3bc01080250bda 0x1540fb80550052 0x135c14d8290804b) (w 0x61c0c180528053 0xa201bc021004a 0xcac0a4889d00d2 0x1c5419687570f76))) (q (q (w 0x9401081ed0872 0x1742934021806e 0x9628a85330a5a 0xa60a081371085) (w 0x10201bc3250bc1 0x4741c44045802a 0xe74373877e80a7 0x166417d841a80ab)) (q (w 0x15ba02bc3eb068e 0xd410940658526 0xd4196818080d3 0x28623580068123) (w 0x24605080910955 0xc2a050c04f05ed 0x7c0e540a5821a 0x2a601a801d0346)))) (q (q (q (w 0x6d200cc1330031 0x8fc18640b382d6 0x203205bc0010422 0x17423e40bd806a) (w 0x17425d40bf88f6 0x92c1c9405d8972 0x1202064c39703b6 0x12ac29e8477017e)) (q (w 0x18bc28880b3119e 0x69c0be87f5069e 0xa6c0d181a50c76 0x40018091006a) (w 0x17205fc32d017a 0x1d0c34c84bf02fa 0xa6c29e81a7096a 0x17623684ab006a))) (q (q (w 0x172066c74b0a21 0x24405f810d0226 0xcb405e80010006 0xd2c359851080bb) (w 0xf343fd828f01ae 0x7ac0eb81330272 0x1e4c35884ab1052 0x1740098017001a)) (q (w 0x16b400080350536 0x155c2d680a2801b 0xc1a580cd0027 0xaf412d882880bb) (w 0x18ec35882b5066a 0xd3c44581830052 0x19fc317802b082a 0x104081805d0226))))) (q (q (q (q (w 0xc01a800d014a 0x1c7a006c32d0002 0xd4317834f0396 0x14f2014c32d0082) (w 0x12ac020846d011e 0xc04880350536 0x3419680bd0002 0xb3c25f400d814a)) (q (w 0x1760208391096a 0x172051c0350f3d 0x28402080a300fe 0x44c11387d1065a) (w 0xdcc312405d801a 0x44c33f805d0056 0xc04880350536 0x3405080bd0002))) (q (q (w 0x176c05d405d865a 0xe0c00180010212 0x1c7a006c00d00ba 0x1a202ec03502ca) (w 0x22bc25c4069865a 0x1fd42ac80350536 0x19fa02ec05d0956 0x286006805d0716)) (q (w 0x9e43a6808d0a65 0xe443e887f50a2e 0x1fc050832d0052 0x44c113857d0152) (w 0xc04884ab00ba 0xa600680490002 0x4a02ec0b706fd 0x1e0c02e867f0ab2)))) (q (q (q (w 0x124014810d0d7a 0x240c20e4013801a 0xa605780ad01d6 0xc1418382ff0591) (w 0xee4006801f0052 0x70404381a10002 0x1c8c22c401f8026 0x1bbc0f6801904ae)) (q (w 0x12400082950506 0x1fb200cc00f069a 0xcb4157402987e2 0xa414c817700bb) (w 0x6c00780490032 0x3401a871f0056 0x322007c01f0026 0x14cc28a81df024e))) (q (q (w 0x5f438e81fd004a 0x1fd401a829b069a 0xa0a00cc4ab0306 0x85412b805d0022) (w 0xa641d5862902ee 0xd40c1834d0032 0x12400080030122 0x69c006801f00d2)) (q (w 0x962007c013001e 0x972008c1770c2e 0x49c2d6834b1136 0x1ac405d81eb03ae) (w 0x400180350536 0x3400780110a76 0x12ac01a808a8007 0x19fc0158373034e)))))))) (q (q (q (q (q (q (q (w 0x4c03480030226 0x3402488db003e 0x1fd401885ed0007 0x3e21584e8801b) (w 0x192444d80710211 0x186c0de40118306 0x1c1c781dd1086 0xd24006825304fe)) (q (w 0x4e2d680310022 0x1ac0de812d0cdd 0xc400883490306 0x4e00985ad0212) (w 0x1c2cf81430261 0x340c185ad0026 0x4aa006c5ed0fea 0xda2009c001009a))) (q (q (w 0x22c42984019848e 0xc425a401b89e6 0x7e20084bf080e 0x1004012c031097d) (w 0xae136802c8053 0xa4a024c2eb0471 0x12c202ec64d0f9e 0x5ac1514069806a)) (q (w 0x1c605a849c80d7 0x21e16182b907c9 0x22e18c831b08b5 0x1672046c0210661) (w 0x1b2415686850d9e 0x15b409c87ab07d2 0x12fc1ff87d7024e 0x205a048c035096a)))) (q (q (q (w 0xd42b6813307d6 0x74c31b40a183d2 0x28e0f480350416 0xd4364889d0129) (w 0x90425b409583d2 0x135c21a83e9014b 0x82c0d381c3027e 0x840f484b50412)) (q (w 0x29425a40a9806a 0x70c26b81a70042 0x217c25b40a5806a 0x188c39f83170b66) (w 0x7a425a80a507d2 0x70c05480d50042 0x12da052c1c30982 0x1f8c18b85b30406))) (q (q (w 0x1d04436813f0d92 0x2a406a80f5014a 0x296010809103d2 0x1d040b9882b0129) (w 0x28431f80a30042 0x238a04ac091014a 0x874302806f004e 0x1f8c0a28317040a)) (q (w 0x227422980c501fa 0x8431f81c9078e 0x75c05180d5012a 0x7a404880a50142) (w 0x9e01084b7006a 0x1be24880810a1d 0x16c2048c7e50799 0x84229829b078e))))) (q (q (q (q (w 0x21b414685b8812b 0x12fa050c3c7006a 0x5fc33640a384e2 0x2a604a88a0814b) (w 0xd64056c0950889 0x2d601087e6815f 0x1f1402b80410389 0x9a421a813f075a)) (q (w 0x84018802703da 0xccc03d83d68063 0x2de0b6872a80f7 0x12fa05ec2b70081) (w 0xf8c25f40bf8b4e 0x3361a484be8193 0xd3a069c3d307e5 0x25419d40d787a6))) (q (q (w 0x37604a833681b3 0x12fa06fc3eb097d 0x25420840e187de 0x3ae04a840c81c7) (w 0x12fa077c0950671 0x61425f40f387da 0x3f604a81fc81f7 0x12fa07fc3d30699)) (q (w 0x25435241038c76 0x42e1e988328213 0x12fa086c843097d 0xf4c3e541138fc6) (w 0x46e43784be822f 0x14f208ec1ab097d 0x2540b14125812a 0x4ae1e98516824f)))) (q (q (q (w 0x1442096c3d30e61 0x1cc25f412f87a6 0x4c604a865e80e7 0x1f3209bc64f097d) (w 0xcc25f4141812a 0x4a609484be8067 0x23ea06dc0db097d 0x1f4c25f4145812a)) (q (w 0x52604a8772828f 0x12fa0a5c09510bd 0xf4c3fa414f833e 0x55e1e987aa82a3) (w 0x12fa0b1c6b7097d 0x22425f416585ae 0x25604a80b28113 0x12fa01bc037097d))) (q (q (w 0x4425f405780ae 0x21e04384be8023 0x12fa037c3d300dd 0x11c423940318062) (w 0x5ce18e85228167 0x13d20bdc5250159 0xa1407741818282 0x6160a880ac8307)) (q (w 0x52a0c3c3bb0955 0x304067418b863a 0xc5c06e40c18f12 0x239c2f280ac819f) (w 0x5ac09986090042 0xd620c6c4310f42 0x13ea0cbc72f05e2 0x2b41dd853105e2)))))) (q (q (q (q (q (w 0x18243788075032e 0x5ac099861d0956 0x1e84147817702ea 0xccc06f843101c2) (w 0x65c056418d831a 0x39c14480b28333 0x2ce170814d05da 0x2cc27b858d0bf9)) (q (w 0x66e07785228167 0xea42b7809507a1 0xa9439b409586f2 0x9b4209802c833b) (w 0x3aa0cfc5250796 0x5dc40641a187d2 0x1d414f86fa8347 0xea40698217059a))) (q (q (w 0x45a069c0d50b72 0x7dc3f3411783da 0x5dc12c8330834b 0x16e440683a90042) (w 0x6920d5c0d50042 0x1420d2c02103e6 0x181c3f3803b0f12 0x35421d82c7065e)) (q (w 0x14419287e680a3 0x45c3bd870701a6 0x16e41d480250346 0x3540d581a50042) (w 0x7dc1e380b480a3 0x61408940d380a2 0x17412c87fb0a4a 0xf1c069807502ee)))) (q (q (q (w 0x1d61d4801f00a2 0xea426a83790339 0x1441e38075101a 0x5ac43240518042) (w 0x8d404a40758ff6 0x44c0a8801f0de2 0x2563ac81f70752 0x54407f805502f5)) (q (w 0x9b40fb83a90226 0x440c4055805a 0x35c1b888b3022a 0x1fec03a86f102d6) (w 0xb4136809500aa 0xea4089801f031e 0x1ba000c75903ee 0x1c9c39484b501ba))) (q (q (w 0xc5c193800105be 0xea408980210eb2 0x42a000c1f700a2 0x53202ac00103ee) (w 0x239c39784b5035e 0xc8c00f80ad00b2 0x7dc21a83e90872 0x1f64255886b0752)) (q (w 0x86c25a406f8002 0x674286803306da 0x412019c17704b2 0x57409381a900a6) (w 0xcc0a28483024a 0x1404298852b03c6 0x63c3ec84ab00de 0xdc00080c300a2))))) (q (q (q (q (w 0x7dc1d480550872 0x1874142819a8067 0xc8c18b803703c6 0x14e0fb83a90872) (w 0xa140ac844b04a1 0x14c0f1861d0e0e 0xdc00080510066 0x15421c8323062e)) (q (w 0x11ca019c3a903ee 0x14e22584f70302 0x1be225863109f1 0x1bc1df82f109f1) (w 0x14c14783c906da 0xf22029c345017e 0x504286828f0f32 0x148c2418881077e))) (q (q (w 0x2fc1a280530a56 0x5ac09984ab0c12 0xcc02e815902ee 0x4028801f031e) (w 0x10e41918317006e 0x2841d481f700aa 0x3e410e80908003 0xea421c886d0392)) (q (w 0x7cc2dc8175078e 0x38a019c001031e 0x61c056405386da 0x2b2037c16b00ab) (w 0x1392048c151003e 0x1d1c016409581fa 0x1e743f4819f079a 0xef41df84ab02d6)))) (q (q (q (w 0x24407f84b90752 0xfa437f80748123 0x2861d484350216 0x163205fc57f04d5) (w 0xc5c07780bf0afe 0x6bc03840bf831e 0x2fc32883e901d6 0x1c1c142836d0982)) (q (w 0x4ec15f85eb0796 0x5fc05081df1082 0x1441d4818f039a 0x54400f80910002) (w 0xa8410e40a18066 0x210406b80650872 0xea403a83730d2a 0x28403e809480cb))) (q (q (w 0x19408b810b03be 0x14401980910002 0x1432032c18f0752 0x3aa03ac0e701d6) (w 0x2562608091835e 0x58c18b81830799 0x5cc07740a18752 0x3ba061c2850952)) (q (w 0x7c0618091071a 0xdb4019800100a2 0xea41e682850796 0x148c04884f68187) (w 0xea41e5836d0186 0x44a061c033003e 0x622069c3a9057e 0xd2c04380890986))))))) (q (q (q (q (q (q (w 0xb4039832904da 0x37c069853904ca 0x63c06187fb02c6 0x73403280010752) (w 0x1d4059801a805b 0x6e1e4836d039a 0xa0c01f855f0975 0x7c00d818d06ba)) (q (w 0x12ac0bb815900a2 0x1f5418b803302d6 0x9425a83c904be 0x874089826506fa) (w 0x10d4161832900ca 0xea4016813b0872 0x1c200dc18f0002 0xf241b6801b012a))) (q (q (w 0x1940898033003e 0x10d4161832904ca 0xb409d84390002 0x1f407e401b8752) (w 0x4ec3488090805b 0xea43ab843909e6 0x1bc348403f803e 0x13cc27685c30122)) (q (w 0x61c048853080df 0x65c1e480ad06da 0xb0c194826502b6 0xea403781ed086a) (w 0xcc0008051003e 0x1062037c01b007e 0xae43b881370276 0x1bc3ea832901c2)))) (q (q (q (w 0x6c0328001007e 0x13ec3978054807f 0x10d416183290faa 0x13940f6843902b6) (w 0x400f83a9007e 0x13a201fc01b0066 0x44c0f6813b0142 0x1441d4801b007e)) (q (w 0x4ec050401b80ca 0x7b427284e9005a 0xf3414280be805b 0x410e813b03da) (w 0xfa439f83a90866 0xfe02880330036 0xc5c01680db0941 0x28439f83a90866))) (q (q (w 0xfa439f813b007e 0x4028818f0036 0x6e01080650066 0x7c2f981870331) (w 0x5ac3ea803300a2 0xb0c1948265079a 0x421c8021086a 0xea400d81df0226)) (q (w 0x534298402d80ca 0x12d405685e5030e 0x5ac0168025032e 0xca43ea8265079a) (w 0x44c1f482c30042 0x6c0ef8439086a 0x144000803300ca 0x7e2000c3a9003e))))) (q (q (q (q (w 0xf5c25b401b83be 0x261568008803f 0x122016c3af0159 0x12da019c4c1011e) (w 0xb428f403f81de 0xd400084d8805b 0x136408484b48093 0x12428f83af006a)) (q (w 0x14607684290a3a 0xa4214802d0a39 0x124076803509b2 0xefc22f402980a2) (w 0x17b2016c4ab030e 0x3b42574049804e 0x1561b681a080a3 0x45a012c0250661))) (q (q (w 0x322032c39d0ff6 0x16b4066814700aa 0x64c0ca817d020e 0x1d441d2405587f6) (w 0x15b402b834b0486 0x58c0a7811b087a 0x3d405b405781be 0x1c61fc82e480df)) (q (w 0x1d625e82f508d9 0x2b203ec5950159 0x7241064087825e 0x7d4270408982de) (w 0x554025808f8b2a 0x4440ff409182da 0x256047804b0132 0xec425e82990c99)))) (q (q (q (w 0x23c04a84b9076e 0x39400f816d0122 0x26419980d50426 0xa640bc864c811f) (w 0x39425d84b3097a 0xf040c380990426 0xccc04784ab076a 0x11e02385dc811f)) (q (w 0x17c0308039000d 0x11c3be871901aa 0x1fda023c333101a 0x17e25982890ff2) (w 0x3ba01fc32b007d 0xcac25b832f00be 0x4ec09f82b080bf 0x17341ce859480c3))) (q (q (w 0x17e030805e8123 0x1654048801b0f41 0x18626580ac8037 0xeb406b87030dc1) (w 0xfc15883170746 0x12e426081f903be 0x1fdc05683fd07ea 0x164012801b043e)) (q (w 0x17c19584b7065e 0x9401a80608037 0x17340f9805c807f 0x132c03e803f807e) (w 0x9400d84b1006a 0x17c1958059065e 0x1443d887f08037 0x3c40d381610956)))))) (q (q (q (q (q (w 0x15e421c820b040e 0x3bc18b831d0936 0xd4256803f0fee 0xfe25b80250962) (w 0x15b406b841506cd 0x160c08782a30246 0x132c1fa84b90982 0x57c25580ad07fa)) (q (w 0xfc01284bd0b2a 0xcac02c805f0036 0xfd4056401b865e 0x17c10f801a807f) (w 0x4cc09d81da8037 0x1760b587b280a3 0x84c00f835b01c9 0x17e01186f0803f))) (q (q (w 0x1860b481671019 0x1f619588690081 0x20340038169013d 0x24602080d50fce) (w 0x24401a86570259 0x6c197802501aa 0x105a03ec07d0656 0x1f438b87e70eaa)) (q (w 0xcac020801b01aa 0x354030820a80fb 0x2540b4880c812b 0x26600d832b0082) (w 0x254406803b0fcd 0xee195801b0082 0x264042805f05cd 0xec060880d00ee)))) (q (q (q (w 0x1f9c04880d500fa 0xcac00d8041012a 0x8c03c82168077 0xbc065813d04ca) (w 0xe402182e9008e 0x203404c803b000a 0x6c06a80950fce 0x1619580410b8e)) (q (w 0x6c40680430c35 0x8e002832b0082 0x7c420b80430241 0xcac020801b0046) (w 0x2942574023800a 0x3540ef86db03e2 0x1040308035095a 0x20340b48040805f))) (q (q (w 0x9402c8005005e 0xe600d832b065e 0xfd400586ed0d4d 0xbe4260861b0286) (w 0x21403b803d0156 0x8c02080d50122 0xbc40687e70966 0x9402c85c7000a)) (q (w 0x2e00d832b065e 0x9402c809d007d 0x8e197832b0082 0x100425781350c21) (w 0x13040e084ad03d6 0xe400581a70046 0x104002802f0fce 0x164195832f004a))))) (q (q (q (q (w 0x1ec10940058036 0x142e3801b0656 0x2e02580e8800b 0x9a00dc11d0159) (w 0x8640384023800a 0xc409c810c805f 0x12d2018c1ed086a 0x12141718039800a)) (q (w 0xf600283308077 0x12da018c0df0061 0x4ac0c2403b8076 0x8401d403f800a) (w 0x10e1fc80ac8077 0x17f2023c1190961 0x1660a4839d050a 0x52a02fc03b059d))) (q (q (w 0xab4247849b0eb6 0x12bc2588033097a 0x4ac26080350882 0x18601f8039000a) (w 0x17f413b81330729 0xe2032c065073a 0x1cd422b403980be 0x73425d8667030e)) (q (w 0x15d202fc0050006 0x1942fe80ff04ee 0x12f40dd805f073a 0xe403f84b10066) (w 0x1104002812b0662 0x184260803f006a 0x26c01c4033896e 0x17e01384b08073)))) (q (q (q (w 0xce00280330071 0xfc019808f096d 0x164402384c08067 0xcc012800d000a) (w 0x72c035400d806a 0x8e425e802d006a 0x11040dd803b0886 0xe60dd8058805b)) (q (w 0x1425a84bd076e 0x11040dd84430472 0x1304034803b005a 0x2b2006c033001a) (w 0x3425b402d91ce 0x2a4006c0350426 0x20402a4035800a 0xdbc277403f8362))) (q (q (w 0xfc25c80e30002 0x17ea000c1b10076 0x415d403f819a 0x156c01984c1006a) (w 0x6002800d096a 0x12e403883530be9 0x1425a84ad0ad6 0x400680330982)) (q (w 0x17143ac849a806b 0xec06e8317063a 0x342000c0350002 0xe42a38219007e) (w 0xcc04d84c1095a 0x343b78005096a 0xe62ad80ae806b 0x12d401c85ad0085))))))))) (q (q (q (q (q (q (w 0xe601a800d000a 0x89c00e801903c5 0x59401b804f0222 0x12aa00cc49b03de) (w 0x4742fe801911d2 0xedc18e80d9050a 0x9404984c101ba 0x400280330076)) (q (w 0xe401a800d0ede 0x4002805e8033 0xbc01f40018032 0x600084b68033) (w 0x156c05680490425 0x23c002800d096a 0x9c109401d8002 0x147a007c005001e))) (q (q (w 0xefc1d884ab0112 0xbc00c851a805f 0x3c05680d50426 0x7429181b10102) (w 0x12d42ad8001095a 0x3e0198005001a 0xb42f280290425 0x156c000801d001e)) (q (w 0x84002800d096a 0x3cc1474001890a 0x3e002808c801b 0x8cc00484550115) (w 0x12dc06e80d905de 0x163c007826d065a 0xec0028351096a 0x6600280868013)))) (q (q (q (w 0xec425587e90979 0x12e400c83b7077e 0x2600480ff0846 0x401d80cf02c5) (w 0x3c004832d096e 0x2b2000c021003e 0x260a880050b1e 0x9fc371861b0561)) (q (w 0x48c1d183950496 0x1ba424d400f855a 0xb8406e8317063a 0x6625b8005096a) (w 0x199c1b2806d00a5 0x17140b5828104f6 0x1304170801901ae 0x2422180010082))) (q (q (w 0x1425a803d096e 0x1400784b48033 0x3e01e80010082 0x1714015837308c9) (w 0x12d400c800f01ae 0x3e0048005007a 0x104406800b0079 0x2242005c00f0002)) (q (w 0x5c414c82590096 0x203400585c50b9a 0x104004800f01aa 0x8e425e40098002) (w 0x102005c4b100da 0x2407f80010fb6 0x140048086801f 0x3c1db800f02ae))))) (q (q (q (q (w 0x105a004c0210012 0x126a007c0010d72 0x12dc35c84af084e 0x1040028009096a) (w 0x1400480270002 0x9f423140098042 0x64200cc23506e6 0x13400380fb0106)) (q (w 0x43c004846b0f02 0x1ca00ec0010082 0x4e41a58785001a 0x1040b5804500b6) (w 0x1ff2006c0090002 0x7e25b84c105c2 0x76004801d0049 0x7c00e805d0015))) (q (q (w 0x16442f680010082 0x1425a84c105c2 0x474098400b896e 0x10400584b90fb2) (w 0x13042f680090002 0x2f42a8801a8017 0x2c06a80b5101a 0x9400280010b22)) (q (w 0x1b32005c5ed0012 0x4ec051401b8b0a 0x2400081c10546 0x1400c811d0036) (w 0x12c401280010082 0x2400585ed096e 0x140e080568033 0x1b3200dc0090002)))) (q (q (q (w 0x2e400d800d023a 0x12c401280050032 0x2400585ed096e 0x3c05e82d08017) (w 0x4020800501aa 0x13040c5849a801b 0x402084b70d72 0x2c0068005096a)) (q (w 0x6635c8000801f 0x12dc18e83c700e9 0x3c03780190936 0x4020800b001a) (w 0x1e0404183568017 0x1408780030206 0x17c2001c0090002 0x236c3b380670202))) (q (q (w 0x2c40a9822d012e 0x47c0f680f70f1a 0x940018005038e 0x402080090016) (w 0x7ac07b81288007 0x940018009023e 0x2c00080410012 0x3600480308007)) (q (w 0xd2a001c00b0006 0x14008810d06c2 0x2ea002c11f0012 0x54028813b10d2) (w 0x9408f80050026 0x2c00080410012 0x314053400f8006 0x43918439018e)))))) (q (q (w 0x1c031801703d6 0x7ac434822d038e 0x1400a813f0d12 0xc007811f004a) (w 0x2400080410016 0x2c011800b001a 0x42 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h79 h84 h86 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1631 u31 31) u160 160),(R u63 Z3031 63),(R u65 Z24 65)⟩,⟨Z522,(R u111 Z2002 111),Z3915,Z522⟩,⟨(R Z827 u79 79),Z2266,Z4077,(R Z827 u79 79)⟩,⟨Z1273,Z2700,Z1273,Z1273⟩⟩,⟨⟨Z176,Z1779,(R u63 Z3135 63),Z176⟩,⟨Z605,Z2054,Z3952,Z605⟩,⟨(R u86 Z1052 86),(R u126 Z2369 126),Z4138,(R u86 Z1052 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u126 Z2787 126),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z310,(R u98 Z1838 98),(R u63 Z3238 63),Z310⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2157 98),(R (R Z3979 u15 15) u79 79),(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u111 Z2465 111),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1430,(R u63 Z2826 63),Z1430,Z1430⟩⟩,⟨⟨Z404,(R u98 Z1937 98),Z3800,Z404⟩,⟨Z793,Z2229,Z4047,Z793⟩,⟨Z1192,Z2630,Z1192,Z1192⟩,⟨Z1503,(R (R Z2959 u123 123) u125 125),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1655 u95 95) u128 128),Z3071,(R u1 Z103 1)⟩,⟨Z548,Z2020,Z3923,Z548⟩,⟨Z924,Z2271,Z4110,Z924⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2726 u181 181),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z225 65),Z1792,(R u63 Z3139 63),(R u65 Z225 65)⟩,⟨Z613,Z2059,Z3959,Z613⟩,⟨(R u86 Z1059 86),(R Z2377 u109 109),Z4155,(R u86 Z1059 86)⟩,⟨Z1395,(R u126 (R u86 Z2794 86) 126),Z1395,Z1395⟩⟩,⟨⟨Z333,Z1850,(R u63 Z3270 63),Z333⟩,⟨Z713,Z2166,Z4028,Z713⟩,⟨Z1129,Z2525,Z1129,Z1129⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z2906 u119 119) u128 128),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1949 98),Z3895,(R u65 Z440 65)⟩,⟨Z797,Z2241,Z4056,Z797⟩,⟨(R u86 Z1211 86),(R (R Z2645 u119 119) u123 123),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u126 Z1530 126),Z2965,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1735 98),(R Z3096 u188 188),(R u65 Z118 65)⟩,⟨(R Z560 u79 79),Z2041,Z3931,(R Z560 u79 79)⟩,⟨Z962,(R (R (R u45 Z2299 45) u47 47) u173 173),Z4118,Z962⟩,⟨(R (R Z1363 u31 31) u155 155),(R (R Z2747 u119 119) u125 125),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1798 u97 97),(R u126 Z3222 126),(R u65 Z233 65)⟩,⟨Z617,Z2100,(R (R Z3966 u15 15) u79 79),Z617⟩,⟨Z1069,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4160,Z1069⟩,⟨Z1404,(R u63 Z2811 63),Z1404,Z1404⟩⟩,⟨⟨(R Z348 u79 79),Z1882,(R u63 Z3274 63),(R Z348 u79 79)⟩,⟨Z722,(R (R Z2195 u47 47) u171 171),Z4034,Z722⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u157 157),(R Z2911 u128 128),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1982 u47 47) u167 167),Z3901,(R u65 Z450 65)⟩,⟨Z817,Z2254,Z4062,Z817⟩,⟨Z1218,(R Z2673 u50 50),Z1218,Z1218⟩,⟨(R u86 Z1540 86),(R u126 Z3003 126),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1746,(R (R Z3118 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z565,Z2047,Z3938,Z565⟩,⟨(R (R Z967 u81 81) u84 84),(R u45 Z2330 45),Z4122,(R (R Z967 u81 81) u84 84)⟩,⟨Z1369,Z2753,Z1369,Z1369⟩⟩,⟨⟨Z275,(R u98 Z1827 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z275⟩,⟨Z652,(R u98 Z2148 98),(R (R Z3975 u15 15) u79 79),Z652⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2459 u47 47) u176 176),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1412,(R u63 Z2820 63),Z1412,Z1412⟩⟩,⟨⟨Z400,Z1905,Z3602,Z400⟩,⟨Z789,(R u111 Z2207 111),Z4041,Z789⟩,⟨Z1182,(R Z2619 u179 179),Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2938 u185 185),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z498,Z1988,Z3909,Z498⟩,⟨Z822,Z2259,Z4073,Z822⟩,⟨Z1228,Z2690,Z1228,Z1228⟩,⟨Z1606,(R u63 Z3024 63),Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1643,(R u63 Z3035 63),(R u65 Z25 65)⟩,⟨Z541,(R Z2007 u119 119),Z3916,Z541⟩,⟨(R Z828 u79 79),Z2267,Z4105,(R Z828 u79 79)⟩,⟨Z1274,(R Z2721 u181 181),Z1274,Z1274⟩⟩,⟨⟨Z185,Z1780,(R u63 (R u45 Z3136 45) 63),Z185⟩,⟨Z608,Z2055,Z3955,Z608⟩,⟨(R u86 Z1053 86),(R u126 Z2371 126),Z4139,(R u86 Z1053 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u126 (R u86 Z2788 86) 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u98 Z1839 98),(R u63 Z3241 63),Z329⟩,⟨Z671,(R u98 Z2160 98),Z4019,Z671⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2487 u128 128),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1439,Z2859,Z1439,Z1439⟩⟩,⟨⟨Z405,(R u98 Z1938 98),Z3817,Z405⟩,⟨Z794,Z2230,Z4048,Z794⟩,⟨Z1199,Z2636,Z1199,Z1199⟩,⟨(R (R Z1525 u22 22) u62 62),(R (R Z2960 u123 123) u125 125),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1656 u95 95) u128 128),(R Z3092 u188 188),(R u65 Z115 65)⟩,⟨Z554,Z2021,Z3925,Z554⟩,⟨Z935,Z2275,Z4111,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),Z2732,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1794 u97 97),(R u63 (R u45 Z3140 45) 63),(R u65 Z227 65)⟩,⟨Z614,Z2064,(R (R Z3963 u15 15) u79 79),Z614⟩,⟨Z1063,(R u127 (R u111 Z2414 111) 127),Z4156,Z1063⟩,⟨Z1399,(R u86 Z2795 86),Z1399,Z1399⟩⟩,⟨⟨Z336,Z1852,(R u63 Z3271 63),Z336⟩,⟨Z718,Z2185,Z4029,Z718⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z2907 u119 119) u128 128),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z443 65),Z1955,Z3896,(R u65 Z443 65)⟩,⟨Z814,Z2242,Z4059,Z814⟩,⟨(R u86 Z1212 86),(R (R Z2646 u119 119) u123 123),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u86 Z1534 86),(R u126 Z2992 126),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1736 98),Z3111,(R u65 Z125 65)⟩,⟨(R Z561 u79 79),Z2043,Z3934,(R Z561 u79 79)⟩,⟨Z963,(R (R (R u45 Z2300 45) u47 47) u173 173),Z4119,Z963⟩,⟨(R (R Z1364 u31 31) u155 155),(R (R Z2748 u119 119) u125 125),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1800 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z237 65)⟩,⟨Z618,Z2106,(R (R Z3969 u15 15) u79 79),Z618⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2435,Z4162,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1406,(R u63 Z2814 63),Z1406,Z1406⟩⟩,⟨⟨(R Z352 u79 79),Z1894,Z3328,(R Z352 u79 79)⟩,⟨Z723,(R (R Z2196 u47 47) u171 171),Z4035,Z723⟩,⟨(R (R Z1179 u95 95) u119 119),Z2613,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1479,Z2912,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1983 u47 47) u167 167),Z3903,(R u65 Z452 65)⟩,⟨Z819,Z2255,Z4063,Z819⟩,⟨(R u86 Z1222 86),Z2678,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R (R Z3015 u90 90) u114 114),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1763,(R (R Z3119 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z585,Z2051,(R (R Z3940 u15 15) u79 79),Z585⟩,⟨Z1023,(R u45 Z2331 45),Z4135,Z1023⟩,⟨Z1370,(R (R (R Z2779 u22 22) u50 50) u62 62),Z1370,Z1370⟩⟩,⟨⟨(R u86 Z287 86),(R u98 Z1828 98),(R (R u126 Z3229 126) u128 128),(R u86 Z287 86)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z2151 98),(R (R Z3976 u15 15) u79 79),(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2460 u47 47) u176 176),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1413,(R u63 Z2821 63),Z1413,Z1413⟩⟩,⟨⟨Z401,(R u34 Z1911 34),Z3632,Z401⟩,⟨Z790,(R u111 Z2209 111),Z4044,Z790⟩,⟨Z1187,(R Z2620 u179 179),Z1187,Z1187⟩,⟨(R (R Z1497 u95 95) u125 125),Z2946,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u111 Z1989 111),Z3912,(R (R Z509 u66 66) u90 90)⟩,⟨Z823,Z2261,Z4074,Z823⟩,⟨(R Z1233 u84 84),(R (R Z2696 u84 84) u114 114),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z1628 u31 31) u160 160),(R u63 Z3025 63),(R (R Z1628 u31 31) u160 160),(R (R Z1628 u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1649,(R u63 Z3036 63),(R u65 Z28 65)⟩,⟨Z542,Z2011,(R (R Z3919 u15 15) u79 79),Z542⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2268,Z4108,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1277,(R Z2722 u181 181),Z1277,Z1277⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1789,(R u63 Z3137 63),(R (R Z190 u66 66) u84 84)⟩,⟨Z610,Z2056,Z3957,Z610⟩,⟨(R u86 Z1057 86),(R u126 Z2374 126),Z4153,(R u86 Z1057 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u86 Z2789 86),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z330,(R u98 Z1840 98),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z330⟩,⟨Z701,(R u98 Z2161 98),Z4022,Z701⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2488,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),Z2869,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1942 98),Z3823,(R u65 Z434 65)⟩,⟨Z795,Z2233,Z4050,Z795⟩,⟨Z1202,(R (R Z2641 u119 119) u123 123),Z1202,Z1202⟩,⟨(R u86 Z1528 86),(R (R Z2961 u123 123) u125 125),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1657 u95 95) u128 128),(R Z3093 u188 188),(R u65 Z116 65)⟩,⟨Z558,Z2031,Z3928,Z558⟩,⟨Z960,(R u45 Z2284 45),Z4112,Z960⟩,⟨(R (R Z1286 u81 81) u90 90),Z2736,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1795 u97 97),(R u126 Z3220 126),(R u65 Z231 65)⟩,⟨Z615,(R u45 Z2076 45),(R (R Z3964 u15 15) u79 79),Z615⟩,⟨Z1064,(R u127 (R u111 Z2416 111) 127),Z4158,Z1064⟩,⟨Z1400,(R u126 (R u86 Z2799 86) 126),Z1400,Z1400⟩⟩,⟨⟨Z342,(R u45 Z1866 45),(R u63 Z3272 63),Z342⟩,⟨Z720,(R (R Z2191 u47 47) u171 171),Z4030,Z720⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨Z1447,(R (R Z2909 u119 119) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z446 65),Z1958,(R (R Z3897 u15 15) u79 79),(R u65 Z446 65)⟩,⟨Z815,Z2252,Z4060,Z815⟩,⟨Z1216,Z2647,Z1216,Z1216⟩,⟨(R u126 (R u86 Z1535 86) 126),Z2994,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),Z3112,(R u65 Z126 65)⟩,⟨(R Z563 u79 79),Z2044,Z3935,(R Z563 u79 79)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R u45 Z2302 45) u47 47) u173 173),Z4120,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z2750 u119 119) u125 125),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1802 34),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z238 65)⟩,⟨(R u45 Z628 45),(R (R Z2112 u97 97) u109 109),(R (R Z3970 u15 15) u79 79),(R u45 Z628 45)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2456 u47 47) u176 176),Z4163,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1407,(R u63 Z2815 63),Z1407,Z1407⟩⟩,⟨⟨(R Z378 u136 136),(R (R Z1900 u97 97) u109 109),Z3493,(R Z378 u136 136)⟩,⟨Z777,(R u111 Z2197 111),Z4038,Z777⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2615 u179 179),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,(R Z2934 u185 185),Z1490,Z1490⟩⟩,⟨⟨Z455,(R (R Z1984 u47 47) u167 167),Z3906,Z455⟩,⟨Z820,Z2257,Z4067,Z820⟩,⟨(R u86 Z1223 86),Z2679,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u126 Z1542 126),(R u63 Z3019 63),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨Z139,(R Z1769 u33 33),(R (R Z3120 u123 123) u128 128),Z139⟩,⟨Z597,Z2052,Z3946,Z597⟩,⟨Z1038,(R u45 Z2333 45),Z4136,Z1038⟩,⟨Z1381,(R u126 Z2781 126),Z1381,Z1381⟩⟩,⟨⟨(R u86 Z293 86),(R u98 Z1836 98),(R u63 Z3234 63),(R u86 Z293 86)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z2152 98),(R (R Z3977 u15 15) u79 79),(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u111 Z2462 111),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1426,(R u63 Z2823 63),Z1426,Z1426⟩⟩,⟨⟨Z402,(R u98 Z1932 98),Z3641,Z402⟩,⟨Z791,(R Z2220 u123 123),Z4045,Z791⟩,⟨Z1190,Z2623,Z1190,Z1190⟩,⟨(R (R Z1499 u95 95) u125 125),Z2947,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u111 Z1993 111),Z3913,(R (R Z510 u66 66) u90 90)⟩,⟨(R Z825 u79 79),Z2262,Z4075,(R Z825 u79 79)⟩,⟨Z1235,(R (R Z2697 u84 84) u114 114),Z1235,Z1235⟩,⟨(R (R Z1629 u31 31) u160 160),(R u63 Z3029 63),(R (R Z1629 u31 31) u160 160),(R (R Z1629 u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1654 u95 95) u128 128),(R u63 Z3037 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z546,Z2019,Z3922,Z546⟩,⟨Z917,Z2269,Z4109,Z917⟩,⟨Z1280,(R Z2724 u181 181),Z1280,Z1280⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1791,(R u63 (R u45 Z3138 45) 63),(R (R Z191 u66 66) u84 84)⟩,⟨Z612,Z2057,Z3958,Z612⟩,⟨(R u86 Z1058 86),(R u126 Z2375 126),Z4154,(R u86 Z1058 86)⟩,⟨Z1394,(R u126 Z2793 126),Z1394,Z1394⟩⟩,⟨⟨Z332,(R u98 Z1841 98),(R u63 Z3269 63),Z332⟩,⟨Z704,(R u98 Z2163 98),Z4025,Z704⟩,⟨(R u86 Z1126 86),Z2499,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2897,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1948 98),Z3866,(R u65 Z437 65)⟩,⟨Z796,Z2236,Z4053,Z796⟩,⟨(R u86 Z1210 86),(R (R Z2642 u119 119) u123 123),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1529,(R (R Z2964 u123 123) u125 125),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3094 u188 188),(R u65 Z117 65)⟩,⟨(R Z559 u79 79),Z2040,Z3929,(R Z559 u79 79)⟩,⟨Z961,(R (R (R u45 Z2297 45) u47 47) u173 173),Z4115,Z961⟩,⟨Z1341,Z2745,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R Z1796 u97 97),(R u126 Z3221 126),(R u65 Z232 65)⟩,⟨Z616,Z2093,(R (R Z3965 u15 15) u79 79),Z616⟩,⟨Z1065,(R u127 (R u111 Z2425 111) 127),Z4159,Z1065⟩,⟨Z1401,(R u63 Z2808 63),Z1401,Z1401⟩⟩,⟨⟨Z345,Z1881,(R u63 Z3273 63),Z345⟩,⟨Z721,(R (R Z2193 u47 47) u171 171),Z4032,Z721⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1470 u31 31) u157 157),(R (R Z2910 u119 119) u128 128),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1979 u47 47) u167 167),Z3900,(R u65 Z449 65)⟩,⟨Z816,Z2253,Z4061,Z816⟩,⟨Z1217,Z2652,Z1217,Z1217⟩,⟨(R u126 Z1536 126),(R u126 Z2997 126),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3117,(R u65 Z128 65)⟩,⟨(R Z564 u79 79),Z2045,Z3936,(R Z564 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),Z2329,Z4121,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2752 u119 119) u125 125),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1826 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u65 Z239 65)⟩,⟨Z650,(R (R Z2115 u97 97) u109 109),(R (R Z3972 u15 15) u79 79),Z650⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2458 u47 47) u176 176),Z4165,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1411,(R u63 Z2817 63),Z1411,Z1411⟩⟩,⟨⟨Z386,(R (R Z1903 u97 97) u109 109),Z3496,Z386⟩,⟨Z788,(R u111 Z2203 111),Z4039,Z788⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2616 u179 179),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2935 u185 185),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z486,(R u111 Z1986 111),Z3907,Z486⟩,⟨Z821,Z2258,Z4070,Z821⟩,⟨(R u86 Z1224 86),Z2681,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R u63 Z3023 63),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩⟩⟩,⟨⟨⟨Z172,Z1778,(R (R Z3122 u123 123) u128 128),Z172⟩,⟨Z603,Z2053,Z3949,Z603⟩,⟨(R u86 Z1051 86),(R u126 Z2367 126),Z4137,(R u86 Z1051 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u86 Z2783 86),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u98 Z1837 98),(R u63 Z3237 63),Z300⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2154 98),(R (R Z3978 u15 15) u79 79),(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u111 Z2463 111),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1427,(R u63 Z2824 63),Z1427,Z1427⟩⟩,⟨⟨Z403,(R u98 Z1936 98),Z3642,Z403⟩,⟨Z792,Z2223,Z4046,Z792⟩,⟨Z1191,Z2624,Z1191,Z1191⟩,⟨Z1500,Z2948,Z1500,Z1500⟩⟩,⟨⟨Z512,(R u111 Z1999 111),Z3914,Z512⟩,⟨(R Z826 u79 79),Z2265,Z4076,(R Z826 u79 79)⟩,⟨Z1248,(R (R Z2699 u84 84) u114 114),Z1248,Z1248⟩,⟨(R (R Z1630 u31 31) u160 160),(R u63 Z3030 63),(R (R Z1630 u31 31) u160 160),(R (R Z1630 u31 31) u160 160)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
