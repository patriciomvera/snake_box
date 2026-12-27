import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2456187 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225878470707) (lf 8265118743802991411352) (lf 133051108442136)) (node (lf 13892706439) (lf 106115557187741) (lf 136905372803303) (lf 133053792796736)) (node (lf 972878684850667668) (lf 14027399305) (lf 13724918087123332661300) (lf 972878684850667668)) (node (lf 15503515783) (lf 8855378520966094717072) (lf 1007727) (lf 15503515783))) (node (node (lf 13355835527) (lf 16443187381) (lf 123709890863261) (lf 1335350)) (node (lf 936845489248256140) (lf 4228341815) (lf 16175177933) (lf 131955220676686)) (node (lf 86322065875085) (lf 14832771277) (lf 7986896951) (lf 86322065875085)) (node (lf 58827831861259) (lf 14832804051) (lf 8657969217) (lf 58827831861259))) (node (node (lf 5033287691) (lf 136902151184565) (lf 4722803383716721328160) (lf 12482723894)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 16040911055) (lf 126458870415456)) (node (lf 1261718) (lf 131405532717255) (lf 1121530463204868280) (lf 1261718)) (node (lf 11879669903) (lf 119311441649815) (lf 3309941) (lf 11879669903))) (node (node (lf 112711552966797) (lf 4501284809600976371738) (lf 4353927054535982596166) (lf 117660227125306)) (node (lf 14429642887) (lf 118210990497927) (lf 1085497268139327664) (lf 136355683172466)) (node (lf 811043) (lf 132505178595533) (lf 16846135485) (lf 811043)) (node (lf 16174686381) (lf 136903762043093) (lf 131951059927056) (lf 16174686381)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 4501428942933745877018) (lf 102265050841116)) (node (lf 9346855575561) (lf 12685107373) (lf 136904835915945) (lf 737347)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 16443662517) (lf 50031738724379)) (node (lf 11879653543) (lf 63228026183699) (lf 974943) (lf 11879653543))) (node (node (lf 13745036271623) (lf 34638307680295) (lf 1008927826794610844) (lf 13825761358)) (node (lf 5570224147) (lf 4722659250934311682080) (lf 131957301805228) (lf 123159664394326)) (node (lf 121506572230797) (lf 14832738445) (lf 70926621122617) (lf 121506572230797)) (node (lf 837764100167843978) (lf 16443449557) (lf 3293443) (lf 837764100167843978))) (node (node (lf 11476787339) (lf 136902151184537) (lf 123709823844560) (lf 14362001462)) (node (lf 810733705035423890) (lf 14228750536) (lf 62129856716849) (lf 136354475212896)) (node (lf 18143888220177) (lf 936862535504150670) (lf 8255332411) (lf 18143888220177)) (node (lf 16040468623) (lf 118761685926038) (lf 85771570872336) (lf 16040468623))) (node (node (lf 43431850270731) (lf 102816351084699) (lf 128108608643271) (lf 12483117114)) (node (lf 3246771085906328846344) (lf 127008023044231) (lf 4501537042520553046066) (lf 3246771085906328846344)) (node (lf 1859747) (lf 114912858284177) (lf 15906611389) (lf 1859747)) (node (lf 12953460881) (lf 123709622509721) (lf 10939990040) (lf 12953460881)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 53332555817045) (lf 10469720092)) (node (lf 2951695242168969035784) (lf 106115557073053) (lf 1117024664621465768) (lf 16107044931)) (node (lf 102814874558611) (lf 50033081278475) (lf 16443416757) (lf 102814874558611)) (node (lf 11879653513) (lf 133605092909203) (lf 778303) (lf 11879653513))) (node (node (lf 92919001325703) (lf 4353710854812276670486) (lf 6376087639) (lf 15033172003)) (node (lf 10403111059) (lf 106115490054320) (lf 7584211023) (lf 133055269191766)) (node (lf 990878240020267148) (lf 4058707078566841499662) (lf 136905641238745) (lf 990878240020267148)) (node (lf 15906218155) (lf 16443416725) (lf 3326245) (lf 15906218155))) (node (node (lf 13624500363) (lf 1116998273120764056) (lf 123709823844560) (lf 15435874358)) (node (lf 47830433718291) (lf 47834057990151) (lf 132507057856721) (lf 131956831289446)) (node (lf 53328528777233) (lf 1712209) (lf 2056435) (lf 53328528777233)) (node (lf 130853696258214) (lf 1777753) (lf 105562780467216) (lf 130853696258214))) (node (node (lf 9731956871) (lf 1126003273486450842) (lf 1071984270166999238) (lf 12885450816)) (node (lf 119307280507029) (lf 5436416071) (lf 133605898215603) (lf 119307280507029)) (node (lf 1482915) (lf 132506252353741) (lf 137454792966332) (lf 1482915)) (node (lf 132504104607917) (lf 136904298930389) (lf 10201096216) (lf 132504104607917)))) (node (node (node (lf 10134560903) (lf 12685058227) (lf 53332555767837) (lf 131951865233436)) (node (lf 114908697059465) (lf 12684992669) (lf 4501501009324950700106) (lf 123159127523406)) (node (lf 837755303000948874) (lf 1679437) (lf 8121147479) (lf 837755303000948874)) (node (lf 15637749897) (lf 133055269986450) (lf 8658034801) (lf 15637749897))) (node (node (lf 756688309946753158) (lf 66524279136281) (lf 70925010313249) (lf 16107044899)) (node (lf 14161240211) (lf 581699) (lf 13503521126143666995278) (lf 868442)) (node (lf 990895282651824268) (lf 114912858300559) (lf 136905574121688) (lf 990895282651824268)) (node (lf 12684992653) (lf 4353854988144777773078) (lf 3342675) (lf 12684992653))) (node (node (lf 86321394720907) (lf 32439015923739) (lf 16242204834) (lf 16643981366)) (node (lf 10268893319) (lf 118211393167559) (lf 1085498367919587536) (lf 16241279082)) (node (lf 53330676293657) (lf 53331750395921) (lf 16846332125) (lf 53330676293657)) (node (lf 1450033) (lf 66526426882073) (lf 9664413712) (lf 1450033))) (node (node (lf 1171595) (lf 35738222026781) (lf 1071984270166769830) (lf 123158187999296)) (node (lf 119309428007061) (lf 15638012103) (lf 1099011914909499570) (lf 119309428007061)) (node (lf 98967590600866) (lf 123709085524113) (lf 1056879) (lf 98967590600866)) (node (lf 132503030800529) (lf 123709622395033) (lf 123155503644696) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 63225878437907) (lf 9150562459341049888920) (lf 136349643374616)) (node (lf 13892706439) (lf 12953559227) (lf 132506789404873) (lf 136352327729216)) (node (lf 972878684850667656) (lf 15638143177) (lf 16712114419) (lf 972878684850667656)) (node (lf 1035920284480454790) (lf 1728595) (lf 1007711) (lf 1035920284480454790))) (node (node (lf 11208417415) (lf 12685058197) (lf 15101304989) (lf 12483584058)) (node (lf 936845489248256136) (lf 1581121) (lf 16175177901) (lf 133054732320846)) (node (lf 103914386186389) (lf 15906513101) (lf 7986798679) (lf 103914386186389)) (node (lf 12550774955) (lf 16443416787) (lf 8657838145) (lf 12550774955))) (node (node (lf 9597722763) (lf 136901614280857) (lf 4722803383716452892704) (lf 12885426230)) (node (lf 99516339626131) (lf 1679561) (lf 1958119) (lf 15033253984)) (node (lf 1261710) (lf 113813078204559) (lf 2056315) (lf 1261710)) (node (lf 16040468651) (lf 118211661586583) (lf 3342709) (lf 16040468651))) (node (node (lf 918828891648401546) (lf 103916399648923) (lf 4353927054535982596134) (lf 12482986042)) (node (lf 963853893275631750) (lf 127008023109831) (lf 1990771) (lf 963853893275631750)) (node (lf 1368227) (lf 114912858316945) (lf 16443613405) (lf 1368227)) (node (lf 12953460905) (lf 119311441764505) (lf 133050571571216) (lf 12953460905)))) (node (node (node (lf 1335435) (lf 837768498751226002) (lf 4501428942933745811482) (lf 105563585773596)) (node (lf 44532435656719) (lf 12685107357) (lf 136905372803273) (lf 15033172035)) (node (lf 10537361555) (lf 1663051) (lf 16712114389) (lf 10537361555)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 974911) (lf 12416524455))) (node (node (lf 22541666230281) (lf 4353710855362368127014) (lf 6510338139) (lf 14362632278)) (node (lf 10134659219) (lf 4722659250934043246624) (lf 1957999) (lf 126458199326806)) (node (lf 121506572181645) (lf 15906480269) (lf 4722911483303528562744) (lf 121506572181645)) (node (lf 11879686315) (lf 14564368533) (lf 3326211) (lf 11879686315))) (node (node (lf 13624270987) (lf 136901614182553) (lf 15101296856) (lf 737334)) (node (lf 954862087250813074) (lf 1630279) (lf 132507192107217) (lf 868453)) (node (lf 35736342732825) (lf 1071971074416656526) (lf 8255266907) (lf 35736342732825)) (node (lf 11476983951) (lf 972895731106496662) (lf 10939924496) (lf 11476983951))) (node (node (lf 43431850270727) (lf 138001260044443) (lf 128108608413863) (lf 131953878499386)) (node (lf 3246879176145877778452) (lf 963883583378350214) (lf 4501537042520552914994) (lf 3246879176145877778452)) (node (lf 10773348927599370633250) (lf 132506252353743) (lf 137455329968348) (lf 10773348927599370633250)) (node (lf 16174817457) (lf 136903762043081) (lf 10200989720) (lf 16174817457)))) (node (node (node (lf 4764852231) (lf 7852171315) (lf 53332555817037) (lf 123155772080156)) (node (lf 97316511015053) (lf 12953559213) (lf 1080992019110232232) (lf 16643981379)) (node (lf 102814874558603) (lf 113813212455051) (lf 1117027414004367540) (lf 102814874558603)) (node (lf 15637815465) (lf 133055269994707) (lf 4722915986902753198142) (lf 15637815465))) (node (node (lf 110511187435657) (lf 1515577) (lf 6376087631) (lf 15033720928)) (node (lf 12013723795) (lf 12953551032) (lf 7449960551) (lf 136353804124246)) (node (lf 990895282651873428) (lf 4058707078566841466894) (lf 136905641238713) (lf 990895282651873428)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3350935) (lf 12685025453))) (node (node (lf 15944059559947) (lf 1116994424494424216) (lf 1859683) (lf 868406)) (node (lf 47832447000599) (lf 56630151012359) (lf 132507057856689) (lf 133056342933606)) (node (lf 53330676293661) (lf 62128917192783) (lf 2056379) (lf 53330676293661)) (node (lf 130853696258190) (lf 48934106603545) (lf 9664225296) (lf 130853696258190))) (node (node (lf 113809185431687) (lf 1126003273486385306) (lf 1071984270166999206) (lf 113262583201856)) (node (lf 101715094462601) (lf 3837319128084159971336) (lf 1126034063570518226) (lf 101715094462601)) (node (lf 1417385) (lf 123709085556881) (lf 134156258083004) (lf 1417385)) (node (lf 132503030833297) (lf 123709622493337) (lf 113259898847256) (lf 132503030833297)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 15101305045) (lf 133051376877596)) (node (lf 114910844559501) (lf 7084401006900703232156) (lf 4501501008774590709802) (lf 13825253454)) (node (lf 1286173) (lf 14027432139) (lf 8121147447) (lf 1286173)) (node (lf 8560118009301034123400) (lf 1744981) (lf 8658034785) (lf 8560118009301034123400))) (node (node (lf 900812294115631238) (lf 66524816023577) (lf 4722803383716721393744) (lf 16107462768)) (node (lf 14161436819) (lf 614467) (lf 16175194343) (lf 16107044954)) (node (lf 10403111055) (lf 131405666967751) (lf 136905574121656) (lf 10403111055)) (node (lf 15906349229) (lf 4353854988144777674774) (lf 3318163) (lf 15906349229))) (node (node (lf 95117487743115) (lf 4501284810151336230954) (lf 893029) (lf 105565599039546)) (node (lf 14429659287) (lf 127007486189767) (lf 1085498367919587504) (lf 16643981418)) (node (lf 53330676293649) (lf 53331750363153) (lf 16846332093) (lf 53330676293649)) (node (lf 62126769446929) (lf 53332287234073) (lf 123154966773776) (lf 62126769446929))) (node (node (lf 13892706443) (lf 33539064438813) (lf 1071983720075411622) (lf 126456722931776)) (node (lf 119309428007049) (lf 13490512009) (lf 9224471048769685307570) (lf 119309428007049)) (node (lf 1368103) (lf 132505178546321) (lf 1056863) (lf 1368103)) (node (lf 132504104607889) (lf 136904298930329) (lf 126454038577176) (lf 132504104607889))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 9150593986187708924056) (lf 10940022812)) (node (lf 1695887) (lf 103916399665309) (lf 132506789404841) (lf 13825065027)) (node (lf 972878684850651272) (lf 14564270217) (lf 136905641320629) (lf 972878684850651272)) (node (lf 1384489) (lf 50033618231379) (lf 1007679) (lf 1384489))) (node (node (lf 13355901063) (lf 16443220149) (lf 14832803997) (lf 12886237248)) (node (lf 936845489248239752) (lf 2398355985748246003744) (lf 132507057627309) (lf 136353267253326)) (node (lf 121506572230805) (lf 14027432077) (lf 7986798647) (lf 121506572230805)) (node (lf 11611234443) (lf 14295916693) (lf 3162371) (lf 11611234443))) (node (node (lf 10403029131) (lf 106115288604825) (lf 4722803382616941264928) (lf 548918)) (node (lf 99516339658901) (lf 1745097) (lf 1958095) (lf 131956428636256)) (node (lf 1228942) (lf 131405532684431) (lf 8255332459) (lf 1228942)) (node (lf 11879637135) (lf 118761685926086) (lf 3187075) (lf 11879637135))) (node (node (lf 918828892453707914) (lf 103916399583387) (lf 4353927054535982366758) (lf 123157785346106)) (node (lf 1253401) (lf 118211393151111) (lf 64329148424243) (lf 1253401)) (node (lf 1400995) (lf 123709085573321) (lf 16443613373) (lf 1400995)) (node (lf 11879653521) (lf 123709622509769) (lf 136349106503696) (lf 11879653521)))) (node (node (node (lf 1335443) (lf 1089973376486105250) (lf 4501428942383386017818) (lf 113260167282716)) (node (lf 2951695242168969052172) (lf 106115557138589) (lf 136905372803241) (lf 15435874371)) (node (lf 10537361547) (lf 50033081294923) (lf 16712114357) (lf 10537361547)) (node (lf 15637749927) (lf 133605092925651) (lf 909407) (lf 15637749927))) (node (node (lf 40133852274697) (lf 4353710855362368126998) (lf 6510338135) (lf 737315)) (node (lf 10403094675) (lf 106115557171377) (lf 7584211051) (lf 14362165334)) (node (lf 121508719730837) (lf 1695823) (lf 4722911483303528431672) (lf 121508719730837)) (node (lf 12684992683) (lf 16443482325) (lf 3350935) (lf 12684992683))) (node (node (lf 11476885643) (lf 864792845361676440) (lf 15101296848) (lf 15033172022)) (node (lf 954862087519248530) (lf 47834058006599) (lf 132507192107185) (lf 16107044965)) (node (lf 53328528777241) (lf 1071971074416623758) (lf 8255266875) (lf 53328528777241)) (node (lf 16040419471) (lf 118761685827734) (lf 9664118800) (lf 16040419471))) (node (node (lf 9731956875) (lf 846779546229620890) (lf 131407143526599) (lf 133053390143546)) (node (lf 3246879176145877778440) (lf 1035941177416278150) (lf 4501537041969656250418) (lf 3246879176145877778440)) (node (lf 1384611) (lf 123709085573265) (lf 137455329968316) (lf 1384611)) (node (lf 16174686353) (lf 119311441666201) (lf 102264782405656) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 53332555816989) (lf 126454307012636)) (node (lf 114908697059469) (lf 12953559197) (lf 1117020816129196200) (lf 117661569302606)) (node (lf 12550627475) (lf 13826097355) (lf 8121147507) (lf 12550627475)) (node (lf 12416524425) (lf 117661972979858) (lf 2056431) (lf 12416524425))) (node (node (lf 110512261177481) (lf 35737953558553) (lf 6376054863) (lf 15436374118)) (node (lf 14161207443) (lf 12953551024) (lf 7449960527) (lf 15033172058)) (node (lf 990895282651873420) (lf 4058707078016750108686) (lf 136905641107641) (lf 990895282651873420)) (node (lf 11879686285) (lf 1761367) (lf 3178821) (lf 11879686285))) (node (node (lf 24740957921293) (lf 1116998273120665752) (lf 63229100089443) (lf 16107044918)) (node (lf 10268893331) (lf 98531217785703672605851654) (lf 132507057660081) (lf 136354877866086)) (node (lf 35736342700049) (lf 53331750412305) (lf 16846315707) (lf 35736342700049)) (node (lf 130853696225422) (lf 66526963769431) (lf 113259361976336) (lf 130853696225422))) (node (node (lf 1187983) (lf 1126002723126591642) (lf 8781695141208057757862) (lf 117660629778496)) (node (lf 119307280507017) (lf 14027399367) (lf 1126034063570518194) (lf 119307280507017)) (node (lf 1482921) (lf 132505178579089) (lf 1056891) (lf 1482921)) (node (lf 106114751733905) (lf 136903762026649) (lf 117657945423896) (lf 106114751733905)))) (node (node (node (lf 10134610055) (lf 12685090997) (lf 123709890928797) (lf 136349911810076)) (node (lf 792713258540826760) (lf 4362592315) (lf 1941613) (lf 126457662455886)) (node (lf 2213753419977885646860) (lf 14832738507) (lf 7986896999) (lf 2213753419977885646860)) (node (lf 1400875) (lf 7852433491) (lf 8658034753) (lf 1400875))) (node (node (lf 900812294652502150) (lf 66524279021593) (lf 3579091739248066953248) (lf 16241680498)) (node (lf 15944596496403) (lf 680003) (lf 16175194319) (lf 16241279066)) (node (lf 10335993998) (lf 114912858267791) (lf 136905573990584) (lf 10335993998)) (node (lf 15906218125) (lf 4353854987594686316566) (lf 3178861) (lf 15906218125))) (node (node (lf 112710479093899) (lf 4501284810151336230938) (lf 958565) (lf 12482797626)) (node (lf 118207768879239) (lf 113812943986823) (lf 1085498367919390896) (lf 133057014022256)) (node (lf 319523) (lf 62128917192721) (lf 16846266589) (lf 319523)) (node (lf 12953460909) (lf 66526963769369) (lf 126453501706256) (lf 12953460909))) (node (node (lf 13892706443) (lf 106115557187765) (lf 1908841) (lf 12885770304)) (node (lf 828746454143238280) (lf 14564335817) (lf 1126033512673722546) (lf 828746454143238280)) (node (lf 11342766215) (lf 132506252353681) (lf 1056831) (lf 11342766215)) (node (lf 8855301943827363070096) (lf 136903761928345) (lf 10201415704) (lf 8855301943827363070096))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 4501428942933745877066) (lf 10469425180)) (node (lf 1187857) (lf 12685107381) (lf 136904835915977) (lf 14362001475)) (node (lf 1269787) (lf 15638012041) (lf 16443662549) (lf 1269787)) (node (lf 7046897705) (lf 63228026216531) (lf 974959) (lf 7046897705))) (node (node (lf 13356032135) (lf 16443154581) (lf 14832738461) (lf 13825064995)) (node (lf 1204243) (lf 4722659250934311747616) (lf 15906480301) (lf 14362034262)) (node (lf 103914386186381) (lf 15906611405) (lf 7986667575) (lf 103914386186381)) (node (lf 12550758539) (lf 14832836821) (lf 3187075) (lf 12550758539))) (node (node (lf 10403045515) (lf 136902151184553) (lf 123709890961617) (lf 13825065014)) (node (lf 117108525703317) (lf 1745101) (lf 1974385) (lf 133055940280416)) (node (lf 10335993998) (lf 1071971074416656582) (lf 8255332443) (lf 10335993998)) (node (lf 16040468647) (lf 972895731106496662) (lf 83572547584016) (lf 16040468647))) (node (node (lf 1171471) (lf 138001394393259) (lf 131407277777123) (lf 126456320278586)) (node (lf 48932092911641) (lf 127007486173319) (lf 4501537042520553046098) (lf 48932092911641)) (node (lf 1466531) (lf 132505178595529) (lf 16443482301) (lf 1466531)) (node (lf 16174686377) (lf 136904298930391) (lf 85772107743256) (lf 16174686377)))) (node (node (node (lf 89070240874630) (lf 1089970077883973778) (lf 1810525) (lf 117658213859356)) (node (lf 2951695242168969052168) (lf 12953559221) (lf 136904835670185) (lf 868419)) (node (lf 12550643867) (lf 58829979639883) (lf 136905641074869) (lf 12550643867)) (node (lf 12416589993) (lf 118211795902611) (lf 909375) (lf 12416589993))) (node (node (lf 84122371432583) (lf 4353710855362368028694) (lf 6510338127) (lf 1335386)) (node (lf 14161191059) (lf 106115490054320) (lf 7584211047) (lf 131955757547606)) (node (lf 846763051944411276) (lf 4058707078566841499718) (lf 4722911483302723125304) (lf 846763051944411276)) (node (lf 11611234445) (lf 14832803989) (lf 3178789) (lf 11611234445))) (node (node (lf 13624369291) (lf 1116998273120764072) (lf 15101264080) (lf 827446)) (node (lf 1237015) (lf 56630687948871) (lf 132507192074449) (lf 15435907174)) (node (lf 35736342732817) (lf 1071970524325265550) (lf 8255135803) (lf 35736342732817)) (node (lf 96768433111182) (lf 118211594469526) (lf 102264245534736) (lf 96768433111182))) (node (node (lf 9731956871) (lf 1126003273486450858) (lf 131407143297191) (lf 136351925076026)) (node (lf 101715094462613) (lf 1035945575462789254) (lf 134706483585203) (lf 101715094462613)) (node (lf 1417379) (lf 132505178595473) (lf 137455329837244) (lf 1417379)) (node (lf 106114751766673) (lf 136903762043033) (lf 105563317338136) (lf 106114751766673)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 51133398294557) (lf 10469851164)) (node (lf 97316511015049) (lf 12685058205) (lf 1117024664621220008) (lf 13825163342)) (node (lf 12550627467) (lf 13691871370) (lf 8121147495) (lf 12550627467)) (node (lf 15637881001) (lf 133055135768722) (lf 2048238) (lf 15637881001))) (node (node (lf 110512261243017) (lf 66524816023607) (lf 1843297) (lf 1335402)) (node (lf 12013756563) (lf 12953518256) (lf 7449927759) (lf 15435874394)) (node (lf 8117414155484147122316) (lf 131405666967755) (lf 136904835801273) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 4353854988144777773126) (lf 3162439) (lf 15906250925))) (node (node (lf 42333143965709) (lf 1531963) (lf 15436898466) (lf 16241279030)) (node (lf 118207768879251) (lf 98531217821732469624815622) (lf 132506789224625) (lf 16107044970)) (node (lf 53328528744465) (lf 62127843434513) (lf 16846332141) (lf 53328528744465)) (node (lf 130853293572238) (lf 53332287348761) (lf 117657408552976) (lf 130853293572238))) (node (node (lf 13892722831) (lf 1548349) (lf 1044962122311188646) (lf 12885639232)) (node (lf 101715094446217) (lf 14564270279) (lf 1126034063570387122) (lf 101715094446217)) (node (lf 1482925) (lf 132506252353737) (lf 1056887) (lf 1482925)) (node (lf 132504104607913) (lf 136904298930377) (lf 10201284632) (lf 132504104607913)))) (node (node (node (lf 11208351879) (lf 12416622741) (lf 15101305037) (lf 442403)) (node (lf 936828446616682632) (lf 4362592311) (lf 13429734148748914294828) (lf 13825294414)) (node (lf 3394471143134332141580) (lf 15906480331) (lf 7986896983) (lf 3394471143134332141580)) (node (lf 58827831877675) (lf 14564368595) (lf 8657969249) (lf 58827831877675))) (node (node (lf 1138699) (lf 106115288703129) (lf 4722803383716721393696) (lf 16644333688)) (node (lf 46731190542357) (lf 811075) (lf 1974511) (lf 16643981402)) (node (lf 10335993998) (lf 131405666967695) (lf 136904768684216) (lf 10335993998)) (node (lf 8707709976289488486540) (lf 119311441748119) (lf 3162479) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 4501284810151336165402) (lf 1892455) (lf 113262180548666)) (node (lf 14429642899) (lf 127008023060679) (lf 1085498367650955440) (lf 136355548954736)) (node (lf 352291) (lf 123709085573325) (lf 16846266557) (lf 352291)) (node (lf 11879686289) (lf 123709622509781) (lf 9664544784) (lf 11879686289))) (node (node (lf 1171591) (lf 106115557187757) (lf 66528037642343) (lf 131954281152576)) (node (lf 972861642219094152) (lf 15638077641) (lf 2007157) (lf 972861642219094152)) (node (lf 15503532199) (lf 8265082710607389065360) (lf 1007735) (lf 15503532199)) (node (lf 1466419) (lf 9150593986187843240136) (lf 131951596797976) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4c258842f065d 0x12bc258869c8dc7 0x5740b084628dcb 0x58617e82c882bb) (w 0x1b9e1a782f50695 0x17fa374c51708c1 0x1bae36f86c507ba 0x8d4376c1db0555)) (q (w 0x1bc61f682c88ddf 0x8aa379c4af0b25 0x125a37ac29f046e 0x741a646f7831a) (w 0x1bee18d81608df3 0xda416446fd869a 0x105430c436986c6 0x3640a246ff8d76))) (q (q (w 0xd740ab84428e03 0x1c1606e83cc8e07 0x1c1e2a5854d0cc5 0x1c2614e829f0c81) (w 0x1c2e28b85190d55 0x1c3625684b30da1 0x1c3e215842d0d4d 0x1c2c36a85230d65)) (q (w 0x1aa421886b48e17 0x149c32c470f8e1e 0x146c32447118a32 0xd3a389c7110d66) (w 0x146c32846fd8dfa 0x149436a47158a2e 0x3a38ac7150cb2 0x125238bc1670412)))) (q (q (q (w 0xf3238cc2f908d6 0x119238dc2f505fa 0x119628b84b308fe 0x82a38ec47f0a5d) (w 0x6c42b6471f842e 0xe7c37d4721835a 0x1c9628184f68e47 0x113a393c23f02f1)) (q (w 0xdac227472987f2 0x1cb606d81448e57 0x50a397c0db0281 0x18ac0074731810a) (w 0x191a39ac0790e67 0x1e40074737810a 0x3fa39dc6210e73 0xaa21f6c0db07da))) (q (q (w 0xddc227473d853a 0x1d0614a81388e7f 0x1d0e32d85a30cc9 0x1d1635a85a30ced) (w 0x3a317c62f001d 0x18cc00747478c4a 0x1d2e311800e8e93 0xb223a6c10b021a)) (q (w 0x107c20d874f86ca 0x1d4e225844f0ea3 0x11323aac2e3068d 0x1d6620f875786be) (w 0x1d4c1fc83f30592 0x107c20d82c88eb7 0x15c40db82b48ebb 0x914393475f8526))))) (q (q (q (q (w 0x1bc61f186f08e4f 0x1a9a3b0c0850d2d 0x1a523b1c433086a 0x1d9621884330eb6) (w 0x1d9e3a4807b0d31 0x19ca3b4c4c50b2d 0xd7c164476b898a 0x15aa3b7c6730edb)) (q (w 0x146c32347718646 0x188400747738d4a 0x1dde0d281d28eeb 0xa4c3bcc1dd0569) (w 0x192411b86b28ef7 0xf5432c477d8cea 0x1b223bfc64d0c92 0x1e063268679046e))) (q (q (w 0x45c3c1c07b0285 0x1e1e3ad86468f0b 0x74a3c4c1dd02f1 0x774393478b810a) (w 0x1e1400746238c46 0x5e23c6c6210c8e 0x16d4160462b8c56 0x5940b3826e8f1f)) (q (w 0xad2393c5530e4e 0xfec38947918526 0x16b42d8479387d2 0x1e40a145ad82d6) (w 0x1d1c3cac1170b63 0x3540a047978cb6 0x1e5c3cdc1150f33 0x140c29e47978cb6)))) (q (q (q (w 0x1e7e2a985968f3b 0x9c23c4c1e30f11 0x1e6c00747a18506 0x1d1a310c6410c42) (w 0x45431747a380f6 0x1e40a347a5822e 0x1e8e3d186728f4f 0x1cda3d4c0850ce5)) (q (w 0x1dd23d5c7a9053e 0x45c08a8747053e 0x45c08a800e8f5b 0x19e414f864c8f5f) (w 0x1ece04281468f63 0x1ed6321851b0d05 0x1ede326851b0d91 0x165a3dcc1eb0561))) (q (q (w 0x140c27a47bb8956 0x50c06f87388f7b 0xdc422447398282 0x142c245875d0592) (w 0x10223dfc53d0a7e 0x167435947c1870e 0x1f1628185388f87 0x1f1e2cc85a10d05)) (q (w 0x1f262cc859f0d91 0x1f2e33c859b0d05 0x1f2c2d1859d0d91 0x5fc24284788f97) (w 0x5e43c487908f9b 0xc7422646338c66 0x1f3e0f882b48f13 0x4b406647d18526)))))) (q (q (q (q (q (w 0x1ae2096c223075e 0x1c1e38386690a9e 0x332096c0ab0259 0x1ada091c0ad0246) (w 0x19b23e9c6d3070e 0x1a023eac61b04f2 0x19da3ebc677070e 0x3323ecc6750862)) (q (w 0x1f6e05683af024a 0x1b52314c629001d 0x74a3eec6c10b36 0xa6409b47df834e) (w 0xbfc24a4137884e 0x1b5a3f0c4dd09b6 0x1b7a3f1c4b3095e 0x1f263e486c50b36))) (q (q (w 0x1f9617e830309bd 0x9423f3c2e70699 0x94a128c25502ea 0x97212ac17302ee) (w 0x5dc12747e98402 0x54c15347eb82e6 0x1fbe00281188fdb 0x1fc607080df001d)) (q (w 0x8c238ec57b0e39 0x63c31547f38402 0x1a6421986b48feb 0x1fe62e285a48fef) (w 0x1fee0b580010b5e 0x19f23fec3ab0199 0x12623ffc6db046e 0x169400048018616)))) (q (q (q (w 0xbd417745a58b4e 0x11161ee84448b4f 0xd2a401c0250699 0x97a2d3c34f0b4e) (w 0x6ac0d44805833a 0x20263be82a6900f 0x180a405c1d90555 0x126a406c235046e)) (q (w 0x10bc34b480f88aa 0x14b23fbc7f70856 0xd9c16448118472 0x205604081449027) (w 0x136c26e82ff06fd 0x206611b82aa902f 0x206e0bd819d03ad 0x8aa40ec279054d))) (q (q (w 0xea4289481f8402 0x208e100822c9043 0x15aa412c0cf045d 0x74a413c571044a) (w 0x74a414c1ad0366 0x20b60c1882b8312 0x15c42b582250a25 0x20c60fa809c905f)) (q (w 0x12a2419c3670699 0xc140cd483589aa 0x20de24184d88337 0x15c241cc17b08e9) (w 0xdac224483b875a 0x20fe18280a4907b 0x21062c8857b0dd9 0x19fa421c5890e39))))) (q (q (q (q (w 0x8e4341484589b2 0xb641ef82c8908f 0x19da424c3cf0792 0x2136339884b8866) (w 0x19e4427c42b0ced 0x1304171834e90a3 0x1d56260875490a7 0x1dbe33983650edd)) (q (w 0x112a42ac47f0a55 0x1340a1485787be 0x216e1e487d890b3 0x60c42ec04d1055) (w 0x16541e282e30286 0x37c3f887690f46 0x1f641ef862510b6 0xf1a42dc32d0ede))) (q (q (w 0xf7c42d8023004e 0x216e19687d90ede 0x217e0118027079d 0x2142430c3a70591) (w 0x13141a5485b90b6 0x213442d8863810a 0x219616c834690b7 0x10cc339876f10c5)) (q (w 0x2043d148678cee 0x21740a347a38ce6 0xb8c1e187470306 0x19cc3d1834f004e) (w 0x219c1c786770866 0x216c3ec86250b2a 0x10cc3b4867290b7 0x1da6428885b0cee)))) (q (q (q (w 0x1fc40a387af0351 0x1f6431281d300a2 0x60c0b981890ed2 0x9c3ec862505c6) (w 0x11943414189909a 0x62c33e867f0a7e 0x60c17b82f9097e 0x11bc1a0867b05da)) (q (w 0x1da40bd86250312 0x21320c4c0270596 0x6263b481890686 0xd0633b84330f51) (w 0x1dbc1c783df078d 0x19cc33c84c5069a 0x1fc433b84330856 0x3c1a081890fb2))) (q (q (w 0xd9442844658c4a 0x212c33984c5069a 0x7f2237c3410312 0x14f40e9824d02ee) (w 0x1164238818d092e 0xf1406d838d0746 0xdb41ef882d028e 0xcb41a6876f06d6)) (q (w 0xd040c487d90c4a 0x19e4237804f00a2 0x13143b48465109e 0xf321a0c84b0ce6) (w 0x1f6442f84658e46 0xd0401181890ed2 0x1a0c11c884288df 0xfa41f387238bde))))))) (q (q (q (q (q (q (w 0x19fc1e8884f0cf2 0x130425e83cd0cf6 0x190c3ec846f069a 0xd04011801f0312) (w 0x210c23e88448313 0x62442643418a5e 0x13740c984948313 0xea4164446f89b2)) (q (w 0xf7c1f282c88ed3 0x20b611c86428f53 0x19e2421c2e5079d 0x10ac18e831b089a) (w 0x21160278677062e 0x51a42dc3f70591 0x21164268085108a 0xd241af87a90799))) (q (q (w 0xf9c3918642909b 0x112433f83d107d2 0x1d541a3867b097a 0x21343d1838f0ede) (w 0x10c433a842b0cf2 0x19dc2198673108a 0x19dc2188675079e 0x1dbe1d082c88e47)) (q (w 0x19e4426c41f0f51 0x1f6439183cd109e 0x213e10c829a8e47 0xd0242ec0b90281) (w 0x1a0c41685890af6 0xfa41f383270bde 0x19ec22783d10f52 0x19cc1a288450eaa)))) (q (q (q (w 0x19d422684330e46 0xd060a286770862 0xd04391833d0289 0xd06428884b0ce6) (w 0x8b22bdc20109d5 0x85c12647238466 0x10ac2278678905b 0xc4c1a448458cee)) (q (w 0x19cc42283c10f52 0x18943f8842b0cf2 0x19dc06f84330f46 0x65c24943138682) (w 0x75a422c5390a7a 0x212e0c48051066e 0x1fc4425876b069d 0xd0406f87a30c4a))) (q (q (w 0x19dc21986730626 0x21460c9853e9097 0x62442cc85903ad 0x212c19d84330f46) (w 0x19cc3f880df0626 0xd0431286770866 0xc4e22984988313 0x1db20c4c1890fb1)) (q (w 0x2141a7434186ca 0xdac1a34625898a 0x17a400747a3897a 0x1f661d083c48bd3) (w 0x18bc21984c50c51 0xd7c3b747f181be 0xd24225884b86ca 0xf1242fc3c3077e))))) (q (q (q (q (w 0xd2219dc44f0676 0xcec1e083df0682 0x1ec0a1804f10be 0x130c38e86b690bf) (w 0x17dc35f823910cf 0x162421986bb0c96 0x130c38e869c90d3 0xad238ec6a50b12)) (q (w 0x1c72435c2b7043a 0x17cc35286a10472 0x36c1b888690c8e 0x217c16483e707a2) (w 0x1c761f287f107be 0x219e219858910cd 0x2840fa803d013d 0x12fc35d486980da))) (q (q (w 0x16d2433c43310ce 0xb0616080010ff2 0x2fc05e802d0052 0x219a2dac0eb01da) (w 0x192c2fb86bf0472 0x5242da47f98866 0x1a9430682390b6b 0x1a6c32385f30baa)) (q (w 0x21a43fc86270d0a 0x1c7422684210652 0xf7c1f282c90632 0x36c06783d107ce) (w 0x189e3f8885f007e 0xf1417a84c305d9 0x1fc442f8627089e 0x82c10c82b28c4f)))) (q (q (q (w 0x130c22b469b8e3e 0x8840c781788e3b 0x159c15a82b304aa 0x1a9421986be8ff3) (w 0x1ebc34d84f490bf 0x1fe42ca87390e3a 0xe5c16482ff0f8a 0x113c22583a10642)) (q (w 0x1fc40058627077e 0x112a313c0db01be 0xb2439cc3c90742 0x5b400747af8f52) (w 0x87412980b902db 0xbb415b82b5079e 0x112c1f484c30392 0xcfc38d87af0642))) (q (q (w 0x10cc314433f808e 0x1d7422647af8c5e 0x1fe622783e50fe3 0x189c0a28141067e) (w 0xd1405c87ae867f 0xcfc1f383cd0792 0x189c0a28141008e 0x189e0e482b4867f)) (q (w 0xad4159818f04a5 0x219e1bb82c88f5f 0x4e2436c06d0285 0x10cc323486f8522) (w 0x10cc2fb48718c96 0x1fc0a248738be6 0xcfc43bc0e110eb 0x113c190844a867f)))))) (q (q (q (q (q (w 0xb0c163840310f3 0x1a5c218869490f7 0xcdc3c4487d8ec6 0x131443e4337862e) (w 0x2c40a2433f867e 0xaca43fc1430f13 0x112a440c2b70366 0x15aa441c44d05fa)) (q (w 0x132c16488858752 0x183a443c59506e2 0x14e2444c6a70212 0xd4164448f891e) (w 0x222e17b82ea806b 0xcc2446c35d0885 0x1bc4382488f86a2 0x224613c873c8e0b))) (q (q (w 0x224e2c28575054d 0x225629c81970a79 0x113244bc54b0d75 0x8f4076489986e6) (w 0x153c3e0423d8056 0xc3418882c09137 0xbfc17a84788583 0xc462ce82a6861b)) (q (w 0xcc244ec5a10b25 0x137a44fc4b106a6 0x165441748a18902 0xfe41f982c89147) (w 0x216e1f8885a914b 0x126a433c37110cd 0x129416448a7861e 0x9ba454c7e509b6)))) (q (q (q (w 0x14ba455c21b044a 0x165a456c47f07ba 0x15442b548af8aaa 0x28400b803c9163) (w 0xb8c1e748b3814a 0x20ae41581d6916b 0x11c1a548b7898a 0x1dc1a648b9809e)) (q (w 0x22f603b81449177 0x4f245fc0d30775 0xf7421f48c180da 0x23161aa84429187) (w 0xeea463c2950565 0x11fc37448c9859e 0x3ce079809c9197 0xcba466c4d10a71))) (q (q (w 0x941e448cf859e 0x841a348d1878a 0xf6440848d38696 0x234417683c49023) (w 0xd1c46982ee91ab 0x23661f3884491af 0x10ea46dc3e70891 0xb3c1db48dd86a6)) (q (w 0xc9c191844891bf 0x238e466844891c3 0x1224239818b0a7d 0x11cc01382ea91cb) (w 0xb9c23d48e788e2 0x11c437b847a85cf 0x23a624085388def 0x1132475c5031161))))) (q (q (q (q (w 0xf4421f48ed86a2 0x23c6167846091df 0x23ce2a781090815 0x141c47ac41b1161) (w 0x11341d3844e91ef 0x23ee140827091f3 0x22c247ec47d09b5 0xb8c1e248ff8eba)) (q (w 0x240e24084d89203 0x24160a080470289 0xcca483c0b510b9 0x8d415549098596) (w 0x115e0b484569217 0x83a22cc16908b1 0x5940d4420f82ce 0x60e0b181828353))) (q (q (w 0x82a106c1670419 0x59c38f420b82ce 0x201e0b288068e3f 0xb5a38ec1690e39) (w 0x117428042d78572 0x116e22d849e8a03 0xb521c5c2bd0715 0x18409b42d58572)) (q (w 0x127e2cf8702826f 0x1a6a381c2830e4d 0x167c446469b82ce 0xb0615d82c08e4f) (w 0x10fa443c447110d 0x10bc221488d8b46 0x22b62cd88ac921b 0x164a45fc3d7117d)))) (q (q (q (w 0x16a4000490f8a4e 0x62d580008b53 0x12e20b5c5af02d5 0x17142db44b98b7e) (w 0x12e62e284b88b57 0x22d4c5bb0b51 0x58c00740018b66 0x5c60b8800e82c7)) (q (w 0x3a0b4c169001d 0x59c007416582ca 0x5be0b7800e82cf 0x3a2d7c635001d) (w 0x18ec00745b38c7a 0x16ee302800e8b6f 0x3a2dfc63f001d 0x172c00745c58c6e))) (q (q (w 0x1e0038178801f 0x5e2005c00b02f1 0x63438c400d801a 0x172e191883482f3) (w 0x227a302c51b0de9 0xddc4434635885e 0x18ee218889a8c6f 0x22fa31ec5171159)) (q (w 0xc3c467463f8a4e 0x154427946f58966 0x20d62a885968e33 0x221e005800702cd) (w 0x101a44dc54b0b25 0xc3c206489f861e 0x22fe250846e915b 0x233e27a83a309f9)))))))) (q (q (q (q (q (q (q (w 0x165a488c4b51135 0x12c18b49138976 0x165a48ac34d068e 0x6ec25449178982) (w 0x23d647a89198ade 0x4c248dc10f04e1 0x247608681430086 0xe5248fc2910569)) (q (w 0x2ec1ca4921816a 0x2ac11180ca9247 0x24960a08131026a 0x1372493c4211131) (w 0xe0c27b49299016 0x1274189492b83fe 0x24b614185708627 0xc42497c54d0b25))) (q (q (w 0x1154273493184ee 0x24d625e85969267 0x23c249bc1090811 0xbbc1a648f18966) (w 0xc5c49cc04b0006 0xaca49ec8d71277 0x12c42c9493f8e06 0x250e00f81629283)) (q (w 0xb444a2c2cd0581 0x252627f84e6928f 0x51246fc38711bd 0x115424c494b80de) (w 0x253e2a28592929b 0xcba4a8c5490b25 0x255625a8953861e 0xaca4abc0cf0289)))) (q (q (q (w 0x24642b5495984ee 0x112a4adc50b1233 0x151c203495d87e2 0x504078813092bf) (w 0x4d405680ca81e3 0x841e749618272 0x25960a9888c92c7 0xb5a4b3c383113d)) (q (w 0xc3c4a640138026 0x25a606d83c885af 0x25ae21284270591 0x22124b6c383080d) (w 0x25be4178885874e 0xe5a4b8c2950569 0x25ce1e683c5016a 0x120c238497585be))) (q (q (w 0x25e616f84bb12ef 0x25ee08383830811 0xf324bec1fb0569 0xbd426c497f81b6) (w 0xbfc26d498185f2 0x4c197498389ba 0x76439e40138662 0x141c1c684f2930b)) (q (w 0x142427a49878aa2 0x10400880009313 0xe2c2dc8333065e 0x61db83bb0152) (w 0x165a008c2df0789 0xbe423940418a86 0xd4c22140a988f6 0x16e614182728717))))) (q (q (q (q (w 0x83a4c5c2e90799 0x263613a82730432 0x14ba4c7c8670899 0x4b4082499187a2) (w 0x263a096c2b30206 0xbd44b9485790ae 0xb144ba4993858a 0x41405580cc92eb)) (q (w 0xc3c19849958206 0x26660fd82b6932f 0x11024cdc0e11315 0x12842b5499d86a6) (w 0x268624582c8933f 0x268e1f583e10591 0x239a4d2c48708e1 0xb22473c47105ee))) (q (q (w 0xada4d3c3fd07ea 0xc840b049a98492 0xa1c2b74161874e 0x2dc10749ab8a1a) (w 0x237a4d6c26f04e6 0x56444648df8a3a 0x26c60f984e0935f 0x10a24d9c1bb0add)) (q (w 0x140c475856d0516 0x54c22049b58aa2 0x26e6251856c936f 0x248e279892309e9) (w 0x50a4ddc2f5089d 0x64c24949bd80ee 0x13041718470937f 0x270e1c383b69383)))) (q (q (q (w 0x27161a382f711ad 0x14f24e3c1610ad5 0x1be41e6450f8a1e 0xe8c16446f985ca) (w 0x13b410985009393 0x142c164421389ce 0x256e4ad82c89397 0x11024e6c2ff0a71)) (q (w 0x5416a49cf82a2 0x25ca16ac3b9076e 0xd2a4e8c2c505b2 0xe0c1e749d38092) (w 0x275e162842893ab 0xaca49fc283127d 0xc7443049d98492 0xad40f7870293b7))) (q (q (w 0x13624eec2830566 0x12f42408755063e 0xd8440949df86c2 0x278603d834a9027) (w 0xf22432c36710c9 0x2cc38f49e38722 0x279e44282c893cb 0x27a616182c707fd)) (q (w 0xffa4f5c04f0285 0xb6448a43ff8606 0x27be10c820a93db 0x14e24f8c31d0edd) (w 0x25c01d49f3890e 0x27d61cf8396812f 0xb8c1e680b51201 0x11c418186f693ef)))))) (q (q (q (q (q (w 0xb1c250882e93f3 0x1224125853e905f 0x130416d89a493f7 0x27f61c8820a934b) (w 0xee24ffc2c70951 0x1bc44bf4a01870e 0x280e085813e92ff 0xb0c502c2f71229)) (q (w 0x28262b18538940f 0x14f2503c4bd140d 0xeb41644a0b8a1a 0x283e084863a941b) (w 0x113c22683f70eb9 0x284e3ae844a9423 0x112a50ac5090add 0x28664338a178836))) (q (q (w 0x13624e6c5031399 0x10f250dc2c9064e 0x240c4e2443d882a 0x1d743ab4a1d864e) (w 0x11c23abc3f710b6 0xd7c42d4a1f8902 0x288e123853e9443 0x13622d4c5a90b81)) (q (w 0x12842b585c18a62 0x289e0db856c944b 0x28a61818193092d 0x28ae01180b502c5) (w 0x28b60ea818108ad 0x191a517c54b0ca5 0x1c52518c653096a 0x1dd2519c71305c6)))) (q (q (q (w 0x28de0238a358216 0x196251cc49f0bd5 0x36c2f5423b8476 0x28f620a84409477) (w 0x28ea51fc04d02c9 0x10dc32c877f07ba 0x29060f481d49477 0xb2251ac10d1469)) (q (w 0x244a521c421083a 0x10544b24a458aaa 0x254628e8950948f 0x2926006800b0ee9) (w 0x244a525c3550b99 0x7ac0e84a4d8aa2 0x12ac39b834c949f 0x294632984b50c8e))) (q (q (w 0x13ca529c0071491 0x75252ac3a9073e 0x7b40e9407180e2 0x296626b81d494af) (w 0xc5a52dc1e103a5 0xd8439b862513d6 0x12d432384ad0caa 0x1dd2528ca510ca6)) (q (w 0x29761e780e101be 0x195a52fc39f0729 0x12b43294a619386 0x15445304a638caa) (w 0x1eee17186490f76 0x22de45b818303ad 0x1942530c2190add 0x192c32984b30f76))))) (q (q (q (q (w 0xb2c2c6858707a2 0x201c0eb458794a2 0x5fc239458d83aa 0x161e2c38a308f77) (w 0xd32528c10f0285 0xe7c4904a65810a 0x299e18d83169243 0x1dd2534c8830805)) (q (w 0x1132535c117022a 0x91415b4a6d86da 0x2922538c1f514df 0xaca524c291051a) (w 0x29d61468a73847e 0x9c248fc1ef123d 0xa341594a778412 0xa441468a5294f3))) (q (q (w 0x4d4056813894f7 0x66418388b294fb 0x6340c14199814a 0x29fe0bf81d0860f) (w 0x2a0613980b704dd 0x292a541c1b309b9 0x2802525c73700ea 0xd5c2e64a018a3e)) (q (w 0xc3c2054a858caa 0x1dd2544c647150f 0x294a545c0b11172 0xf32546c23f048a) (w 0x59a515c3c51456 0x1f82547c0b3003a 0x1fda548c17303c2 0x8d41534a93810a)))) (q (q (q (w 0x27d64fa83cc952b 0x1d2254bc2e51086 0x2cc0b34a9981c2 0x2a76070870e9537) (w 0x22dc0c181730351 0x86c1054a9f8b1a 0x2a7a550c4fd09e6 0xd3254fc8b7009a)) (q (w 0x2a8e3128a6794ce 0x2a960eb804d0b19 0x1894232c4650699 0x512421c2e51086) (w 0xb8c45b4aa79526 0x2aa6027804d0c4a 0x37c3a48aab8286 0x1fdc3878aa7153a))) (q (q (w 0xbdc176470f9526 0x2a761e783c91527 0x1c3e38784c50fed 0x74a4c6c1a71319) (w 0x5ec1184aad897e 0x5940b181d6955f 0x21407088429563 0xb8c3124843898a)) (q (w 0x74c0c580510306 0x2ace262808503aa 0xd2c1718051116d 0x14e255ac4c5069a) (w 0x2aac3174ab789ae 0x1a9c4218aa701be 0x10ac3fb8085098a 0x18ba387c70f085a))))))) (q (q (q (q (q (q (w 0x17da3fbc0e101be 0x3840a24aa782b2 0x2ae60a788909557 0x1f9a420c1551081) (w 0x37c0a047e78982 0x17d406f85e89577 0x2afe171847a957b 0x15bc2b683270851)) (q (w 0x98e27a82631583 0xb8c42984651169 0xc0c17c83cc88cb 0xf240108a92916b) (w 0x8423d4a93879e 0xd5c3b34ac3803e 0x24071476786ba 0x22443074ac58006))) (q (q (w 0x12f416e88329123 0x2b1e24084729067 0x2b26227841d0681 0x2b2e06a80d90c5d) (w 0x512566c7f10e1d 0x1d5c3a94acf8046 0x1d72568c70f0eaf 0xc5c1a74ad385b6)) (q (w 0x2b5e18e831695ab 0x2a56cc2f905dd 0x2b140a241bf837e 0x2b7617b82ee95b7) (w 0x2b7e43e875b0e1d 0x2a8a570c10d0285 0x2b7c56d862f004a 0x5140a180b1098a)))) (q (q (q (w 0x21f421887630ec2 0x14c02a87fa8ec7 0x15622a84e880a7 0x12f43fdc48b09b1) (w 0xe2e2cf838a95bf 0x502571ca551245 0x36c1264ae5821e 0x24b62a9892c95cf)) (q (w 0x2ba600580070b65 0x2bae0f181dd000d 0x2bb60f181dd15d1 0x2bbe0f181dd110d) (w 0x1d2a578c1ad0351 0x1c0c579c00b000e 0x91452982a1001a 0x1c3174af5847e))) (q (q (w 0xa843a54af78016 0x2bee06c887495f3 0x192a57ccaf90ee9 0x60a57ec6630542) (w 0x2bfe0e981cf0986 0x2c062c885850815 0x742581c30f0ca5 0x2c003816502c6)) (q (w 0x1e463c88af4960b 0x250a57ac4150c95 0x250e0e981d1008e 0x2a32583c00d15e5) (w 0x1c0a584c2a103ba 0x1e44584862303ba 0x9b42aa820e8c47 0x103c2b8420f84e6))))) (q (q (q (q (w 0x1e4654089428e07 0x9ca540c00d1609 0xe5a3c8c1a30f22 0xd5c4cb4b058742) (w 0x2c00687469613 0x163c5844b0b800e 0x12fc5484b098b22 0x2c3603f87469523)) (q (w 0x1e5a587c4bf03a1 0x188c32182a115f6 0x35408a81468c47 0x1e403f81708f2f) (w 0x2c4e22a88a69623 0x1d1a586c0791619 0x265a58ac115022e 0x2c5e2c8858f06aa))) (q (q (w 0x2c6633b83870ce9 0x190a58dc0a905d5 0xb3c33a4b1d8542 0x8741374b1f8cf6) (w 0x2c8e0c581d09643 0xb2c23d4b25831e 0x2ca614489ac964f 0x144a595c3a10729)) (q (w 0x12fc254483b9076 0x1c842b7856d064e 0x2c7432d4b2d8b2a 0x2cbe2518a90963b) (w 0x50a598c07f028d 0x50406c80d50e76 0x2c82599c623053e 0x62c0e74b21842e)))) (q (q (q (w 0x2bec5354b35831e 0x188c14f829d0c82 0xd7435046239666 0x4543a44b3386aa) (w 0x13d259bc665022e 0x179a59cc5950e3a 0x17da59dc61d07ba 0x137a59ec6bf07ba)) (q (w 0xac0294b3f90ce 0x16442be88c49683 0x19bc33283dd1687 0x2d162f6865f0b9e) (w 0x197a5a3c49f0cd5 0xa7458548c5918a 0x1c2458e4b4995e6 0x1fc03c8af8963b))) (q (q (w 0x294a5a6c1451697 0x2d32579caf30542 0x73c0d28af901c2 0x91c5a58af303ba) (w 0x2a725a6cb1d0482 0x163405c84c3098a 0x37c0048005028e 0x199420a8608969f)) (q (w 0x2d4e0d682b496a3 0x2a4a5aacb1d03ba 0x2140e884c310ba 0x340ee8b4f16aa) (w 0x9041238b4d01be 0xf445a1485d963a 0xf9c3268b438792 0x2e430383c90292)))))) (q (q (q (q (q (w 0x1cdc2e68141146e 0x1406f8aff00ea 0x2b3c57f4a378542 0x17ac42e8a371696) (w 0xa8452981dd0c46 0x2d4c58e8241048e 0x91c1508a5303ba 0x2cda51bcb1d0482)) (q (w 0x5241e48b4307ce 0xa440a086090172 0x197c2e780df001a 0x21403a8b4b056a) (w 0x2d0e58e807f038a 0x2be40ee81a515fd 0x51406f802315e6 0x217451b85ed1686))) (q (q (w 0x2c7412082470c46 0x1ea418c85b490bb 0x187c327864507a2 0x15444ba45b5819e) (w 0x16d443c844f0702 0x16d62e685970c0e 0x16d432683dd093d 0x16440c181c710a6)) (q (w 0x71e2e686550cb2 0x102c24c849d0e05 0x191c32b830f08aa 0x131459c86530ca2) (w 0x71c0eb85950986 0xab40f581e90442 0x2cd457f8afd04a6 0x2be401f804d009e)))) (q (q (q (w 0x3840838a350e3e 0x16140a2814301be 0x2c7411985910b1e 0xa8442e86230bd6) (w 0xd5c4848a5c838f 0x87415a81eb0caa 0x19c58e85910b1e 0x50405c873700f2)) (q (w 0x173403f873b01be 0x16d615081c700ea 0x2c8a381c4c31539 0x94c0f187030352) (w 0x37c0a080b90b6a 0x1fc39d808500f2 0x188c12a8b1d038e 0x60a0e3c2a110ba))) (q (q (w 0x74c0e8807f0316 0x15f404288c48b6b 0x6a2381c3dd0b22 0x24260c581830006) (w 0x954484870303a9 0x1c0e33786230bda 0x2312484c0851689 0x7540c081a91566)) (q (w 0x16442be87031212 0xf7421b808704aa 0x71c2f6885d0cde 0x24240e947038c46) (w 0x217421b80870e06 0x2d1a381c623038e 0x2c742c8870303d6 0x17b442e866f07ba))))) (q (q (q (q (w 0x19aa381c623038e 0x25d41bb866708fe 0x2316225844f0eba 0x94c191821d0ae5) (w 0x11cc3ae818b089a 0x231422c83e50f52 0x11f433785970aa2 0x215c20d8b3e9213)) (q (w 0x20844624a3783d6 0x24242cb82210aa2 0x28dc335847f0cce 0x254a462c66f08fa) (w 0x2704165865f06ae 0x2bf4334845908e2 0x16442c785970aa2 0x2d2c42c8af89213))) (q (q (w 0xe0c1e780df01c2 0xb2c0bd822909da 0x19a422a86e908c6 0x19042c7858b0b0a) (w 0x19ac48486670cda 0x25d2114cb1d146e 0x7ac24884971452 0x65c129821d056a)) (q (w 0x188c46288350452 0x2c740e3885d0cde 0x118e0858aba8453 0x1c0c114c2290cc9) (w 0x55c11446e9838e 0x71c31185ed0dd2 0x113419281388453 0x42c09746e98842)))) (q (q (q (w 0x2ce411082528e07 0x50c0268b05166a 0x38438f8b4b0e96 0xbd438d83c501be) (w 0x112c43c844f0702 0x12fc043885d0c46 0x23160e38229098a 0x50c59a804d0351)) (q (w 0x254e1c88a9c9213 0x162c2be89911189 0x130c333847f0466 0x12fc335885d0cde) (w 0x199223fc1c70452 0x199c335847f0c7a 0x8cc11484c3097e 0x217433786230bda))) (q (q (w 0x2cd457f4229838e 0x3843a5804d08ff 0x1d40a2814301be 0x71c11485cf03d2) (w 0x99415a41c7963a 0x2aea42ec47f0453 0x1e400748c5822a 0x165a4c8c07f00ea)) (q (w 0xa7c3294a37839a 0x91c0034a5d8cfa 0xa7c39d4ab38482 0x1eb239dc07f161a) (w 0x1cec0a2814301c2 0x99c2cb47ad918a 0x1eb40e681c1056a 0x8a40e18596839b))))))))) (q (q (q (q (q (q (q (q (w 0x1eb40e6814304d6 0x165413741cd838e 0x2bfc1568ab11536 0x50c59a80e1022e) (w 0x71c46281cd028a 0x8a614182b4839b 0x7343cf8abb8392 0x7360e387ad038e)) (q (w 0x9ca53bc55514ed 0x2bfe08b81430092 0x9ba582c4bb08ad 0x2a3c1364b238aa6) (w 0x2a3c1384b358286 0x140c2b64a8f8286 0x9b4059820e9687 0x2a3e57f8a8e968b))) (q (q (w 0xc408187fd01f9 0x9940e7403181b2 0x9f415947fd856a 0x2d362628aa2968f) (w 0x2d3e2cb826b03ad 0x15b45a9c3270951 0x2d5e1108b558ade 0xacc0f581dd15d6)) (q (w 0x17bc01182830ffa 0x1fc0a18afb028a 0x17aa5acc29f0aa6 0x50a5accb5915f6) (w 0x1e43104b5b94d6 0x3f2310c25716b6 0x18842f54b5b8322 0x45c0a1462196b2)))) (q (q (q (w 0x1d1c14182b296bb 0x188c3cb8b5f96ba 0x1714584862e8f2f 0x26440f585b700ce) (w 0x2d8603c80850c52 0x188c39d8b63856e 0x9b23cbc7970f36 0x78c006827d040a)) (q (w 0x8a4102c1c103ba 0x17bc03c85e9022a 0x2d64310829f0f2e 0x2d9608a814284db) (w 0xa7c3cb8b5d0bd1 0x2d941368b590c42 0xca4031426d84da 0x50a310c12f0266))) (q (q (w 0x2d6608787978e76 0x2d7603f8b61055d 0x2d740e680e30281 0x2d64140814300fe) (w 0x2d6613680e5021e 0x50407181cd16c5 0x50c13680e500fe 0x19ec14f865096bb)) (q (w 0x2c2c14f8a5296c3 0x181c14f860a96c7 0x1e5e5ae879696cf 0x16442c28aa31511) (w 0x51452e8025022e 0x2d7653581070c96 0x16145ae84c51511 0x41c3258a5d0b22))))) (q (q (q (q (w 0x191c37a8b609513 0xd442cb8b4d0986 0x10543d88553089a 0x9452e8a89081e) (w 0x29ac324864b028a 0x2a263d681170b22 0x19e422683510de9 0x102c2c8840f082a)) (q (w 0x130c3b58b61061e 0x2c023b5c5910b0a 0x1132580c30f020e 0x105433c85710b96) (w 0x68c1328b01081e 0x7540eb867304d6 0x51401280231546 0x19d433b876b022e))) (q (q (w 0x41c544829f0f5a 0x2a2414f874714ba 0x45c5ac873b16ce 0x2c84159473b8f2e) (w 0x73c2ca8aeb04fa 0x1ff23b5c07f03ae 0x9ac2cb87ad8386 0x1fc0a280230ed6)) (q (w 0x1cec3cb81170b8a 0x5140118b4e84d7 0x1daa3fec07f0f2e 0x1ff40a280230f5a) (w 0x1dae39d879700fe 0x4ec07181cd16bd 0x1cec151826d01ca 0x18a23d6c7970ed6)))) (q (q (q (w 0x51403380851612 0x7a40f5800f0b6e 0x1dac317826b0e76 0x9ae3d68797022e) (w 0x9fc13e8b251501 0xadc15a8abb04ca 0x99442e8b5e84cb 0x1cec151876b04d6)) (q (w 0x62c00642658f2e 0x19da135c27d056e 0x174239dc64b053e 0x9923b5c5cd053e) (w 0x163c447479796ca 0x1eb639d830f0b22 0x9443ae83030335 0x1eb4508844d089e))) (q (q (w 0x297439d8b170f62 0xa1c0e081cb16c6 0x154c13882750512 0x99408a826d01ca) (w 0x1d43b587ab00ce 0x2cc0a0419b8f2e 0x99408a819b04a3 0x9b60e082b48337)) (q (w 0x74239dca370f2d 0x94413a426b84d6 0x94613281150e76 0x2cd413f820504d5) (w 0x16540cd87970012 0x99408a82510282 0x814133826c840b 0x66e3cb819b04a2)))))) (q (q (q (q (q (w 0x15ba102c247056d 0x2d5c159425196a6 0x752132c27d0aa6 0x9ae56182678302) (w 0xb22136c3fb0895 0x75239dc37306f2 0x10a23b5c01d0046 0xeb44b583210eba)) (q (w 0x1eae163837e8f2f 0x1eb60ea80490351 0x63c0c58173164a 0x1ff601980fe8f63) (w 0x20da42ec2830561 0x1e5c2b848378976 0x12ec26d47978ada 0x10cc4cb488f8902))) (q (q (w 0x297603381d2946f 0x125249bc54f126d 0x2a2626e84e10976 0x154c28682870ad9) (w 0x10dc38789ae9577 0x2c26123885c9603 0x208a58bc8670891 0xe1c2764b3581a6)) (q (w 0x2d5e10e853a96a7 0x14ea5acc5a31215 0x2d5c2b94b5d848e 0xdec1644b578a1a) (w 0x25cc00282ec96bf 0xc0c24b4b61872e 0x2d9e244847296cb 0x24525b4c4bd09bd)))) (q (q (q (w 0x165446b82ef063a 0x25ac14c857296d7 0x1ef62a887bc96db 0x4025acc15916b1) (w 0xf642f64b6f8c46 0xf642f54b718cde 0x159c15a4b738cb2 0x91c1208a5303ba)) (q (w 0x112c17f853f0a72 0x130c4224b75889e 0xe02267c539099e 0x12045bbc08500ea) (w 0x6b426785b51052 0x90452981dd056a 0xeb444a85390a7a 0x113c2258b750592))) (q (q (w 0x6cc52944cf90f2 0xacc15b82250326 0x19240e3853d0a7e 0xf44267864d07ae) (w 0xa8412b829d0c86 0x2de617f849696eb 0x78c0d9828f14a5 0x19240e382b3056e)) (q (w 0x190c2f58b7516e6 0x71e150829d04ae 0x17e214ec30f0d59 0x1b225b9c3d507b2) (w 0x2dce5b9860307ae 0x2dd635483dd0be9 0x21e422582ff1419 0x135c5564a0d889e))))) (q (q (q (q (w 0xe02556c2ff0926 0x1aca5bdc2c5058e 0x24da5b9cb7316ea 0x2e41e44b75882a) (w 0xf1417c88d496fb 0x1b0c1eb85fc96ff 0x18041eb86c69703 0x2e160dd8a809707)) (q (w 0x15ca5c3c04903a1 0x2e26163841b0952 0x8945b7853d1475 0xf443268a530446) (w 0xadc0ee81e30566 0xa8412b8b1d0c46 0xc0401d4a3b838e 0x4b40f181e916df))) (q (q (w 0x2c74227844b056e 0xf4451d862315f6 0x2ad20e3c1c704ae 0x2e1c0ea4a3b80fa) (w 0xb0c452873e956b 0x64c0c681d4970f 0xb0c18b86e69717 0x2d0e2a88b42971b)) (q (w 0x2a023efc0790fbd 0x2a6a5c7c45702fe 0x2e461388273034e 0x2e4e324829f0ce9) (w 0x28725cac4c30b2d 0x7c45294a1d93b6 0xd4c3234b9783ee 0x7d45294b998caa)))) (q (q (q (w 0x1ea42274b9b83de 0x9e40a982a8973b 0x35406c8774973f 0x2e8e12b858c9743) (w 0x172a3b1c3b50ec5 0xcfc38745cb836e 0x24861df8920867f 0x240a4d5c5531355)) (q (w 0x1d9438749038976 0x1f3625d87cc8ecb 0x2b7a443c00d110d 0x10c45004adf86ce) (w 0x29fe2618a7e9403 0x2afa5d2c0d91295 0x345794abf8982 0x1bd621986f495e7))) (q (q (w 0x237a4c9c2fd1325 0x147c4e148df8866 0x281e17e8a069387 0x11121c5c42f0715) (w 0x167c4ce44458b36 0x10b6216863e974f 0x28ea31fc4c5116d 0x5dc13248b78006)) (q (w 0x2046293881084cb 0x21a2018c1750061 0x167c4a048698006 0x28ee218840c9283) (w 0x242a516c71d1459 0x12fc2cb490b853e 0x28de25a8a369753 0x110a5d5c435076d))))))) (q (q (q (q (q (q (w 0xa7c5ac4bad8b36 0x23d62a888f496b3 0x24a254fc4c5153d 0x154c13149298b3a) (w 0x219625e886484c7 0x270a2dcc5530b71 0x10bc5d344318862 0x291e2158a469387)) (q (w 0x2632232c4c108c9 0x14018498d8012 0x10be21789408063 0x2a8a488c4331221) (w 0x147c4a74941810a 0x2e9e0d884a8929f 0x194432385231191 0xc5a5d7c4c3098a))) (q (q (w 0x744b14bb1809e 0x232e25788ca92c7 0xadc15981e31491 0x5442f586070c46) (w 0x16442be844302ae 0x173403f8b1d038e 0x15f6150825700ea 0x2b140118af1039d)) (q (w 0xad431181cd01c6 0x5140a180b1056e 0xaca524cb1d039f 0x2ece3118af1851e) (w 0x2c740ee81e315e6 0x173432a8a3904ae 0x71c2c881e903d6 0x73c1508257163a)))) (q (q (q (w 0x19342be8257163a 0x42c31041cf8542 0x30e004828d0186 0x23c04680291681) (w 0x764327861f0c8a 0x181c0a480a70422 0x7740f18af30186 0x95c58e81e90b9a)) (q (w 0xa643f80670542 0x11343c783190701 0xb420780bf1106 0x524048811f023a) (w 0x19140b5805304f6 0x17340ec864f0c3e 0x2bcc10881eb03d2 0xcb458e81dd03c6))) (q (q (w 0xa45a58143020e 0xb612b81cf0542 0xb3432483e7099d 0x196405f878f05e6) (w 0x8f40748057030e 0xb4015809101da 0x187c32281c70b4a 0x51406781d90c9e)) (q (w 0x1ac0e780291696 0x7a42e6814900d2 0xae1508257163a 0x22411989590239) (w 0x2f40a480e901d6 0x7a42e681c70056 0x41c58e8145019e 0xa840148b4b0286))))) (q (q (q (q (w 0x2ebc2c6402b84ae 0x43407080230c92 0xa840e38591146a 0x95c0a280cf0286) (w 0x14e5628118805b 0xac1988b030c95 0x16445a5802d0c0e 0x95c2f580290b1e)) (q (w 0x8c5d140298542 0x13141da80e3158a 0x2be2015c14510fe 0xac32480e11552) (w 0x13140a2814310fe 0xa8401486470e6e 0x78c5798bb304ae 0xa612b8b1d03ba))) (q (q (w 0x2bf4015c3850581 0x71c2c580cf0772 0xb44166864f0c3e 0xccc1988b4b014e) (w 0x1cdc2c7859100ce 0xadc0e686491492 0xa8412b8b1d0052 0xac20b8936805b)) (q (w 0x42c303864b0582 0xb44053802d0282 0x19241998331059a 0x73403387371696) (w 0x163c01482b71492 0x193c30f8b1d0b22 0x1fba014c2a104ae 0x201a015c1470006)))) (q (q (q (w 0x754016c1d700a2 0x15e1a884c50696 0x1a60f481eb1509 0x15c323806b9492) (w 0xa41508257163a 0x2c74035802880af 0xc1a035c2a104ae 0x50a044c02708d6)) (q (w 0xd3401381451516 0x15c0358647098a 0x15e01483510542 0x137426f81971709) (w 0xadc15a886b097e 0x1a42e683570caa 0xd4402b873700ea 0xa8412b8b1d0052))) (q (q (w 0x2ad40d881a88053 0x216c227405783a2 0x1ae17683cc80d3 0xbba046c0b909f9) (w 0x1442d3408f971a 0x2f60a6860a8123 0x125a05fc04d1285 0x2322054c4730152)) (q (w 0x2b82074c5910b16 0x1d40a240eb80f2 0xe841c0844881db 0x27a08ec2c5058e) (w 0x14ea08fc86d008a 0x204419416b8902 0x176c1ab8698830f 0x71e1c38a3a8363)))))) (q (q (q (q (q (w 0x13140e7c0831005 0x2c0068ab08423 0x8f60ee81e315d6 0x1c005800d0b7d) (w 0xa8658d847a84f7 0x1b1c35a8a010d51 0xb362a889888583 0x1e7a168c3a30791)) (q (w 0x5e41a642ed897e 0x9f454042ef83aa 0x128c2b842f384fe 0x128c41d89b8870b) (w 0x133e21087a8882f 0x1c005800d02d1 0x169e00681628afb 0x188612381e30561))) (q (q (w 0x15b239bc0d31401 0x200e41d87ef8aa6 0xf241e782f710c1 0x20ee1ec8a009067) (w 0x9462a982510fdd 0x154c40189ff0a25 0x14fa464c22104a2 0x24a1c2ff05fa)) (q (w 0x6440964001859e 0x287a4acc2b70896 0x9042be49898b2a 0x17b24ffc53b16ba) (w 0x113a50fc0290336 0x38455e4a3987ce 0x2141774a49876a 0x2c00685e885df)))) (q (q (q (w 0x1c2e24a85800e 0x592545c00d0016 0x18a2554c00d000e 0x2af6006800b000e) (w 0x293a12fc02904bd 0x1c0b18165097e 0xa4c527c00d0016 0x14ea57cc2b3051e)) (q (w 0x10f43314afd8a06 0x10f638786090cca 0x2c6e34c830f0d69 0x8123f4c5490fd1) (w 0x2be657c8b4183ee 0x11425a5c50b10cd 0xa0c5914b5d8eba 0x2e1614187ee9647))) (q (q (w 0x293a5d1c4bf1501 0x293e57c82470482 0x5bc57cc1831569 0x23463b788d09767) (w 0x19a2527c7d1149d 0x1b4a5dac5490a8a 0x14841164bb78a4a 0x166c2204bb98402)) (q (w 0x17b42cd88c29777 0x1d225dec70f0cca 0x2efe005800d000e 0x2f062dd8151001d) (w 0x2f0e005800d000e 0x2f160a8814d0b8d 0x4e4099804500c5 0xa4290881e978f))))) (q (q (q (q (w 0x207e014881e9793 0xc00f81a903a5 0x191a5e5c18b0306 0x3a4cbc653132e) (w 0x1c3c21d4bcd8016 0x2f3e21b83dd0b36 0x2c00680070b5d 0x2ba60068ae897a3)) (q (w 0x10f2461c8c30bf9 0x54421b865f06aa 0x97221ec6090b9e 0x53c1534bd38052) (w 0x2f5e10382cc97ab 0x5025ecc18f177d 0x12245114bdb803a 0x2f7628687ca9447))) (q (q (w 0x164a2bdc3870af5 0x149c3584bdf8052 0x283429f4be18a42 0x164a506c3fb0a7a) (w 0x26401d4be38e1e 0x10c0df40998602 0x167436f41bf8092 0x7a415a4be58b42)) (q (w 0x90c1258abc97cf 0xa40cd865e97d3 0x2fb619f859697d7 0xad252bc07514ad) (w 0xcdc1a64bef83de 0xd0404082dd0692 0x2fc62a7840a866f 0x1cca0bec17d03a9)))) (q (q (q (w 0x2fd657d8bf3821a 0x5025f9cbf30285 0x2fde0878a8f951e 0xb9a5fcc4ad0b25) (w 0x1d452842e78302 0x11cc5c580a897f7 0x26f608789bc97fb 0x1e62088c1110e65)) (q (w 0x1cc3f34bff8216 0x1f9e03a814280e7 0x1ab2600c4151775 0x1f40e94bf997f2) (w 0x3016086886c9807 0x1cca603c28117ed 0xdc426e4c0980fe 0x14f442d83f70926))) (q (q (w 0x1df41884c0b8a76 0x5fc5b34c0d8d66 0x303e01482a696cf 0x113a5f1c02917c5) (w 0x107439d4c1186da 0x1262609c44f0896 0x41c3d94c15861e 0xc0138940982f)) (q (w 0x183a60cc1d70c7e 0x5540a785f517fe 0x1fc03c85d70e66 0x1343994c1b80ea) (w 0x13f44678394983b 0x280e06a8a02919f 0x208a60fc87d0b25 0x33c5574823819e)))))))) (q (q (q (q (q (q (q (w 0x74c3b58c1c955f 0x2fd43074c1d8162 0x2c40aa814f0bea 0x2fd660d81450286) (w 0x18aa60dc1eb0569 0xad415b8291048a 0x308e5d486ae9843 0x29fa610ca751841)) (q (w 0x18aa612c17f0f5a 0x308453a81e303ba 0x1a5425a86ac9843 0x1acc5b98bac984f) (w 0x165a614c6a90e1e 0x2b6c08c4c2b9672 0x163256dc14310fe 0x2dcc2964c2d8046))) (q (q (w 0x30c64448bd2985f 0x1892619c24114f1 0xd546144c3580a2 0xd7c4524c298d52) (w 0x30e654a85f4986f 0x5040a180791535 0x30a42eb4c3b95f6 0xa643154c298d2a)) (q (w 0x63402b4c3d852e 0xc1a61fc24b15fa 0xd4c5dd4c41803e 0x6740bd8b0e9887) (w 0x1aac25986ac988b 0x140c6064c4782fe 0x6ec4274c0d8ade 0x31262458b3e909f)))) (q (q (q (w 0x15bc59c8c3f1879 0x30fe2a8850311d6 0xaa415381d90efa 0x1ac40ff86750052) (w 0xaa633086490402 0x1544615c5031855 0xa41548c389897 0xaa633a86490cc2)) (q (w 0xa9c3be8c3b187d 0x153c0148bd3020e 0x19d415489850d4e 0x3040994c3b8cc2) (w 0x1e46238733187a 0x6740e981d100fe 0xa412e825b020e 0x261425586a70a9e))) (q (q (w 0x97633086750552 0x5040a180d50e69 0x2f8412e85928553 0x1a9c2a787651876) (w 0x30e432486610052 0x19d432486610052 0x1cd64ae898e84bb 0x168435486b30d5e)) (q (w 0x2fca3b2c5a30b3a 0x1d44c2ca0315f6 0x1d9412e8bf50bae 0x141c47a4c398cea) (w 0x113449382c906fa 0x17d40ac86a91106 0x9745fa85d71872 0x3b261cc6750eca))))) (q (q (q (q (w 0x26142fa82351046 0x1d461c86b117c2 0xa412e8bf50bae 0x19d43b286490cc2) (w 0x1e4085873284bb 0xaa657d89850552 0x1d94405c0291015 0x112a411c5f5046a)) (q (w 0x1acc3898c2f14d2 0x15bc27f85030a0e 0x5ec40f49858aa2 0x12ac613808503aa) (w 0x8d44c286b117c2 0x97413b88230bea 0x192433a87650552 0x30740a1481f8cc2))) (q (q (w 0x42c6044a69828a 0x2f8a604c141028a 0x2ac0994be38a92 0x1e43998c090216) (w 0x131460f4c0980fe 0x152440f8c0914d2 0x208c4c286b117c2 0xa415485f5046a)) (q (w 0x97413b87650c92 0x4e23b2c6610cea 0x113439d809b0756 0x17d40ac86a90896) (w 0x207e5fa85d70552 0x1cec2ca83a90add 0x1aa4225844d14d2 0x207c15485f502b2)))) (q (q (q (w 0x1d945fa85d700ea 0x97633a825d04ee 0x1fa23b2cab90bad 0x97444847e98052) (w 0x207e0ec86750cc2 0x1674354826d0d65 0x9b633a881f0b46 0x112c22683f30e75)) (q (w 0x175c411c6a9103f 0x19d41368bf502a6 0xa92136c25d0c1e 0x9b42fa82350296) (w 0x9e4324802903b2 0x19d4330825d0c1e 0xa960ed873c84db 0x2024625884f11d5))) (q (q (w 0x97430782790052 0x30c239ec6750cc2 0x202635885490402 0x183c13c86490e7a) (w 0x1cf633a866104ba 0x9e401485511819 0x19d4330825d0c1e 0x9e432488090e7a)) (q (w 0x19d4330825d0c1e 0x16d40d6829a8e7b 0x223c2468c0b043a 0x2ea42af855b09b6) (w 0x140c2b7484f897e 0x2d2c26e48918aa2 0x216c47149858ae6 0x165c4c285570942)))))) (q (q (q (q (q (w 0x1acc35784bf109e 0x168c2ce85a10d52 0x9b6136825d0cea 0x54c2eb88230be9) (w 0x9b439e8bf50296 0x97612e860f0cea 0x50c058872900a5 0x9743ae80ed06f2)) (q (w 0x267434a405380ea 0x54c2cb826d898a 0x1cf633a870f0d52 0x108c35481591015) (w 0x1502405c2a90bea 0x2dcc24588e91796 0x158c2518057087e 0x103c25f87e51306))) (q (q (w 0x1aa40ac870f12d6 0x17d411a880b0846 0x19d412e86490552 0x12b45f1480b8cc2) (w 0x15443588be10d5a 0x202c357826d0b2e 0x1c3c35485f502b2 0x192433084230552)) (q (w 0x9b612e840f0cea 0x50c05888b90231 0x154440442a9828a 0xa45cf86a89013) (w 0x19d4330826d0c1e 0x14c3b2480b83b2 0x9b430781d91016 0x1aa23b2c6750cc2)))) (q (q (q (w 0x183c13c80290fda 0x1df433a866104da 0x14c5ea85d68fdb 0x9e4014877d0fda) (w 0x19d4330826d0c1e 0x183c13c88088efb 0x1fb439e8c228fdb 0x183c12e840f0c92)) (q (w 0x1cf633a866104da 0x9e462482a50d5d 0x24ba152c60f029e 0x1aac43e86ad0a4a) (w 0xa9425584c3098a 0x1d7420d80530bae 0x9b43b2877d0e7a 0x19d432486610052))) (q (q (w 0xfdc39f405384ba 0x1acc357826d8eba 0x168c2ce85a10d52 0x14e12e867500a6) (w 0x4e212ecc010d4d 0x87c2b98bc70656 0xa9614788c70442 0xa94307815104b9)) (q (w 0x1aa41ae870f0d66 0x55c222425d8bae 0x175c1ae8c210bea 0x273c30742a5881e) (w 0xd7412e840f054a 0x78c315870f0d52 0x16640f485d703ba 0x97635981eb0d5e))))) (q (q (q (q (w 0xa9622685cb0ae5 0x153c357802917f1 0xd9415444458d4e 0x111419f887d010a) (w 0x88415284230eba 0x1664147825d0566 0x78c0ee86af0c56 0x1acc029866103d6)) (q (w 0x12fc3d8425d8e26 0x18ac222c2b70553 0x1cf6029886b0526 0x91403a80851851) (w 0xa4c31582b714d2 0x130c31e86aa8ecb 0x8e439e86af0eca 0x29bc2fa814d0d66))) (q (q (w 0x192443582930c56 0x14c14a860f04ba 0x97402982b50d52 0x21ec5bb89088c7b) (w 0xa4c3158a6f0552 0xadc15a8883089a 0x974029863d10d6 0xa44028b248e7b)) (q (w 0x1ac23b2c2b704ee 0x1c745e989230402 0x1a9c2a786490eca 0xa4c2b3862b04ee) (w 0x9740298561051e 0x108c33088890836 0x97415a873d0c7a 0x904159425d80a6)))) (q (q (q (w 0x774315828f0c7b 0x814315473d83c6 0x1cf443582b50526 0x240a029c25d00a6) (w 0xc9c164425d86a2 0x138239ec4dd0fca 0xa412d41998332 0x1c8e067872284b7)) (q (w 0x1074210834100d1 0x113c210885a80d3 0x1164239441d889a 0x128416447658976) (w 0x1fb628588128efb 0x82a402c48913fd 0x141c2b748098176 0x208e1be844c9017))) (q (q (w 0x137a39ec3a70e79 0xbfc3ae484f86d6 0x116423b48899422 0x22e613b87e888ef) (w 0x2fc2471c28f0415 0x12944d0492f861e 0x2d7a252c4dd09be 0x1296252898586ea)) (q (w 0x15b24a8c02912a1 0x1ac24cec221043a 0xc0c4df49a18a2a 0x25aa4dfc79d15fa) (w 0x1e7457e88910606 0x29a61e8838a939f 0x112a400c8011389 0x11341b98ab990b6))))))) (q (q (q (q (q (q (w 0x2c941bc875c964b 0x3d404f4b259422 0x2d2e1bc872881eb 0x1b3a5afc14f0c1d) (w 0xa9a386c70d0fc6 0x12d435147e3846e 0x8dc3034b738db2 0x146428f86e096ef)) (q (w 0xae415e83bc973f 0x99e04182669797 0x223a5eac9c30dad 0x75a5f1c1bb0366) (w 0x12b435d4bf18106 0x12d425686a097eb 0x17541a985e097f3 0x148c3284b339666))) (q (q (w 0x7e426f4c018a4e 0x17aa0fcc36f091a 0x17ba11dc80d0476 0x17f2406c80d108e) (w 0x2aa2423c5f3096a 0x90c29e4aa98016 0x140c4914c098a1a 0x151c2a586d89817)) (q (w 0x30762a586c2981b 0x307e34f85450d45 0x308634b854b0d3d 0xe12477c40f11dd) (w 0x8dc2e64c238512 0x16942de4c278bca 0x1aa42d186748b4b 0xe1614c83848b7b)))) (q (q (q (w 0x9e4614c10917a5 0x181c28d861c985f 0x30e6240853e9863 0x303435c85450d79) (w 0x4460898110981b 0x2f36003800d1799 0x1ad261dc50b0a79 0x56c2e44c3d8a9e)) (q (w 0x26843594c3f82a6 0x225c36b46b3973e 0x2686517864a912f 0x28be06c806f0279) (w 0x19225bbcb770c39 0x1aae60086ab0a4a 0x16ea5cfc4151385 0x30060058007001a))) (q (q (w 0x16da460c10d1181 0x311e0058007001a 0x2d4a625c1530c19 0x4342e24b538402) (w 0x313e05d871e989b 0x19da628c4f309ea 0x5ec5934c538a96 0x315620a860a964f)) (q (w 0x2aa262bc4a11205 0x14842d94c598356 0x294c003800b001a 0x148428e865098b7) (w 0x31745db865698bb 0x19b42a686d8976f 0x293c36d4c5f976a 0x15f2631c6d718c3))))) (q (q (q (q (w 0x192a632c293051e 0x1b6a633c6bf0a36 0x2d52634c66f0a9a 0x1afa635c177051e) (w 0x1ada636c6db0a96 0x233a637c6cf0a96 0x15343294c71910e 0xa3c5394c738c82)) (q (w 0x31de1b084dc98eb 0x19fa63cc27f17dd 0x17b263dc5ff02b2 0x1b7a63ec5f70a9e) (w 0x17ea63fc6550a36 0x31c2640c5eb0a4a 0x2bda638c00d0afa 0xf743524af7801a))) (q (q (w 0x152c5434c838be6 0x17941ee85c6950f 0x10fc2208c8306aa 0x321e5548b22990b) (w 0x32262fa81570bad 0x2f142f381570b91 0x2a140a68c00978b 0x32361498bee9917)) (q (w 0x1aea647c1f50409 0xd4c3754c919386 0x10dc21f84411906 0x17cc0a6860c9927) (w 0x17fc0a68618992b 0x32660878272992f 0x4bc09a83af0195 0x32760f782ae9937)))) (q (q (q (w 0x19aa64fc8870f79 0x3272650c6d70a9a 0x145c3694c9d8522 0x14743704ca38a2a) (w 0x1a8c1aa85e2994b 0x27e44ba86f6994f 0xb2c4ea46f785c6 0x329436a49d5819e)) (q (w 0xe8c4b94ca39946 0xf32652c2e31202 0x1c2d34ca985c6 0x289c5aa45a78016) (w 0xb8c26086fc944f 0x2d465a886629957 0xb4641082d10a25 0x32b601283c11115))) (q (q (w 0x32be2ff83d70d5d 0x1e0a5c0cb810d59 0xf5c3074783821a 0x1b44f54cb18bce) (w 0x32d628b86da9967 0x5040a280470231 0x284180803c996f 0xa443e74cb9813a)) (q (w 0x32ee08681408f9f 0x2625d8c31d1761 0x36c5244099802e 0x98601482609493) (w 0x255252bc4bf14ad 0x10ac5ba49558866 0x2dd62628bf08857 0x25020fcc4bd03f1)))))) (q (q (q (q (q (w 0x5dc0614941898a 0x256612289588187 0x105a47ac41b11e9 0xe7c08e441782ee) (w 0x2e3e38e8b8e823b 0x15ea401c5531005 0xb14624457b8a8e 0x2d4e2a38b5297e3)) (q (w 0x14b2478c52311e1 0xa7c40c4c498b36 0x24260b989089033 0x2eca19bc2c5066d) (w 0x12cc4074bb382e6 0x621a8000901f 0x2ee221ac4c514c9 0x10cc5434a658052))) (q (q (w 0x23d628388f4950f 0xbba2bdc5270af5 0x149c5a942ef898a 0x20662ce881896a7) (w 0xcda252c1f30949 0x151440743378006 0x62918000901f 0xad2291c2c50f55)) (q (w 0x844fa47ab8126 0x10542e449f592c6 0x221c6434bb98bb2 0x105c2ca84dc990f) (w 0x55c2f64cbd8946 0x133415a4cbf8b9e 0x2a4c0158a9c899b 0x113c47c84028057)))) (q (q (q (w 0x330643d83810807 0x263a5b8cb710cc1 0x33162258cc387e6 0x331e22588210549) (w 0x21ec2278a050805 0x113c41f88b28807 0x1ab41ec85fc907f 0x185408486b69167)) (q (w 0x19841ea8664940b 0x1b4425b86a08cc3 0x12cc36946e58dca 0x2dbc0824cc98db2) (w 0xa443bc4b6f889e 0x19a425986669997 0x18542598616999b 0x1adc25986b8999f))) (q (q (w 0x334e59d861299a3 0xd2a66ac51717bd 0x24ac49b4cd78382 0x130437b492b97a6) (w 0x11b623683ce8def 0xdcc39d87a90e71 0x4600882c886e7 0x74239cc4b50d39)) (q (w 0x198433747ad8f5a 0x33660f182b68cc3 0x2a1a66dc4150d7d 0x331c15a4cdd8212) (w 0x215a66fc423052a 0x68c5544ce18eba 0x74c0d78cb899c7 0x33960ab85d0835f))))) (q (q (q (q (w 0x2646586815b1321 0x339e32d81590bd9 0x502674c0ed1665 0x314c33e4ceb822a) (w 0x33b61458bf698a7 0x33be08a810f0b75 0x4542db4cf1822e 0x153433e4cf3822e)) (q (w 0x33de67285ee99eb 0x33e63a5854f0c5d 0x13da67accf50cb5 0x13241554cfb871a) (w 0x151434044c98886 0x315433b4cfd8cfa 0x1326264859298ab 0x19f433b88ad0ce5))) (q (q (w 0x45408b85be915b 0x33fe16786a28b7f 0xe5c162839f00d5 0x19ec259867c80d7) (w 0x274e02889d29a03 0x340e2d784b30b89 0x28041dd8cff0da5 0x1ae0358a9c99ff)) (q (w 0x11ba45fc8bf0591 0x24541a382c3063e 0xb1c1b088be88df 0x19ec499867c9a0b) (w 0x86e10d8a609a0f 0x1b3a530cb1f0ce5 0x204c1a347398e72 0x12cc25b869e963f)))) (q (q (q (w 0x23239cc7391a13 0x5642e3408d816e 0x54c67740b782b6 0x1742677cb15022e) (w 0x30fe61f860b02a2 0x342e04184c50b19 0x343635b84330d39 0x27d254bc005152d)) (q (w 0x10cc35049f5800a 0x12f42374d0f8d76 0x344e21985d89a23 0x345626280851561) (w 0xd32283c50719f5 0x1ddc0054cfb8096 0xe344244777847a 0x2d52424c35f0682))) (q (q (w 0xf944e84d178536 0xf7c1f288be93a3 0x346625e836b07ce 0x346e32f84330cc5) (w 0x27dc5158169157d 0x344c2ea49f785c6 0x1ea4191896e9457 0xb643ae496f87ce)) (q (w 0x171e0a785c69a27 0x24924a5c0e11295 0x10cc35c4d1d8216 0x34863ae870e9a3f) (w 0x172268fcd1f0d3d 0x278a2e4c14b02aa 0x171c2f349e381be 0x17840aa85fe8b8f)))))))))) (q (q (q (q (q (q (w 0x349606c88149a47 0x10ce35184330d79 0x1c3c56683e5089d 0x100a694c87d1a4f) (w 0x2b3438787291a4e 0x100e69484c51a52 0x27c05181b500c9 0x349e0aa800e959b)) (q (w 0x14f444a882d09e9 0x34a613b8a94905b 0x21f2695c48111cd 0x1c3c22783e715a2) (w 0x20d44c944038806 0x2b46201887d1a42 0x28ac4bf884110e5 0xddc1bc82f51a1e))) (q (q (w 0xcfc0c482371a42 0x1c3c438887d15a2 0xcfe42f84030642 0xcfc69089cd1325) (w 0x21f4201870f088e 0x21f442b870e867f 0x21cc1f4844a939b 0x2b46225870e90e7)) (q (w 0x28ac3cb81551261 0xf7c3d4873b0646 0x15445f681890896 0x1c3c43e84030b22) (w 0x164642f88710472 0x21023cbc17b1791 0x29fa420c8710472 0x2a02498cb791452)))) (q (q (q (w 0x11cc0e2817f10d6 0x11c3bd81a91262 0x27e41e081450282 0x275427649318806) (w 0x343422a8a651196 0x80442081891262 0x16542a98a2b1a36 0x112c1ef896f0e76)) (q (w 0x8e42c884590866 0x21f420185830b12 0x2734687885f10e2 0x21cc3878d1f067e) (w 0x62619f887d0e1e 0x624219c3e70895 0x62619f887d0e1e 0x62419f88830e1d))) (q (q (w 0xe841d684f88313 0x100c3a8870e867f 0x1ea456844f98312 0x13e4387840306be) (w 0xea43a944f98312 0xd7c20d85531232 0x6241a0836b00a6 0x13e420187630e1e)) (q (w 0x76c0a782aa8313 0x100e3d4875283b7 0xe841d6890111b1 0xd941a0844b07ce) (w 0x160e0d3863e89f3 0x162643f80e30289 0x164611c80d314c9 0x214a387c11710d9))))) (q (q (q (q (w 0x87c066475180f6 0x1d723b1c0ff0206 0x17242e348419326 0x17b40a586088b8f) (w 0x21b628d865290bf 0x190a2c9c1890b25 0xc7418a4871901a 0x2fe425886d6862b)) (q (w 0x21f602b84dc90e7 0x232e010801d0799 0x2c0246cc51b1221 0x1ad433b85f7167a) (w 0x24c629289109233 0x1a64339815b0ba9 0x17640ad867692df 0x27560ad85de939b))) (q (q (w 0x19da4fcc18911e5 0x5642fe4a2b954e 0x62421f4aa78cfa 0x21b643686da95a3) (w 0x1b0a5f6c9370c2d 0x5542ed49d593aa 0x19f205bc0b70bf2 0x1a5a686c673096a)) (q (w 0x19ea687c6b9096a 0x1b0a68dc673096e 0x173268fc699150e 0x192a690ca7b12fa) (w 0x21cc34f4d2d8a4a 0xde42274bf997f2 0x34be0c48bde86f3 0x1862698c06d0b89)))) (q (q (q (w 0x1712699c6d719ba 0x14943234d35980a 0x14943294d378d3a 0x9044fe4d398d9e) (w 0x34ee29e84f309ea 0x214612388510409 0x81269ec1890881 0x25ec0a04d3f83c6)) (q (w 0x62439680db1526 0x1a5c1a986ba92f7 0x33661228cd89527 0x2fb2696cd2d0d6d) (w 0x2fb60c480291222 0x113a6a0c9e31541 0x2f7a6a1c41b10ce 0x1c540c482570e0e))) (q (q (w 0x25fa6a2cbf9172a 0x35126a3c72905ea 0x1b3a6a2c5511a86 0x16743524cb5996a) (w 0x4244974d498ce6 0x6242ce861d0db6 0x24bc49b860a925f 0x167433b492f8312)) (q (w 0xe0c6a04d4b8d7e 0x103c4898457125e 0x19fa497c2570846 0x1c123e3c7c717ca) (w 0x24bc3e3470585c2 0x15446a28d491a96 0x1ed40a98c30925f 0x230c36d47b58f6e)))))) (q (q (q (w 0x230e0c489110d86 0x10fa5f2c89f10d9 0x35160c486b5167a 0x320c4d7c9af0be5) (w 0x230c44f8cb49a9b 0x1b0a461c189081e 0x1c544884aa7954e 0x103c48c88c3154e)) (q (w 0x34c42ef48c38f96 0x41c1aa82e1027e 0x1b0c204844112d6 0x32d60c4840f1222) (w 0x275409f82e11a61 0x102433e810712d6 0x10260c4840f1222 0x2f7a6a7c5511751))) (q (q (w 0x1f2c12b87070ee6 0x184a5efc18917f2 0x324c3618d5199ba 0x2e7c3db4c938312) (w 0x324a618cc7f1862 0x2c6c4794c938f96 0x23ce0c486c30c26 0x25a41c18c3117d9)) (q (w 0x30c65ef87cb1926 0x1afc35a8c430d75 0x30c60c48bdf1862 0xb2c30c86e30c25) (w 0xe0c54383c50212 0x371c30f17da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,155187038290201026915322813789035655872546),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,8523368657785053659340),(9,6612337908430164117279736798462024),(20,516155),(21,69521167673662056581791894),(22,8781564512076563792014),(24,828755250638954631),(26,954875282531164297),(32,1949819),(41,14362820694),(42,36876591452328371157786674),(43,1071987015925760166),(52,1121520017106133149),(53,73148498557346151113310342),(56,1071953479478681735),(57,1040445877024596103),(68,15637995687),(70,1126033512673271955),(71,589328979830607670111020073094),(72,589328979830607654717857292422),(75,7379494858986439647366),(76,114910240563337),(84,74962256325246109491724454),(91,1008889889078911009),(94,7084252339176946802713),(95,1071953478740492427),(97,869294244422115472),(116,3800425643785434161174),(117,1286283),(118,1228945),(120,8117544759873340907660),(121,55919313100224310939861132),(122,65591900248762061748813964),(136,7896048723000072126550),(142,8855450582408893153424),(143,936828446616674440),(145,954867036932235413),(150,8154433764214355206280),(155,923333041904107668),(174,531485236149411875),(176,14832836817),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,1121530463808970936),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,136355079839911),(190,1071953479679983751),(193,126455112851590),(195,132505044328583),(196,95),(204,72846488431829688402452620),(205,1531967),(212,102266125508746),(215,589312657819234192349188964486),(216,8265069165717538734161),(223,71333560143779537324466315),(227,4501523517975896342554),(230,14429921343),(231,1071971074416238727),(237,38689795484596856347140113),(252,1121528812259319953),(258,136902151110825),(261,102266662445202),(262,133053390684339),(263,6936818043812565958802),(264,114363102060679),(265,921064265893571236389595021394),(269,137453718905011),(276,12953542832),(285,136349642924089),(286,1071962826267304078),(296,1099010263091732652),(298,136351858401432),(301,549472143847866410),(302,1121528814205984849),(303,549472143847800858),(304,549471593488007194),(305,604188189753744407067167522971),(306,131954348875957),(307,1071983718800162951),(309,1071983720075231367),(310,136905372737757),(317,1116991675178483832),(334,963820353808359499),(336,71939609680763667063554182),(338,1099002018902016177),(340,132503634911401),(352,8929233055646141317142),(358,133605830860978),(360,9150688575523980214422),(362,6612357715470792692375182931247176),(363,302092130261716851470801526863),(371,1071983720075485319),(374,1974459),(375,1117020814652858544),(377,8781519477730228699304),(387,128108541042822),(390,1071983718934585510),(392,4464404833902378024992),(393,8744779075131332714570),(394,14832746699),(411,123708951306375),(413,8818557095911009960143),(415,1094498969097773234),(416,123709286916303),(436,116562259992721),(441,1013428127685329041),(444,123709555286161),(450,1126032412759138461),(453,508960090113040416),(502,968384431072116872),(511,9150634522432981614804),(513,123709488226508),(516,11249921196771337179629881077419564467805446148704729926451233),(523,9224489062619445428397),(526,136904298856605),(533,436899197137412125),(534,436896997308817433),(535,4501537040870077489214),(536,517963990832963654),(537,136904298954967),(538,13960339654),(542,62266542601589535667847226),(546,1085473625552060585),(555,1884387),(556,1982691),(557,1639371844329504812),(561,14429692051),(562,1040449725315334286),(566,8818584123556088135830),(567,74962293218733705947373766),(571,1089998668676251814),(575,833262699496456326),(583,1121530462131003561),(591,4169401061505165893649),(594,9187564047073665196177),(604,14352071353534306369614),(612,174244844984060350260004697923757833388064),(614,1085498917742190780),(615,1013431426757615773),(636,75264487721594724554514639),(640,1675405039931916340),(643,1126033511935549618),(647,1121515068766748853),(657,1008923428546789520),(701,4280162589091381600311),(702,124806650757288),(705,8486434621843127230598),(707,14563532854),(708,117657945882758),(710,1071958977036796042),(712,4464630027627574779929),(713,576527830432464958),(722,13466420430076284846086),(723,98967590600871),(724,13761568335255637671942),(725,3187015),(726,15089887040847405711394),(727,1035908187906162790),(728,1261707),(729,1089951383434608754),(730,1071983167567954090),(731,1080944184179867760),(732,106115422830746),(733,702641815480746012),(734,1008923977161121878),(735,1116995522328051832),(736,75264672261105151725215952),(738,80273610948714),(739,702645114417717281),(740,702640711069343769),(741,15906513073),(756,684627416971264024),(770,544971292731129894),(784,136902151209129),(785,12416393279),(786,13893189830),(787,131404593070223),(788,927821796849270862),(789,963869287847886934),(791,80273610948698),(793,1008912431484043360),(794,508960089509019662),(795,1085498916937081041),(797,4243165518152532975642),(798,136902151209141),(799,1035941725158359174),(816,9150593984536695742522),(845,106115355795602),(853,15436791927),(857,136355683942519),(881,2676394352717952928381045291089852572973523003),(882,131956832059503),(883,1071970524325290126),(884,1013422628717961364),(885,9150666047626010296409),(886,38689795484596856347164689),(887,316946804609817446646217383953),(888,119311441690777),(889,38690127764709004070862910),(890,3948067152569081397327),(891,74962330121229603585056975),(892,8781623074816718921863),(893,119311240405195),(894,8781627576767011668110),(895,1080949679992873053),(896,10268819591),(897,846763051541749900),(898,968386083560824967),(899,1523835),(900,12482781247),(901,136354878636151),(902,16108011631),(903,12550545547),(904,16643973207),(905,16644751479),(906,16644882551),(907,1094477525801844870),(908,134156727894226),(909,118211527385238),(910,1958115),(911,102266997989522),(912,137455329452203),(913,6825975415691614281778),(914,1126036812349456562),(915,4169401061505165950993),(916,123709018415257),(917,132506252411087),(918,14429659278),(919,14429667481),(920,1695898),(921,963850593868234838),(922,136905372737756),(923,4243161012903638130713),(924,15436726383),(925,123709286916241),(926,8892402621749917253808),(927,132506252411081),(928,990898031430893708),(929,1008911882130563130),(930,123158188269658),(931,864771402066083904),(932,1008886590141939808),(933,837749804301860922),(934,837755852756664378),(935,1013426478418354380),(936,1040449725315760267),(937,15101264079),(938,1040449725382910154),(939,16711950543),(940,15101190349),(941,15101190297),(942,15101305032),(943,137453719003309),(944,9597304910),(945,65289816381322892860866696),(946,1090003616545956006),(947,67705232991777178549624849),(948,134704738697416),(949,130853696102535),(950,1013426478418354376),(951,121510196510920),(952,1126034062026875085),(953,136353267245134),(954,80273610948662),(955,8781519472781151027339),(956,12953551021),(957,1581229),(958,132507057684680),(959,1117015867252219958),(960,1117015865775882297),(961,13892821131),(962,13893066891),(963,123705326420022),(964,10403078286),(965,130855776682154),(966,842253403660337206),(967,14315123807345938333762),(968,9224443996932733796525),(969,123709622001783),(970,1532043),(971,752164363649351735),(972,10336018579),(973,12550611091),(974,136905506881720),(975,1949883),(976,1126006022265520282),(977,1085491219147604166),(978,102814740168794),(979,10335993995),(980,123709622509772),(981,869298091907473549),(982,1071958977708130470),(983,1116998823077904536),(984,130854367469737),(985,13892796566),(986,9150593972440054816801),(987,136354475204704),(988,132504104698040),(989,1071984270166999209),(990,136905506963634),(991,1121528813467664568),(992,36876480672772091640733722),(993,1117010363989803073),(994,136905507012824),(995,136355549544577),(996,136355549806721),(997,136354475802753),(998,132506654916777),(999,132504104575133),(1000,16174817453),(1001,1089997560506671187),(1002,8929061886975671803965),(1003,1089976668779077696),(1004,995414279334830278),(1005,121508115734677),(1006,1117019166458519654),(1007,130854434504843),(1008,74962293218737005958398120),(1009,38690090632502035968614432),(1010,1085498366644265136),(1011,1261713),(1012,517946946456313882),(1013,136352328261805),(1014,1121531013564604623),(1015,134156257820859),(1016,15101198536),(1017,35667554709024130031992854),(1018,7896039728446677811286),(1019,118207634554970),(1020,15101255888),(1021,9187564047075276095689),(1022,7969898747490334834833),(1023,1116998267818156087),(1024,323987033015425018749485356989104517898338),(1025,9150675061424751337652),(1026,75264635322574957832405161),(1027,102266461053066),(1028,116010960453811),(1029,1126033512271093948),(1030,1116998270905163831),(1031,517972787932512298),(1032,4722911482202070376473),(1033,132505379938511),(1034,13892763783),(1035,596759038729692485308101558416),(1036,544971292731113504),(1037,130851413516327),(1038,38688024583653332080656413),(1039,123709823328401),(1040,1117027414004408500),(1041,132506252443793),(1042,5571448169104933314598),(1043,137454792966325),(1044,130854568697998),(1045,130853293596814),(1046,619045284278066755054710816920),(1047,9224489062619445690573),(1048,7121204400513036157064),(1049,995413729243398294),(1050,1990894),(1051,1085497268072218825),(1052,8781695141208057757735),(1053,4464630029828476837910),(1054,1085491220020134095),(1055,68009751991583457846370444),(1056,1089994819714605265),(1057,14430101639),(1058,9187577558973267247304),(1059,113259899117592),(1060,8966131047950527881366),(1061,1013431426354913487),(1062,123709890961623),(1063,8892402627797768069296),(1064,136903694753961),(1065,1040449725315760270),(1066,38690090871222506590363704),(1067,132506252443863),(1068,130853024940171),(1069,136904298930380),(1070,106115422945456),(1071,6862891440529069260833),(1072,121510599164104),(1073,13960339658),(1074,1085485721589465289),(1075,132506252378321),(1076,62871522186868501603516555),(1077,12953493680),(1078,16643973226),(1079,8117436682278578323596),(1080,1116998270905221177),(1081,131955220668495),(1082,1228935),(1083,1761415),(1084,15101264077),(1085,1117016417008984216),(1086,8892402614601011036326),(1087,1204366),(1088,12953518253),(1089,15101296841),(1090,137454792941781),(1091,98968060395688),(1092,136904835866845),(1093,977398780709625990),(1094,3579091739248066830368),(1095,1121528814205984944),(1096,136905506914492),(1097,553978492321464352),(1098,136905573990569),(1099,16107135088),(1100,123709823754385),(1101,38689980154724318236598334),(1102,36876591438814822623879230),(1103,36876185524866912287866959),(1104,9187564047074940551344),(1105,9150675063077240275156),(1106,123709622419609),(1107,36876296263881448235851818),(1108,72846562326914918312706221),(1109,1126034609567867050),(1110,62266763809368544054345754),(1111,16309403835),(1112,134156727976156),(1113,963853891262038105),(1114,128107534688406),(1115,118211460325515),(1116,851243555451494426),(1117,1071971074416623761),(1118,13892763793),(1119,74962293218733706215817416),(1120,86321730297995),(1121,41210733378205169779833936676737638462),(1122,14429937811),(1123,12953518237),(1124,614092315121305111339552153772),(1125,118761685377159),(1126,9187577559523492823249),(1127,9224466535823403532434),(1128,8154433776310325674119),(1129,1071971074416656519),(1130,8486475169637500305608),(1131,71939572733229025648525512),(1132,38690090821669164511903799),(1133,1121520017039089872),(1134,38689795628729639025442895),(1135,4243215057748501389391),(1136,130307229155533),(1137,869298644415045778),(1138,9187550532427432263849),(1139,71939646596776410427867342),(1140,1121530463808970968),(1141,136905507045596),(1142,15101296721),(1143,8154438232074015719456),(1144,3948071662766516789327),(1145,67707446659591926721503291),(1146,1094506665947603148),(1147,133606502310101),(1148,15101239504),(1149,9224241334399142174874),(1150,1085498367919128681),(1151,1099011915580711112),(1152,1040450275608510671),(1153,1121528814205984976),(1154,1228939),(1155,1728659),(1156,102266997907598),(1157,4722659247085215547417),(1158,4722803380417381130272),(1159,38690127728669760617431095),(1160,4722897966455654572094),(1161,16779190503),(1162,1071971074416672966),(1163,16779108559),(1164,9150593972439786160218),(1165,1126003273486450845),(1166,120956816359563),(1167,106114483200145),(1168,14564352151),(1169,9224471048769685340372),(1170,8117522241875204046988),(1171,123708816728209),(1172,4888650045273050160951217225138208),(1173,340322913303737522867591091067267773079578),(1174,129757137608891),(1175,5030639288574938747051720830353467),(1176,38689574294820702134976567),(1177,36876591452328371157786706),(1178,16779190479),(1179,3468402267056396263453),(1180,589328979830612178112788103307),(1181,589328979830612178112855236808),(1182,71939572733229025648541896),(1183,106115422847129),(1184,13893157002),(1185,136903225057464),(1186,16617195862012337906097615151594356742),(1187,2028466291749552967052931537059858),(1188,9039454100151123853394),(1189,14429593735),(1190,36876480744838482845556810),(1191,38689869474259875979255870),(1192,4722884457306845331515),(1193,73450730012249808406995078),(1194,481935193277063238),(1195,1163287),(1196,1013428676367556761),(1197,9224493565118152016072),(1198,136904298954965),(1199,4243174525901812154442),(1200,66498742345067553988214924),(1201,118211594018951),(1202,3579091739248066830365),(1203,63775338472162517446254671),(1204,118761685926041),(1205,14832697501),(1206,7785075489943191248970),(1207,8265069192107898028065),(1208,12953452701),(1209,1089989871509602502),(1210,1089998117913944265),(1211,8892402627248079315142),(1212,1085494518957662409),(1213,69521167655618516718682203),(1214,132504104698001),(1215,118211191816345),(1216,1085498367919333575),(1217,1085498367919333552),(1218,132505379938449),(1219,133605831139541),(1220,9261387053816065310918),(1221,1040450275608019079),(1222,1126032960300204171),(1223,132506252443860),(1224,864771402401325089),(1225,133055337078985),(1226,65289816507438526236926088),(1227,62263738417238016719765518),(1228,132504104665233),(1229,127008090284167),(1230,137454792679605),(1231,1126034063436251341),(1232,1007670),(1233,136903762043084),(1234,1121523315976560841),(1235,136903761952921),(1236,136902151110809),(1237,136903963140277),(1238,9224462011331243311274),(1239,510077238945813768415144951873),(1240,8892393620597372199057),(1241,1126034063167815853),(1242,75264598451603160558043323),(1243,38689205319407381120557085),(1244,1126034063435989165),(1245,123709555286215),(1246,113812004118673),(1247,9187573055373639614641),(1248,1044962122311327951),(1249,508960090381475872),(1250,71939572746743123132670154),(1251,1126034063100682449),(1252,134704336044232),(1253,136905641001160),(1254,864770299802632225),(1255,1121529910496002205),(1256,1089994819311886537),(1257,1071971074416402571),(1258,1008885488482263073),(1259,1008927826257715356),(1260,136902151209113),(1261,121510599155912),(1262,106115422691473),(1263,9187564043225576104141),(1264,1071971074416656523),(1265,133605160050835),(1266,102266997989527),(1267,1126029663778996424),(1268,1117015867454570701),(1269,13624262795),(1270,8781618567368733720777),(1271,103916332540050),(1272,121510196502728),(1273,1121530463137759433),(1274,1089989317391147143),(1275,8523368657784717525126),(1276,414381198463688733),(1277,1121523315305160857),(1278,8966086009753687195827),(1279,9187577554575019221164),(1280,517963990832963606),(1281,86321931640974),(1282,1035913683047768091),(1283,132505715466441),(1284,1121526614914212056),(1285,136903694680245),(1286,136904298659993),(1287,4243165518152532975645),(1288,16711950544),(1289,15101264072),(1290,1126033512270889141),(1291,15101264085),(1292,132506252411089),(1293,72846562326917117336223944),(1294,41377110018846246454928697825976492232),(1295,10201063448),(1296,1121520016837714127),(1297,1121523315305357481),(1298,619045284167363769315849011405),(1299,1126034063368880305),(1300,1117024664621359281),(1301,864774697849143329),(1302,124806382076039),(1303,84672664182919),(1304,13825335350),(1305,136353335009399),(1306,86322065752118),(1307,481935193277063182),(1308,136904298914000),(1309,4501415429385480650778),(1310,38689205319406831364472861),(1311,94018647244934),(1312,1071962825327517838),(1313,123709890822301),(1314,133606837903547),(1315,436899197540114461),(1316,118207634554904),(1317,78621591609398),(1318,16309428455),(1319,16712081601),(1320,12550643854),(1321,98967590600758),(1322,1126033512673779925),(1323,16174629009),(1324,8892402628346449805454),(1325,1085498363691221134),(1326,130853696258063),(1327,119311374639250),(1328,8486466157489234174016),(1329,16107036726),(1330,517946396499173398),(1331,8781582535822331199626),(1332,977343248056573984),(1333,102814740168758),(1334,123709823770769),(1335,106114684625049),(1336,106114214731921),(1337,106115490029721),(1338,106115020071065),(1339,1094478076094660755),(1340,106115221594269),(1341,869298643206905910),(1342,990895282651816076),(1343,127005405561001),(1344,1071955679173247144),(1345,8892402629995650326701),(1346,810742502202212376),(1347,481935743771074586),(1348,74962293209714411527602344),(1349,98967590600810),(1350,869296444452053046),(1351,137451571470490),(1352,1117025214578606253),(1353,1080977166776877137),(1354,38688024583653881769361433),(1355,1089989321216409735),(1356,8265109701964690702432),(1357,98416425255046),(1358,8486470663288824971398),(1359,8486434621294243856518),(1360,9224466535823135162514),(1361,1071970524056371338),(1362,1071958977036902542),(1363,1008911879848673313),(1364,98967590625448),(1365,14429569159),(1366,8597218681173321253006),(1367,6161892629038070423602),(1368,1071936985193595014),(1369,1121502422503882887),(1370,130853696225419),(1371,9187577559522083479729),(1372,136904298954956),(1373,136905036882101),(1374,927840490828922958),(1375,1040455773166624934),(1376,9224471038323385139356),(1377,1071983720074961031),(1378,117657945956491),(1379,9187564047074940698790),(1380,1013431426690441373),(1381,84122774093914),(1382,62871669594184056575180936),(1383,11208343687),(1384,576514084792107040),(1385,1040455223813464263),(1386,8781582536372087013514),(1387,14832722058),(1388,1049465171377447046),(1389,963872585308897422),(1390,1035947225669755014),(1391,1121528814205788361),(1392,10537255051),(1393,9224471048769685364950),(1394,12550643862),(1395,7932964744540468871319),(1396,1089970077414260850),(1397,106114953126023),(1398,8929093425371431452786),(1399,869293696142942354),(1400,12953518261),(1401,837768498281513023),(1402,53332555513885),(1403,98967590600794),(1404,8781686103768340455558),(1405,1253511),(1406,136905507012792),(1407,137451571470475),(1408,436899747295928345),(1409,50033081278518),(1410,16175194339),(1411,837768498281513018),(1412,1121502422638133417),(1413,864790096045736000),(1414,105562915332160),(1415,132502963699878),(1416,12147900559),(1417,302092130261712345671345496106),(1418,864793943195304000),(1419,1085491220020134100),(1420,963875881091752000),(1421,1008919573410086987),(1422,12886425663),(1423,8892402616801443791046),(1424,1126002723596443818),(1425,106115422896298),(1426,16711950481),(1427,1071983720074371111),(1428,9224462010781017677994),(1429,121510397894802),(1430,134156459147435),(1431,136355616964781),(1432,10335993991),(1433,1080977169931051089),(1434,292188609098676389906676637721),(1435,1008891537675518010),(1436,134156728000690),(1437,9150287705671201398812),(1438,1116976276981891161),(1439,8892402627797768110256),(1440,136905372475561),(1441,136905507045564),(1442,6936818043812565958807),(1443,106115422945461),(1444,58035302341040122541260863),(1445,123708548259985),(1446,113812742193290),(1447,1071959526792716430),(1448,1008908581582118970),(1449,4243192539750297198647),(1450,1126034063368880300),(1451,1121526065158389941),(1452,436884901674221593),(1453,6789199049178161004692),(1454,123709555343560),(1455,7895909072372920229905),(1456,599232500218713724553526886600),(1457,864790096045735999),(1458,1117024664621359272),(1459,1121527164602957993),(1460,1085495067505451184),(1461,621515421110313504439887528070),(1462,1099008064873668765),(1463,557138306461838821665126088838),(1464,9150548933144977547322),(1465,133054732320879),(1466,113810863341703),(1467,1116978473857392668),(1468,1117024664621293736),(1469,1080981022584717456),(1470,972895727415115923),(1471,8597218685024632193230),(1472,1008923974476578905),(1473,8929233021562488823895),(1474,134156257861819),(1475,132506252288153),(1476,9003092095590183960748),(1477,130857521455246),(1478,1071970524257697930),(1479,1022416083272171687),(1480,9224218816399394660486),(1481,117660629778495),(1482,2048231),(1483,1085473625149415478),(1484,1080977166776803382),(1485,869293696008462390),(1486,123709488234700),(1487,4169401059855294529565),(1488,84122774093878),(1489,1085466478055358632),(1490,10268844167),(1491,131957301805227),(1492,2048241),(1493,4353827965996922167366),(1494,4464548966684519170080),(1495,8817967053982489034774),(1496,14832722075),(1497,8781686103768676057222),(1498,12483256435),(1499,16242229367),(1500,702640713217318928),(1501,4464548966684787605536),(1502,67706708771828323725033504),(1503,1008905284121591904),(1504,47153494062834282639663137),(1505,54408008319310177917214753),(1506,702645114417979425),(1507,66498447197157976588845200),(1508,517946396499173414),(1509,531476438915244054),(1510,810742502202146832),(1511,544988887400448025),(1512,1035926881885814886),(1513,549472143847866394),(1514,8854914590273574658080),(1515,133605830910133),(1516,8264974609920868843616),(1517,10335936647),(1518,1103505066894467201),(1519,74962256262181968530751547),(1520,133055269232695),(1521,1121528813870096557),(1522,614055136113795341031282720847),(1523,12953550993),(1524,9187406391946964574286),(1525,13825065023),(1526,386275982237112296496572260411),(1527,106115489964177),(1528,9187564047074537840816),(1529,7895913608963064643670),(1530,131948845293658),(1531,137451571470493),(1532,16107815023),(1533,12550643857),(1534,74962256325246109491708046),(1535,10537345171),(1536,810742502202245148),(1537,1071970522580205707),(1538,10537279627),(1539,137451907014813),(1540,136903694655641),(1541,9224493566767822192852),(1542,1982587),(1543,4722659249834733010976),(1544,123709555335313),(1545,123709554925713),(1546,36876296268389996135407695),(1547,13892763675),(1548,1071983169044299918),(1549,16174817468),(1550,123153557487707),(1551,133054732394574),(1552,13825433678),(1553,1126032412759253165),(1554,8781690612866063106217),(1555,1116971876787626000),(1556,4501415414540529975325),(1557,137455665569970),(1558,8781487931639095967879),(1559,4501415417289309044765),(1560,337599989369239109534163911648646198157344),(1561,136902151151773),(1562,113812742430859),(1563,1013429227197423769),(1564,1121528813870317752),(1565,136903694917816),(1566,123153557487675),(1567,864776900026572833),(1568,128108541042831),(1570,132502962659367),(1571,1080962878159519856),(1572,4464643554371925901368),(1573,7600761173241754034209),(1574,707150363447312490),(1575,116010960494771),(1576,9224471048769685110969),(1577,12885909568),(1578,864776896872423488),(1579,1121528813870252237),(1580,98967926169768),(1581,1089970077414260855),(1582,15436013683),(1583,16241868923),(1584,132504104140906),(1585,106110926061674),(1586,124807523311784),(1587,16643973210),(1588,136351925100664),(1589,1126034063368921269),(1590,16644006008),(1591,15436046438),(1592,9224466529224052015272),(1593,12483256374),(1594,12953493657),(1595,8892402629995583348912),(1596,106115422855313),(1597,8855301930079440609313),(1598,102264782938136),(1599,136355548946544),(1600,126454038716440),(1601,9150512885652569923662),(1602,5030547658946294225975398674169888),(1603,869297544500707496),(1604,7895891089862395871265),(1605,54408008319310178454085665),(1606,12953428113),(1607,136902151053457),(1608,8854874055128015036448),(1610,7600761203479598972961),(1611,8855139800492855271457),(1612,1126003273486385309),(1613,56826155056903920744022156),(1614,869295894763380881),(1615,9187573047673702678696),(1616,131953878589552),(1617,136355684073591),(1618,9039994594235594236111),(1619,8929151952371149709393),(1620,1040450275608486038),(1621,8523373161384681005198),(1622,119310837670039),(1623,8855401009271242760281),(1624,7895909108658951888924),(1625,13624287371),(1626,1373281396090251072919593692856540172380290766592258064416),(1627,102265051594898),(1628,53198934853679317580349574),(1629,10537320587),(1630,74962330125720556278251693),(1631,6862873421734660751393),(1632,614090803336724210853124178064),(1633,1085491220020142233),(1634,132506252443801),(1635,74962330053669559310123185),(1636,133056342933615),(1637,12953428125),(1638,126456320352314),(1639,126454307086364),(1640,15435948122),(1641,9150593952648576835612),(1642,38690127778218153685532731),(1643,8781587041621250547883),(1644,12953395353),(1645,1116958684795871261),(1646,3948017612972643278877),(1647,9150675055377772871837),(1648,132506252402888),(1649,102816418193576),(1650,7084198295981418356761),(1651,7084387477404552478753),(1652,1080977170333704273),(1653,12550586515),(1654,16778748061),(1655,7084391982655930638369),(1656,102814740168732),(1657,1080966725309087856),(1658,105565599522880),(1659,7084234350619175419937),(1660,837749804301860987),(1661,8781587041621317828747),(1662,133053792870464),(1663,4908912638765809082664885018091542),(1664,126456723005504),(1665,1035908187906162799),(1666,74962293218733705880248520),(1667,569510451012153471174535954496),(1668,13825335399),(1669,932347388588277895),(1670,113262583472192),(1671,13825335386),(1672,9150670554527931424966),(1673,1013431426623332551),(1674,113809252499590),(1675,619043772972988578604921487516),(1676,8892366595151921602767),(1677,1035941176878686272),(1678,8117522241875069788300),(1679,8265069139327850340378),(1680,8892199930625599651856),(1681,8855121781696299016225),(1682,13892788359),(1683,44131105699797613446176793),(1684,57126467636042162480873497),(1685,616566986126441793166587379918),(1686,15436013658),(1687,576527830432464955),(1688,657605269786771562),(1689,72541305065482489770401851),(1690,707145415577878634),(1691,126457662595150),(1692,15436013674),(1693,5071218968805922857408192556048570),(1694,576514084792041504),(1695,16711688361),(1696,75566829861466423732879546),(1697,132506252452056),(1698,74961665642069548990152736),(1699,1013428127350202521),(1700,1117005970171502670),(1701,136352327802970),(1702,614080524773505869007242772545),(1703,1990897),(1704,554644289654850961614335238203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456187,get4 s2456187 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456187 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c1c18969154d 0x54c35a46e397da 0x1b8c5f6c6770c22 0x1f2c5ef8c310f6a) (w 0x1b8e6a7892f081e 0x25ac16f897f1a99 0x109c20786990ce6 0x25fc5534bdf8312)) (q (w 0x1b5c4b589c305be 0x109c20789110d86 0x31fc4e187b69863 0x103c5f28c309887) (w 0x109400883830f96 0x6240148bdf084e 0x28ae5158d4497bf 0x1ad44b582df12fe))) (q (q (w 0x95c383840f17be 0x109c6a7892f0f96 0x33543524bdf8dc6 0x2f963e5869d0312) (w 0xf3438a84091969 0xa45f288c301b6 0x278c49787cb0e0e 0xe0c3718d4f17f2)) (q (w 0x95c5ef84571a82 0x1b404f44098aa2 0xfb431789cd0256 0x1c6c17d82e10882) (w 0x25ac4bf835301b6 0x1a5c35a86bb1232 0x353c37184270812 0x24bc3e5840f13c6)))) (q (q (q (w 0x324435a412b8312 0x1a6425a86c285c3 0x110613c8c0e8813 0x1842317c2c313ad) (w 0x1a62371c67702a6 0x230e36186b51aa2 0x222628188890a71 0x2b041e6821d15cd)) (q (w 0x1c7c3de850708d2 0x140c44a85390f3a 0x1c7c27a491993c6 0x140c4f1891908ae) (w 0x4ac44482570f3a 0xe4438f49198aa2 0x121c22b8b7f09ea 0x95c2a8891912d6))) (q (q (w 0x4ac28185390f3a 0x167c2d1867e8257 0x2dc67b86789233 0x275e292864c925f) (w 0x261c3ae88e31581 0x115c279839109ea 0x15440958257149a 0x238c39f862e91c7)) (q (w 0x1a942cc86a091c7 0x1b6c2cc86d695cf 0x1afc2cc86ba97bf 0x20d41058b3897cb) (w 0x303e635825713c6 0x115c59c89fd09e5 0x115a618cb95106a 0x238c60740118022))))) (q (q (q (q (w 0x20d2471c5510256 0x15b4266c295099a 0x1544471812b052a 0x324651382b4981f) (w 0x4ac60788e3052a 0x166c13d48e38aa2 0x36c3d74c0f977e 0x4ac12b89e3196e)) (q (w 0x278e47185090ace 0x3fa008c0111a81 0x25fc0a082fb024a 0x25ac21387af01b6) (w 0x278c28485670256 0x21a43fb42fb91c6 0xb223fbccb701b6 0xc9c24384690fb2))) (q (q (w 0x34ec6328b4308ae 0xbec2818539112a 0x4ae12b85510256 0x19ca17dc2371251) (w 0x1ed421f44699896 0x24423ecc1890f96 0x21a636186990052 0x238e3398b010be5)) (q (w 0x278e35a86f11455 0x4ac426840f11e5 0x19fc0a986189457 0x62421f8469085e) (w 0xa42078a2b0fb2 0x21346a787c707a2 0x18423ecc54f0256 0x1f6433b86b512ca)))) (q (q (q (w 0x4ac1e8840f109a 0x1edc43447d98312 0x108c6a787c70f6f 0x26bc33948698fb2) (w 0x10fc3788c7b085e 0x31fa4b2c18907a2 0x103c0c4877311ba 0x103c4b287c707a2)) (q (w 0x353c3e3812b0052 0x21a42a787d9084e 0x1f64211842713c6 0x4ac2078d4f0f8e) (w 0x13344ce87ae8fb3 0x1544266c295118e 0x4ac51584270de2 0x1f243db48698fb2))) (q (q (w 0x1ede0958869109a 0x5041c8846d0119 0x95c06d8835196e 0x18bc202854f12f6) (w 0x4ac1d38551081e 0x1334046c7b7086e 0x109c37885510fb2 0x289a236c12b011a)) (q (w 0xa5415a87af0a12 0x23421386f108da 0x2363ec812b0aa2 0x1fdc06d83910055) (w 0x54435d85d9149a 0x103c633843f085e 0x5843ec83d10052 0x1c1c35f86b50b36)))))) (q (q (q (q (q (w 0x1014308869704ae 0xe9c21483290c5e 0x624095808d109a 0x10bc26686ba8057) (w 0x109c37886b518ce 0xa42a887070056 0x213434b87d904ae 0x23ca015c08d0256)) (q (w 0x8644fe408d87ce 0x115c194c7bd09e6 0x140c56082571206 0x10a419383210aa2) (w 0x4ac01583e7074e 0x11a41a98c7a88db 0x62448c843f0876 0x2341f783d108da))) (q (q (w 0x11b6207812b0056 0x13360c48c95087d 0x325a3dbc1091255 0x133421f843b06a6) (w 0x34cc350443f8312 0x30c221fc43f0b3e 0x13362818a4f18d6 0x10fa3ecc80508ad)) (q (w 0x103c046846d149e 0x4ac01583ef07a2 0x103c4468676811b 0x17dc308814d07a2) (w 0xf9c04686b507de 0x10fe0c4812b0056 0x91c57e84891a59 0xa4c35d8af7085e)))) (q (q (q (w 0x1ad421f8a4f18d6 0x1544560808d0d2e 0x4ac1f383a70052 0x95c383802b0a06) (w 0x4ac01583eb12d6 0x6242a787b68057 0x4ae488867c811b 0x238a21fc6f30d39)) (q (w 0x1c2236c6991906 0x236432040718302 0x19bc32f87b78cd2 0x1b04498864c8fef) (w 0x62420348698d86 0x22364eb86c0880f 0x11ea46cc3530dad 0x237626182e90302))) (q (q (w 0x2362471c4c316cd 0x62419a8333061e 0x23ce0d3816491b3 0x24ae1d083a711a9) (w 0x259a4b2c9c30cd5 0x103c00886690e0e 0x213420d841f0cc6 0xac32f85510312)) (q (w 0x1d0c58e87f68023 0x19a449886668fef 0x18240a988ee9263 0x2592477c1890cca) (w 0x18240a988ef11d2 0x1d0c32d8665081e 0x268c4f948ef8a06 0x24c4477842712d6))))) (q (q (q (q (w 0x2c743a187f70a06 0x44320865f0cc6 0x35c54e47f78056 0x23545508405000a) (w 0x2e5422b892b12da 0xc3c3838551081e 0xac32f86630cd2 0x10160c480110c5e)) (q (w 0x1ede337859b0f6d 0x10143db81cd118d 0x197c33180110cca 0x1332008c7f70056) (w 0x463fb80110aa2 0x1cfc3508b95087d 0x191c3ae884d053e 0x30843398d490ee6))) (q (q (w 0x350a202c1890aa2 0x15445ca443f909a 0x177c0a586ec899b 0x1bb630b86d70bfa) (w 0x184435d81db0bb1 0x19da0edc6ed1222 0xde40ed812b8256 0x1f1c20f8d47101a)) (q (w 0x101421f884d0eba 0x194a0edc4cd0e2a 0x2fe40ed864b1136 0x133438a843f0f8e) (w 0x76e008819b0312 0x33a2202ca450021 0x11b42348bbb01b6 0x10fe0c486990d4a)))) (q (q (q (w 0x244436b89c30d85 0x1b0a234c7cb081e 0x11a4488861702a6 0xd4c4db44698f96) (w 0x11a430886bb0d6a 0x4ac0c487cb081e 0x1ed4621412b8f96 0x76c207843f0256)) (q (w 0x54c33e412b880a 0x12fc45f44058c2e 0x261c21483210c5e 0x11a60ed812b08ae) (w 0x2f52236c7cb10d1 0x1c543e5846d1222 0x101423642e185c2 0x2fb438a87cb1222))) (q (q (w 0x4ac234843f05c2 0x440cd840f03b6 0xa2c2a88bf68257 0x226a095c0110256) (w 0x189c39641db8312 0x1c745eb82830f5e 0x4ae008812b106a 0xb862fe854b0bed)) (q (w 0x50221fc3e71111 0x13cc13188451242 0x2ea45ca8457130e 0x10fc31785030022) (w 0x327a131c5510256 0x44c097443f8afa 0x22d438280ef02ce 0x6f43de882d0412))))))) (q (q (q (q (q (q (w 0x122c4e7825108ae 0xa2c4d18539090e 0x32444b584270a06 0x25ac4d185390916) (w 0x1094211828b136a 0x4ac2818263084e 0x227a008c5510022 0x1b82089c1890a96)) (q (w 0x1962095c51b0a42 0x6f609586570a2a 0x98e35284b50db5 0x11a652184cf12e9) (w 0x110a1dbc189076d 0x62424f44438312 0x102e0c4840a88db 0xeea21dc1890875))) (q (q (w 0x6241de43bb8312 0xee60c483b8877b 0xcc2206c1890819 0x62419943318312) (w 0xcbe0c4832e8667 0x1c9a19ac1890669 0x624487449f8312 0x1bb60c4895e8c4f)) (q (w 0x2542009c1890025 0x62416a47058312 0x1c9e0c4893685ab 0x2eba3b9c1891759) (w 0x6244a747b58312 0x1fde0c489968f6f 0x2f2a422c1891479 0x62464248698312)))) (q (q (q (w 0x22760c4889c9137 0x1f02379c1890de5 0x62445647c18312 0x22b60c48cfe913f) (w 0x1b720c4c1890991 0x235a264c59f149e 0x287442d48b59206 0xdac25e872b07ce)) (q (w 0x243e04481d691df 0x23be1b588ef0899 0x1fec2458a091079 0x12f41b588ef07ee) (w 0x14340c78ae891df 0x122c0db85390a7e 0x24ae1fb8bf10ff6 0x1af445680d30cad))) (q (q (w 0xfec25086011206 0x1ac45ae83d110b6 0x15dc495875d11b6 0x30cc57448ad91de) (w 0x24ae5a087cf11b7 0x6b4498ca5d0661 0x1af410e830f15d2 0x14f446684d70ae6)) (q (w 0x142c36c8539112a 0x23bc35185790eba 0x219c1f8837706a2 0x7c0c14377915a) (w 0x143e120850e803f 0xddc50886371431 0x18de3be88ea86ef 0x22b62798b050b2d))))) (q (q (q (q (w 0xee2477c5770771 0x15dc2f7864301a6 0x253e06983ba926f 0x254622583f70c6d) (w 0x14fc282818f18e1 0x1fec24581b70a72 0x25744a8450597e2 0xc56b47fb86ee)) (q (w 0x25462ca8b6b11ae 0x219c3ae885b0a09 0x106c20f8923160a 0x1d72282c5510a06) (w 0x14141f385390916 0x21e416445058a06 0xddc28287fa92bb 0x257e06988ee8ff7))) (q (q (w 0x259612382411501 0x259e5878c4103a5 0x154c14182411359 0x904671496d90ba) (w 0x217642e8b0912da 0x27d24b6ca4f0255 0x74533497b803a 0x2f8417184c1152e)) (q (w 0x10d24cbc003176e 0xb8c09583e10df6 0x16c24cecbb717c2 0x26744fb89af809e) (w 0x265e5f08bb7132e 0x1d465f08bb70ea2 0x178a4cec8cb13ed 0x18041b186dd08da)))) (q (q (q (w 0xfbc4d186c7163e 0x4ac1e883e707c2 0x265c3aa82e30982 0x26721b1cbe1176e) (w 0x265c42983630ea2 0x2ca21b1cbb717c2 0x2104227446d8aa6 0x2e524cbc44b0ea3)) (q (w 0x784447499d8aa6 0x316c16484a7136b 0x4ac474850d0a16 0x11c2d949b7976e) (w 0x25a40a281410172 0xfbc5db899b01b6 0x9324e7c12b17c2 0x37c2d949d78442))) (q (q (w 0x278e570814501c2 0x301435e8b9f0c35 0x51407080df0b66 0x162c2bb86ee93e7) (w 0x105421986c68b17 0x4ac5f0840f0d7a 0x7bc036809c8867 0x37c62d85b300b6)) (q (w 0xe041b9803d0a1e 0x266c42889750592 0x2edc1f38879089e 0x4ac5f089cf06c6) (w 0xf44e186c6807b 0x10cc26383630d46 0x91c3bd8c5a86e7 0xdcc30d8c33118e)))))) (q (q (q (q (q (w 0xf9c4cb43738256 0x27ca219cbe10256 0x1b1c2c585e300ea 0x2f841b986810866) (w 0xd8c35189cf0c02 0xf9c234844a86e7 0x5640a586c70c36 0x1a04263803c8867)) (q (w 0x273c30083730866 0xf60958be1176e 0x30cc647891f18b5 0x55c0a685e30c36) (w 0x10cc340803d0d8e 0x18045db812b06e6 0x1b7201ecbe1139e 0x9721b9c03d12da))) (q (q (w 0xf444d1890d0942 0x25e44db825d8aee 0x5641b186a308b2 0x1b745db83730d02) (w 0x18045f0812b007a 0x9744724433939e 0x5641b186a308b2 0x2edc25d83730d02)) (q (w 0x2f84095803d0dba 0x97621989cf0c02 0x142c126818f167d 0x23a461c8221149e) (w 0x120412e86c707ce 0x273c01e86dd0976 0xf60958be1176e 0x11ea095c37118ad)))) (q (q (q (w 0x1cf4227425d88b2 0x14f424589c886c7 0x12fc52d43738a7e 0x11a602888528867) (w 0x2a0a287c4bb1141 0x142c474458b8946 0x240c0db850e8ddf 0xf601e86569143)) (q (w 0x24360a0810b0b65 0x16ca4b6c8c1174a 0x178a4bcc06f00da 0x54c30d815b12da) (w 0x164a4b6c1590c02 0x30142d94997807a 0x178c4b680d501b2 0x54c0ad86010c36))) (q (q (w 0xf5421d496d82b2 0x92446349b78b36 0x4d24e4c9b70dc2 0x1ac44e4840f052a) (w 0x55c653860101b6 0x4342f1807b0086 0x25b43408c0515c2 0x36406a85b29393)) (q (w 0x165412e86d2939f 0x88436e856f0de6 0xa5455987af12fa 0x103c21c88c7191a) (w 0x18040ab85e3007a 0x1cc1a88bce8873 0x1a8c2cf86f30da6 0x236a039c03d085e))))) (q (q (q (q (w 0x1cc3708c8f17de 0x317c300897d0dba 0x50c087866d0052 0x49c4188ae880e7) (w 0x1cc418c291051a 0x19b462f80290872 0x8c00c8025021e 0x1a044bc85b30286)) (q (w 0x18040ab85e312da 0x4ba039c9c9139e 0x2c40a182950f56 0x55c2f180730156) (w 0x1a044e489cf0c02 0x3cc4cc407392da 0x26dc37040f383f6 0x7a405089a906a2))) (q (q (w 0x50c35e8045082a 0x36c4e7806d0d62 0x5340a886010bc6 0x25b434080730c36) (w 0x10e60fa8ae880e7 0x1eae122823f15d1 0x26da46dc0730281 0x1fc2d949c986a2)) (q (w 0x27ce0a280470216 0x1eac4cc842f0db9 0x19b462f8029191a 0x1dc4bc86a3022a) (w 0x27cc30d81510bc6 0x1a0401e88db028a 0x51246dc07312da 0x25b60a0810b12f2)))) (q (q (q (w 0x55c0a685e30c36 0x1ce03988db0c02 0x247c53c8439056d 0x24c156812e8873) (w 0x4ec4bc80ab12e2 0x16642c940938872 0x644188be68873 0x24c0a1887f0b66)) (q (w 0x27a049cc0512da 0x108c22641298252 0x236e03986c71063 0x2f1c3b5828d0479) (w 0x21fc0a283ab01c6 0x1314042835f0682 0x2ba24b6cccb02c2 0x27ce6658c331a7e))) (q (q (w 0x25b617e896d1981 0x1fc1928d1d0b65 0x278c3d483df00f2 0x1cc36389f312da) (w 0x236c0b084c70126 0xeac14a8bc691b7 0x1f3c42b898f10f6 0x1b1c46d86dd1256)) (q (w 0x1b1c211809300e6 0x108c363409380e6 0x66c336487b80e6 0x21ec22548db8052) (w 0x24e03986c70126 0x21ee01e88db0b25 0x1ac432b88db0c4d 0x113c226884d1257)))))))) (q (q (q (q (q (q (q (w 0x24aa4b6c0730d8e 0x1cec20d844b07be 0x178c03986c712da 0x1804049861b0292) (w 0xa0c62f492b8962 0x106c22583a90ade 0x178c03986c70e76 0x24c300861b0292)) (q (w 0x25e404f496d8a86 0x2a3c57f811500ca 0x107c1828c5f0506 0x25b4227844d0eba) (w 0x1b1c646892b0a86 0x186c0a485e300e6 0x24ae35186010126 0x1b1c2cc8b250dc1))) (q (q (w 0xcdc071496d80e6 0x21fc0a2875d109a 0x24ac03b8c1114da 0x178c03986c712da) (w 0x1804049861b0292 0x65c2b484e0866f 0x6e441f487f856e 0x25f4435887f15d2)) (q (w 0x1b740fd837d1046 0x186c0a485e3066e 0x1cc36386010126 0x1b1c5c387f08127) (w 0x10ca19bc09300e6 0xfcc50b443380f2 0x1cc363833710ce 0x10e437043378126)))) (q (q (q (w 0x112c3ed80fe907f 0x21fc0b08cc690ff 0x9240b981770132 0x1b1c0a280930282) (w 0x1ca43f8492b80e6 0x1b1c14982b51256 0x1dda495c09300e6 0x5cc0bb84ab00f2)) (q (w 0x25b660685928eef 0x166449589cf0eee 0xf431182490dc2 0x220419b86dd0126) (w 0xadc1478aec866f 0x35419b87ab0566 0x26409647778126 0x24ae225844f12b2))) (q (q (w 0x88c07e8017012d 0x48c07e409795d2 0xfcc04b81750322 0x5140a0892b07f2) (w 0x1eac15b82b30eee 0x24c03986c7066e 0x53c1bc85e28127 0x108c3ae861b07f2)) (q (w 0x24c34080730d8e 0x48e2588592812f 0x2fa19bc2370cad 0x207c36340bf8012) (w 0x3c23bbc09700e6 0x178c0a7861b064a 0x25c22588a50eee 0x24c34080730d8e))))) (q (q (q (q (w 0x25c03986c7089a 0x43457d85b2812f 0x53c30d80970216 0x24c34087770bc6) (w 0xa45fd866c812f 0x208c44e86dc81e3 0x1b1c078803d0846 0x186c0aa85e300e6)) (q (w 0x1a0404b86010296 0x16ca078c4ab0126 0x2fec3f380b1185a 0x186c078807501da) (w 0x18040aa85e30296 0x3c60498681012e 0x18040a584230c35 0x1b1c0498681012e))) (q (q (w 0x434098477780e6 0xa2c62f489d80b2 0x227407885430ade 0x113439d83ab0752) (w 0x178c30d8c130eee 0x25c30081550296 0x1cc36380930d02 0x24e014899680e7)) (q (w 0x16ca04bc4490d8d 0xd4c04b40f18162 0x1324370409786a2 0x1f40b344c98b36) (w 0xb2c1de45e396ea 0x22760ce88a68eef 0x24ae014819b0cb5 0x51a4bcc3570661)))) (q (q (q (w 0x44c33e4997969e 0xd265d8834893c7 0x27ce07080df0e8d 0x101a2a3c5470b25) (w 0xe1c2154407881e 0x27f610e856e93eb 0x28660d981b90149 0x28762bb857509cd)) (q (w 0x28ae02989ab0c55 0x116a51ec45911cd 0x34c321445b8b4a 0x2916393860a8b4b) (w 0x2efa52dc35112a9 0x784533cb0b0b46 0x14f42468bdd14db 0x1d723dfc7bf0a7e))) (q (q (w 0xdac41e841f13da 0x1d724f6c4bd0f96 0x274641e850513a2 0x128c29c8bdd14cd) (w 0x2a0e56f848b14f3 0x60c45b80850b19 0x1be45338abb116f 0x2a0c16484a113be)) (q (w 0x204c25e89d1031e 0x1efe0f089ed0f7e 0x2da426e848b0ef9 0x12f44f688130f7e) (w 0x1b142d086788efb 0x22244b947bf9232 0x1efc3e383410892 0x1efc1a084491a26)))))) (q (q (q (q (q (w 0x1d4c3df477d8efa 0x12f42b085969113 0x2ac06449199112 0x2ae1e483b301de) (w 0x2eca064c33d03a5 0xf34533824d01ba 0x2464055838f0192 0x2db42c581b3035a)) (q (w 0xb1410e8a670946 0x14f444a89d1097a 0x22244f686ef0a16 0x2be40b840ab8efa) (w 0x134c2688a670df2 0xe3c1d085730946 0x225429c89d1097a 0x22244f686ef0a16))) (q (q (w 0x1a0453286428193 0x1b1c532864c81bb 0x1d0a06ec0dd0b46 0x8cc25e80dd0f3e) (w 0x3241e480cf0a7a 0x1bbc22b89870156 0x22244f689d10a16 0xf040a340ab8efa)) (q (w 0x210c21a8085153e 0xf844d1881313be 0x95c05583e70f7e 0x1fbc1448a6681bb) (w 0x3743a140ef9576 0x1364298848d01de 0x12f44d188130942 0x2ac1f383e10f7e)))) (q (q (q (w 0x71441a825c81bb 0x32ac25084dd028f 0x12f445f82c905c6 0x1f1c1b583df07ca) (w 0x2ae05580dd0f96 0x376337859d0cb5 0x1d744c0883708dd 0x1f1c41e84bd06d6)) (q (w 0x1674370424d8f96 0xe1c27d825d8d02 0x1c9c30e438f8706 0x108c2078a450b3a) (w 0x1f1c3e5883d1a96 0xe1c491868088df 0x352c22b825700a6 0x1674617861c89f7))) (q (q (w 0x11bc1c781ff09f6 0x108c2ba825700a6 0xb6c22b8d4b0836 0x20f43ae841f122a) (w 0x1f1c25e87cb06d6 0x11be2df8272871f 0x11bc2ce8b1504e5 0x158c055838f01ba)) (q (w 0x245416e855d0ad2 0x20f43ae841f049a 0x1f1c25e87cb06d6 0x274c0e08b8c849b) (w 0x245417c884f049a 0x20f425e841f0eba 0x9363e587c706d6 0xe3e4e9831719ad))))) (q (q (q (q (w 0x11be20d841f0e9e 0x135c409850b0a71 0x128418e88b489f7 0x1efc27d838f0586) (w 0xbb40d4438f88de 0x6ac22489d30f7e 0x63c4e5854088df 0xd941af81c11716)) (q (w 0x11bc27d87bf03fa 0x2ac0d584c5071e 0x6b455441c1849a 0x15cc29e821d112a) (w 0xb24285841b174e 0xe3e3df836506be 0x168c3638a0f0c25 0x182c507868088df))) (q (q (w 0x3bc5a1874308de 0x142c0b984a3035a 0x1f4048446f881e 0x3ba048c1a90006) (w 0x233426d84fb891a 0xd9c4b5846f0122 0x142c3a280ab0b7a 0x12f41b588130dde)) (q (w 0x11be126838f0382 0x158e36085a30cf5 0x16fe25181ad0ae5 0x11bc2df82ed0121) (w 0x12f4409850b0dde 0xe3e12680ab071e 0x1284245831711ad 0x143c26e8b6913a6)))) (q (q (q (w 0x1684340446f897a 0x14e4126474f8dba 0x1abc1c386ba8efb 0x1b423f7cb190b42) (w 0x15dc2ba86d71266 0x22d42d08d06916b 0x1d3c3be84ff0fde 0xc5c4698ad90f8a)) (q (w 0x15dc2ba89d3122a 0x11bc3df8449083e 0x2ac12681c1071e 0x14f410e8aa88efb) (w 0x13fc247872116aa 0x19ec3ae845509ce 0x11242bb85750cfa 0x311a273c5950f7e))) (q (q (w 0x1c845aa853d043a 0x11544a48595091e 0x168416486d70da2 0x15dc2ba87ef09ce) (w 0x1efc224841f0836 0x123c605874e891f 0x106c22b877d0b2a 0xe3c23787bf0892)) (q (w 0x123e055824d0382 0x1304273cad31229 0x1efc224841f091e 0x2ac0e0838f08de) (w 0x168c33e41c1849a 0x7043c5438f8d86 0xb242858ab7097a 0x706126836706c2))))))) (q (q (q (q (q (q (w 0x11be246818f16d1 0x2da4250848b1279 0x123e25e84dd0a1e 0x1c862c5821d14cd) (w 0x14cc2b689510ae5 0x123c245848109a6 0x1df453c84d88efb 0x11bc05584bd0e42)) (q (w 0x282245ac24d0382 0x20f43ae8adf0916 0x14fa45ac24d116a 0x162c53348cd89a6) (w 0x29b248cc571104e 0xc74224853d0a1a 0x235c2468939062e 0x233456f890309b2))) (q (q (w 0x12f40e0848f116a 0x706444824d0156 0x1a02126c2430a81 0x1efa2a0c6c70b46) (w 0x19f21fbc7c707ee 0x2c2a444c6db0b3a 0x1c8245ac27b0b3a 0x23363e584bd08de)) (q (w 0x24ce0e08a0707ed 0x12f4055891311ad 0x24f63e5836b1266 0x1b824a4c4310d01) (w 0xf444a4859d0862 0x1e8c1658d4b0382 0x154c05580530f96 0xb223d1c93d0aa2)))) (q (q (q (w 0xdac1f888d70256 0x7143b2493d897a 0xe9c0b588cd1122 0x240c25082c90752) (w 0x235c1a5848f0902 0x24cc3d1893d097a 0x31c23b2c0ab0382 0x154427b8be30432)) (q (w 0x11e422c818b1122 0x235e0b5848108e2 0xb2c52684310a81 0x16f425e83d111ae) (w 0xea40b087450156 0x235e0e08813073e 0x16fc2b981b30f15 0x7041d484bd0946))) (q (q (w 0x16a600a85a89293 0x135c07780910f15 0x12f429d848d09a2 0x136c2af859681df) (w 0x254610e8a67031e 0xaa402b801f03a5 0x15bc26a85530122 0x3bc29b89510ae6)) (q (w 0xea40b084bd1292 0x24f43b288d71026 0x1e8c05581c11266 0x28443b687be8123) (w 0x2443e387bf07e2 0x2872048c9330382 0x1b5c077c38708aa 0x168435786bb0da2))))) (q (q (q (q (w 0x19ec077867c8a6f 0x13fc29b86750cee 0x1d3c18f831d0ad6 0x115c1f88c0b0592) (w 0x165425e87c70f7e 0x24449981c10156 0x34141b5893a81df 0x305a29bc7cb0f8e)) (q (w 0x10d456e8a3b004a 0x1d3c3b2c3870aea 0x216c18f88eb0f47 0x19d418587bf1442) (w 0x2444ed86770156 0x1fea49dc9330382 0x19d4185836b0eca 0x70404886770156))) (q (q (w 0x1d942a0493d9276 0x24e418b82c70c6e 0x19d4077830b1293 0x2444ed86770156) (w 0x24f449d89330382 0xc028863e927b 0x24f41b08339062e 0x2ac29b80911276)) (q (w 0xce607780911266 0x24449980ab0a6d 0xc2c3b2453781de 0x123c0f081e71456) (w 0x24cc0e0809113b6 0x10d23b2c0ab0a6e 0x201c3b28761121e 0x123c51284d90aa6)))) (q (q (q (w 0x3bc49c832d0ff6 0xc7c49989db0156 0x24429b81c110b6 0x1abc3d186ba891f) (w 0x216c18f88eb091e 0xc2c49980ab13b6 0x70419c85a10122 0x7041f8876d0a6e)) (q (w 0x16a218fc5371266 0x2804218821301a2 0x1c642a08455070e 0xfd418b85f9007e) (w 0xd841cd83a9073e 0xf442bb85750df6 0x16f43df85370b3a 0x1a2c2b187450156))) (q (q (w 0x115c0e080910c62 0xc7c19c85a30d86 0x16f43a289db1292 0x3bc29b831f0f7e) (w 0xc2c49981c10156 0x26bc18b403f8122 0x1efc46b89030942 0xfe01f80910f96)) (q (w 0xfc43e3836b11f1 0x1aea055c03f0382 0xfa077c6770b42 0x24cc3b64213889a) (w 0x84a01fc0ab007e 0x24cc048803f13b6 0x16842f7403f8382 0x168435740918bfe)))))) (q (q (q (q (q (w 0x20dc4f340ab8cea 0x15d44d188008383 0x1154250849d0af2 0x86c22b87bd0a82) (w 0x23340b58563071e 0x128c5338bdd0ade 0x1efc0fc84bd1232 0x14f422687cb007e)) (q (w 0x299c5ee856f119a 0x12f40fc89190946 0xfc22687cb0f7e 0xdbc1b687be8427) (w 0x24d43df431f807e 0xfd63e186748673 0x24d416483f706f1 0x84c19c841b083e))) (q (q (w 0x2842109c31f007e 0xce63df87c7063e 0x1574247c1ed09b9 0xc7c1098595007e) (w 0x23342b945378672 0x7cc5338bdd0a7a 0x7e4109859509ba 0xc7c29b84490f96)) (q (w 0xeca2d4c339007e 0x14f43be821f0192 0x155c53382c90a72 0x16a425184a10abe) (w 0x11243e581f91506 0xc7c109803f0a6e 0x10c42de40c98672 0x128448a89a30596)))) (q (q (q (w 0x3241e8831f0b2a 0x84c2a885410e8a 0xfc24783390f96 0xce418f82130b2a) (w 0x7e619c803f1046 0x3240fc81ed0e79 0xc7c10985950672 0x168c34c403f807e)) (q (w 0x1182064c03f0ce6 0x7e622a85790aee 0x15d41c4820309d9 0x67c22d42038aee) (w 0x15d410188a70342 0xae4169815d0af2 0x131c2bc857703f2 0x126422a80c90f7e))) (q (q (w 0xc6425084d908fa 0x115446f85bd1346 0x1efc1e885790aea 0x576064830f0f96) (w 0x248c4d1802b133d 0x1504281855114aa 0x1f2c01f874502ba 0x158c1c784570f7e)) (q (w 0x136429884fa8057 0x2b8a0aec7bf0f96 0x1d1446f85410a06 0x16f406487cb07a2) (w 0x115c0ae84a11346 0x158c01587430aa6 0x1162015c7bf0f96 0x12844d188e7149a))))) (q (q (q (q (w 0xfc01584811206 0x1c62015c7bf0f96 0x5763e587bd189e 0xae3df84bf0055) (w 0x11542bc85751829 0x237c69585628343 0x16f406483d10996 0x150401f874507c2)) (q (w 0x26141cf83a90e32 0x7e63e587bf0056 0xb3c44289890ac5 0xe1c5d582cb03f2) (w 0xf442bb87190a82 0x1f2c1f085bd0752 0xac4c2839f0e8a 0x115a0fcc0c90f7e))) (q (q (w 0x1efc0fc8459149a 0x238c5ab8a6c83f3 0x1efc3e58481111e 0x79c5ab8a668407) (w 0x1efc3e584d703c2 0x12fc2bc89308427 0x1d14187889d05a7 0x158c109838f08aa)) (q (w 0xc8c2a084590406 0x7e4291837f0c6e 0xac1a8816105fa 0x15d43e587bf0192) (w 0x2c4a015c03f0af2 0x22220fcc5790aea 0x352218cc02b10b6 0xc7e015803f10b6)))) (q (q (q (w 0xc3c0fc819d05a5 0xb4e1bb825c83f3 0x19ec2ce885b0da9 0x216c6a543398056) (w 0x154418c82d303f2 0xac1b8831f06a2 0x111c442898e86ef 0x257c301437f8056)) (q (w 0xe1c49b859d0cb2 0x352c3d488a500a6 0xddc16983390902 0x136c1bf85530aa2) (w 0x12fc015837107a2 0x2eac167833886ef 0xb4c22c838711ce 0x154c2a880531a96))) (q (q (w 0x352445a88270f52 0x111c1e8803f0aee 0x79c42d802b06e2 0xdc41bb84d703c2) (w 0x216a1bbc4bf0056 0x30a21bfc02b06e2 0x138c51e43898402 0x353c12e439f807e)) (q (w 0x1ea426884bf073e 0xac1b8837706fe 0x263c2a88a5484bb 0x97422b802b088e) (w 0xe7e46f83f486ef 0x97419c837705a6 0xc7c1bf87a91a96 0x976015837107a2))))))))) (q (q (q (q (q (q (q (q (w 0x196218fc5a50bdd 0xc7c2ce860301a6 0x97447c802a86ef 0x8ee11d887086ff) (w 0x239a1d4c2790fd1 0xece16487a90606 0xfc1d9841f0899 0x9742ca837f0056)) (q (w 0xf941cf8338888f 0x352c22388bf0586 0x9741e8859508b2 0x352401582d306fe) (w 0x237c6a5439f807e 0xf443d4833907ea 0xce601f8d490056 0x190a223c41f105d))) (q (q (w 0xeca22dc6590b3a 0x111c19c84590976 0xb4c1bf803f073e 0x97450842d38056) (w 0x1132169c02b05a6 0x19ea19cc02b04ba 0xeca1cfc6d50b3a 0x15d425d81c10626)) (q (w 0x15441bf825d0af2 0x107c18c8d4b061e 0x138c3fd8d490672 0x70601f802b05a6) (w 0xe7c16783770775 0x21341fc83f50382 0x1fec6a483390eba 0xfc2bb82d309c6)))) (q (q (q (w 0x302a0e0c02b07a2 0x15d42a888eb0626 0xb2420f83e70af2 0x7041fb87c707e2) (w 0x1684368425d8056 0xe1c1e888ee85a7 0x2ac187825d0e9e 0x70401587c707ce)) (q (w 0xb4e169867a84bb 0x34c32a85a1063d 0x2441f380ab04ba 0x70401587c707f6) (w 0x24639d844c8057 0xae0e0802b01dd 0xfc33985a10d41 0xac2d086d684bb))) (q (q (w 0x2802189c1c104ba 0xac33e4319863e 0xae18981c104ba 0x19f20e0c4230895) (w 0xb2c1ab831392aa 0x441bc89730ba2 0xac01f875d0836 0x112c33b867f0f7e)) (q (w 0x278a19cc7bf0056 0x112c33b8387081e 0xce405587bf0056 0x112c3df43778e9e) (w 0x2984189437f8056 0x17441ab8677007e 0x238447f43138cfe 0xc4c243875d12b6))))) (q (q (q (q (w 0xddc2a887c50a06 0xce43df87c70056 0xce61bc8a128627 0xc4e01587bf0626) (w 0x168407789550dad 0x44c36b43578626 0x33606680fe86ef 0x1f143a787ef06ed)) (q (w 0xd5c16782d3090e 0x3bc3ae840f0f8e 0xac3df80ab06fe 0xb4a1abc3130b42) (w 0x11f4243845308c2 0x15dc2a887c51816 0x106c3ae87c70af2 0xdde3df837f0056))) (q (q (w 0x103c36b830f0dd9 0x1fbc18985a101de 0x3be1bf83770e9e 0x11dc0ca801b0071) (w 0x121c3e2853f0612 0x3bc16582cf05a6 0xce41ab83510e52 0xdfc3ae87c70056)) (q (w 0x284201cc0ab0f7e 0x1d7401c80111326 0xfc3e387bf06fe 0x14e2055cba90073) (w 0x2352077c8e916fe 0x15644c08b170406 0xfc077850b0aae 0x80e01583c50b2a)))) (q (q (q (w 0x116c06e823b14c9 0x25a41e480cf0406 0x2ac2a9805308b2 0x138c1c180390056) (w 0x1cfc50940dd870e 0xb4e2ac8ba88407 0x15042a885031159 0xac10143098ff6)) (q (w 0xc243e583138072 0x37601c838301ba 0x37606e83130e89 0x1f2c01582d30a71) (w 0x84e10984da85a7 0xe416984bf09b2 0xc4e5b0839285a7 0x1c841a884d703f1))) (q (q (w 0xb1c28583730ae6 0xac01f838f0626 0x158c246848b0e8a 0x150401c82d30902) (w 0xc4a0fcc7cb11d6 0x16540fc43578a16 0xfc47583570ad6 0xb4c240848b0056)) (q (w 0xc4a0fcc7cb0072 0x2c1439043578aa2 0x1e740088b431816 0xb2419083570626) (w 0x123424081f90742 0xac01f82d30916 0x1e720fcc7cb0072 0x5763e5802b02ba)))))) (q (q (q (q (q (w 0x26ac0ae894d0a81 0x158c22b850b0742 0x123424082c914ce 0xe42bc85750916) (w 0x5761c7830f0f96 0xac3e281a10a81 0xb7c1c941a18f96 0x1bbc25d84710592)) (q (w 0x1f1422c81a10ac6 0x128c250838f02ba 0xe401581f9093a 0x244a0aec7450f96) (w 0x29b20d0c8e90aae 0x1434240853f031e 0x1f2c0d0888f11d2 0x16f20d0c0390056))) (q (q (w 0x136423e8b7f11e2 0xac01f80ab0b2a 0x6842b1838f08aa 0xe43e5815d0612) (w 0x2dfc37a85bc8157 0x84c2b1802b007e 0x2ea41a880390b2a 0x6841c787450156)) (q (w 0xc3c203803902ba 0x1d1406e8575071e 0x127416b838e807f 0xc240d08563007e) (w 0x15d43e5874502ba 0xe410180390af2 0xb2c41c40398056 0x122c26f403f845e)))) (q (q (q (w 0x12ec22c88e48157 0x129206ec48d0f8a 0xe145b685950a16 0x80c12e415d8946) (w 0xae01580390192 0x2af401cc4a31369 0x326474850d01ba 0x15f425089a50591)) (q (w 0x32440988a11206 0x23a437780dd0a1a 0x9bc5a485928193 0x2f4468185450a3a) (w 0x221c5548a8b15d2 0x1434006800b000e 0x128c2ab856508de 0x1f1426c853f0a72))) (q (q (w 0x2a020d0c4bd0056 0x123425e84a309a6 0xbb45a441f98342 0x2ba42a2851d0b26) (w 0x2f4468185c50f7a 0x340058007110e 0x684246802b0afa 0x12f40fc84dd03c2)) (q (w 0x7e625e879e8017 0x22da109c02b0b25 0x874246877d0df2 0x684005850d0a7a) (w 0x2e06481f9097a 0x19e4332881d0c25 0xc55141a18056 0x135c0ea83070112))))) (q (q (q (q (w 0x12f404287ed0a72 0x164a005c0c90016 0x1e420fcc0290a92 0x1a5212ec4bf03c2) (w 0x2d4c27f838301de 0x80422a84e909da 0x197c34f86970d46 0x1a742a185530aa2)) (q (w 0x26e4144820a81df 0x13d46048be90176 0x1e74281882d09e6 0x2c3238d3701de) (w 0xa7c2c940ef8192 0x2c3238d370ce6 0x2c39c802b0192 0x3bc60f420b8192))) (q (q (w 0x324005820b08ae 0x1434590853c8017 0x3be25889788193 0x82e1b784bd09b9) (w 0x19d2169c1531a79 0x9f613e828516be 0x52433a8a730be9 0x29bc1794285829e)) (q (w 0x2e94387873285af 0x52c2fa80530f36 0xc260f4886a85e7 0xc2431581f50451) (w 0x19d21abc05318f2 0x14a179c35705e6 0xbce179860f17f6 0x5443078a0317e5)))) (q (q (q (w 0xbcc3548c890bae 0xa06140820e86af 0x1ccc023804900a6 0x183c5ff8a7506ae) (w 0x175c0ad867502a2 0x12617986a91912 0x3640a0810f00a5 0x3224307804906af)) (q (w 0xbcc2eb86a902a2 0x6dc20f892c8093 0x91443f862b114a 0x12415a82b314e6) (w 0x914018436f80a6 0xdbc13e827f0c56 0x5140a0801700a6 0x183c0a7867501b2))) (q (q (w 0x5e17985d706ae 0x14c0878bdb14a1 0x5c2fa81490c1e 0x249200bc2f30bae) (w 0x2d140a0427d96f6 0x31640a4860f021e 0x175c12482410bea 0xacc0c7805305e6)) (q (w 0x45c107427f856a 0x14c00b879b0e66 0xacc0c787af18b2 0x38a107c27f056a) (w 0x183c08881410186 0xacc107823f050a 0x14c00b82f30bae 0x3312088c0530506))))))) (q (q (q (q (q (q (w 0x3ba107cb871486 0x83c35786a7053a 0x1ccc033807b0d2a 0x17d4307879b14a2) (w 0x14c33a8155029e 0x175c02480170222 0x7407f401785e6 0xbc05280a30242)) (q (w 0xb1417e80cc8093 0x1ab42938652819b 0x15545ca86aa81df 0x446029864917c2) (w 0x14fa010c02105d5 0x752090c53913ae 0x76c353427f80ea 0xa1613b889283b7))) (q (q (w 0x7e0e9801f03a1 0xa7640f8b4b0eb9 0x1fd2175c4ad0b25 0xacc15a877b04ca) (w 0x14c1418053098e 0x5dc2868b5485e7 0x44425681da86af 0x1ab41798b930056)) (q (w 0x2da419e84748223 0xbb435741db83aa 0x2cfa088c0530222 0xbce3ae841b0906) (w 0x250219ec4b50b25 0x5e604281d502f2 0xd321b7c2370621 0xa2412e4373838a)))) (q (q (q (w 0x754186802084bb 0x865408b8f0f9a 0xc3660687d7113d 0xdde014819b0c81) (w 0x31621a3c31d068d 0xdfe15a82b3031e 0x60a1c7c41513f1 0x84a0c1c1d71056)) (q (w 0xc3c40743938546 0xece51a8140873f 0x50a1facba10281 0xd6c3c743f78692) (w 0xbdc4ed435986b2 0x101e1a5834d06b7 0xd34226835b089d 0x34c32a434b8696))) (q (q (w 0x111e13b825e86b7 0x114e33782370cb5 0x116e0b984a30fc1 0x253a230c5211a5d) (w 0xc1c52c446f87b2 0x120e042800313a6 0x2b640d480df132d 0x5940ea84d7086a)) (q (w 0xc1e2418085060e 0x84404489970351 0x2b52108c085086a 0xd8426b81d50112) (w 0x21424183070422 0x2ab404484348423 0x214240821103ae 0x1a3a108c17702ea))))) (q (q (q (q (w 0xc1e15d82bf0932 0x2b42206c3830819 0x269c61c448387aa 0x8d411b86010dc2) (w 0xe4a247c2ab0466 0x10c0324499807a 0xbaa032c0a3014a 0xa401e86d918be)) (q (w 0x88457440a38cda 0xbae15a82b3031e 0x3262169c41505a5 0x85c1bf44a58516) (w 0xc1443042178566 0x246a263c0fd0202 0x58439e44cb8516 0x134e0f0888689a3))) (q (q (w 0xf227dc4ab0b25 0x249c55c45378a3e 0x12ec56345419486 0x1af402a86b88a8b) (w 0x157e65786c48aaf 0x155a2b1c5370775 0x155e60684eb070e 0x1b122bcc3f11875)) (q (w 0x32e22cecb330362 0xada02dc00300b6 0x145c37945a183d2 0x16a665185928b4b) (w 0x24aa2dec8c30cc9 0x214c071829f18ea 0x2fc026823d0c7e 0x51405880251562)))) (q (q (q (w 0x131414f892b0e62 0x1d2a2ebc625010a 0x1cc40a2804f0046 0x131401680850052) (w 0x1e24398402d810a 0xb6016860f810a 0xa43a580271281 0xb40e9805103aa)) (q (w 0x66c3078085098a 0xb61bb8beb0bae 0x13140f480bf0e61 0x18ae1e08adc8baf) (w 0xc6e1a7831b0699 0xd3e2a88503144d 0x18c6623859904f5 0x1d4c2268a070eb9))) (q (q (w 0x7ac15b463f86d6 0x1a5601685928c93 0x19ec3408cfd00a9 0x5dc23640558cfa) (w 0x165c0e1885c88db 0x1a9e25f84de8d3b 0x1aa62c285750fc5 0x3122246c48d0d4d)) (q (w 0x91415746a787aa 0x152c20246ed83ea 0x307435a44058dc6 0x150c26584048dc7) (w 0x150c26546ef8e0e 0xa742ef46f38e0e 0x185c0a5814f0bfa 0x1bbc371867d0de6)))))) (q (q (q (q (q (w 0xb8414e85d88de7 0x19dc308814b029e 0x1b8c379854b0996 0x1bbe38385430dde) (w 0xad41bf81eb04c9 0x1c1c37782831646 0x1bce19688728ddf 0x1c62264c4c90055)) (q (w 0x293c00546fb8a06 0x1c66262878a8017 0x132a252c5530949 0xb1c47a44cb8aa6) (w 0x141e2a885068e43 0x213a038c4c300e1 0x6942194733897a 0x1cf62a98c068867))) (q (q (w 0x1eea133c4c104cd 0x5cc02d473f8986 0x3a6074802c80b7 0x259a3a1c6f311b1) (w 0x147c2a34745897e 0x3262a980c88a8f 0xbca1c9c0290725 0x147c1dd42f38976)) (q (w 0x33618080cc8e9f 0x21f2108c4bf0421 0x168c0c44761897e 0x6be0b981ae8313) (w 0x20bcc4c502f1 0x943154001896e 0x16962cc85a48c57 0x6ba28ac51508dd)))) (q (q (q (w 0x130c0a341af83be 0x91411f8006828f 0x1d9606c8b3083bf 0x314a3b6c71d119d) (w 0x2a54629477d854e 0x9dc14189a105c2 0x16142ba854304e2 0x64c55447898dde)) (q (w 0x60423c850903aa 0x171436784f700fe 0x31c23c5cc0d0a86 0x13dc51681930a12) (w 0x60423d847900fe 0x1e2c2a586b70f4a 0xe0c4a08c21059e 0xf641dd83b90596))) (q (q (w 0x15fc0d18c2b18da 0xed408a876d022e 0x26840698543181a 0x11e62a585c48777) (w 0x2c8c1378d2918a5 0x1e2417089a10776 0x1bbc2c285750a86 0x45423c87a48777)) (q (w 0xeec0a08afb0f13 0x36423c478b834e 0x69c3c580d51596 0x152c57b43bb8776) (w 0x1db403f882b1516 0x4543c48289050e 0x150c13a826f022e 0x9d61da83bb181a))))) (q (q (q (q (w 0xeee347854d0cb9 0x15f213ac2750e0d 0x2d0a143c289050e 0xa1c164856f064e) (w 0xa1e2818489090e 0x2e5223cc2371341 0x2152244c4570a86 0x225a2a6c57f0aea)) (q (w 0x11e42a1854d1752 0x13d427f8b9518de 0x11e660685430912 0x122630b854b0c21) (w 0x1e7c596850906fd 0x2c8c3838283181a 0x11e6383847918a6 0x15d413b82830ef9))) (q (q (w 0x13d611987070b0a 0x13d444884271581 0x1f1457e89a307ce 0x1ef42818457050e) (w 0x1bbc23c870718da 0x150c13a81110a0e 0x4243094275981a 0x11e61478a14850f)) (q (w 0x13d60ee88290569 0x6660dc81bb0331 0x1862283c0431935 0x19ba2a6c61d0b32) (w 0x199a377c66b0b32 0x155c3e9476d8dea 0x339c332455789d6 0x1e2e2628c028efb)))) (q (q (q (w 0xba423d80230795 0xf2e28d859285d3 0x11ee39f819314fd 0x221a3c8c9b30ad5) (w 0x1ef444888eb0376 0x114e22986408f47 0x1eee32085250ccd 0x6ee44881bb11d5)) (q (w 0x6c619886350361 0x134a3dfc1810b19 0x100c00844d383ce 0xc423e3c41f0f87) (w 0x314c13b828b0b92 0x1cec191892d0ae2 0x150c42687a9089a 0xb8411c83df0b0a))) (q (q (w 0x31b438389a107d2 0x1f1c606431187ce 0x1aa2188c3110896 0xa0c1458c53080a) (w 0x31b438389a104ee 0x1b8c60688eb0d53 0x225435447c78622 0xa2444387c70aca)) (q (w 0x1c1c6068275040e 0xb822b2c3110dc6 0x33c116823912d2 0x15bc63684ef0792) (w 0x16142a185651122 0x9d44d081ff0afe 0x2fdc2024565981a 0x24022b7c7070a86)))))))) (q (q (q (q (q (q (w 0x15ba278c45709e2 0x101638384050516 0x2d322b7c5e303ad 0x69c38b808305ca) (w 0x1c1c13a82090ade 0x2e1462941a7981a 0x31b41648237064e 0xf343ce84ef05b2)) (q (w 0x8ac06782330792 0x7fc2bf85850462 0x13c44c387071342 0x303413a85650022) (w 0x5ec26281a68457 0x30342b280110456 0x1b8c25f889714d2 0xad20d3cc210622))) (q (q (w 0x69c202828315de 0x1c1c13a82070412 0x10418886e3181a 0x110a020c041098a) (w 0x152432b41a782ae 0x58450d42098c82 0x53c2ed422b874e 0xb9661f86130cf2)) (q (w 0x1df2188c1e70919 0x33d463e8159187a 0x204c67d8864864f 0x136216cc4bd05b2) (w 0x1d52246c5950aba 0x24041d0834119f6 0x3332277c4c105c6 0x102c08487b31722)))) (q (q (q (w 0x15746688ccf1762 0x1d7416e89810ad2 0x12ac211840f062a 0xb76386830b0b02) (w 0x1b943ae80850dcd 0x218a18ac2dd0956 0x1ce418a82dd06d6 0x1ce41b5891485bb)) (q (w 0xc5616e84ab083e 0x1b943ae83650869 0x124a16ec2dd062a 0x12a218ac2ff09ae) (w 0x150414d449391c2 0xab410e855303fa 0x64c29985730ad6 0x64c2bc895c8327))) (q (q (w 0x64e24384810eba 0x7f633584ad0cd1 0x107c20d84870591 0x113a278c44b0537) (w 0x13c60b984f1062a 0x191a299c9730d61 0x150634b865f0af6 0x1576205830f0db1)) (q (w 0x6dc5a187570d45 0x103c084855d0366 0x108c30d86bd181a 0x6cc0db8b430896) (w 0x1574236866c8abb 0x6cc0db8b430356 0x2d0c0d5846c8abb 0x17da2b2c1b3036e))))) (q (q (q (q (w 0x283c014864b166a 0x18442bd86068ad3 0x92429c84ff0ad2 0x112c211840f0466) (w 0x6dc5a1853709e2 0x1574278853f0366 0x303427d85968a7f 0x14dc22585390ab2)) (q (w 0xa40d981b71686 0x13ee29f84f10056 0x1d5c2a081130cd1 0x14e4207838709fe) (w 0x44e22584f10aca 0x13ec089846d0cc5 0x6dc5a181ab0aba 0x1d72089c1110366))) (q (q (w 0x2d0c08989731376 0x112c20d81b3036e 0x1d443ad80108227 0xacc089844b04aa) (w 0xb742d441ab8366 0xac3ae8c0d12ea 0x1f0c22581130356 0x164a0d5c44b083e)) (q (w 0x87c07f41b798a6 0x12d430b40ff8206 0xad408987ae8207 0x19212ac1770526) (w 0x20da01ac1f5006a 0x140c44a40658946 0x40e081860c89e3 0x13ee30682790ce5)))) (q (q (q (w 0x1cfc0f3802109bd 0x5cc0ba8739090a 0x14de2cc86e08043 0x2fe229fc2950f5d) (w 0x8d433b40218042 0xac0db45418bee 0x2d945bc844e836f 0xd3402589f68ab3)) (q (w 0x27f2025c6f90eaa 0xa74364455d8442 0x53c0a986030bca 0x56c2f245658296) (w 0x144a945698d92 0x15e61208b468adf 0x81e606820704e9 0x143e44783230a1d))) (q (q (w 0x2ae16488130155 0x1e74278821d087d 0x109440544f19122 0x314429e457f8aa2) (w 0x161658080bc8b03 0x179c2fc81530bdd 0x16140ac8c548b53 0x178e0a586128b0b)) (q (w 0x16162d485850cf2 0x1132354c0851831 0x35451f46e79486 0x3b43f38a5715f6) (w 0x13c60dd84f08ea3 0x1e760a0810b0e8d 0x69a3e1c9d90bd5 0x170c28041a786aa)))))) (q (q (q (q (q (w 0x170e1ea87728a03 0x124424a83030e55 0x1dce1ea83b68923 0x4ba2abcc0d0aad) (w 0xc74469409b8136 0x166c63147c78642 0x1f42c147cb8056 0x6045fe407d8006)) (q (w 0x65c05445839586 0x12b430b40a988e6 0x113461b844a8f9b 0x1f5e008844a8fa7) (w 0x1f8629084cd0079 0x55c00747e38e2a 0x1fb606f80e11492 0x18da3f7ccad0289))) (q (q (w 0xf841f584bb0456 0xf429381110902 0x1f123fac7e30a42 0xf43f187f50902) (w 0x15f42a247f58a42 0x135c1b945458b4e 0x12ec17189c1157e 0xc6e18d82c886e7)) (q (w 0x148401e84570df5 0x1be23fdc7f50e2a 0x278237cc7c71346 0x1be42d782d913e2) (w 0x1fec1c8838d1026 0x149c0888011097a 0x1c542928521007a 0x13c401e42d98fea)))) (q (q (q (w 0x1fd438a82d90a42 0xf41f086368df3 0x44437c83eb0a42 0x1fd438a82d90a4e) (w 0x140c2a8832885b3 0xf412b84570653 0x1c5429381110a42 0x22444b58ac08c6f)) (q (w 0x4441f583e10c6e 0xf428185510a4e 0xfae21b87150a42 0xfac31bc4570b01) (w 0xf4281855104ae 0x18da1f5c7150a42 0x140c1f586c107ce 0xf429381110aa2))) (q (q (w 0x149438a82570a42 0x130404286fc87d7 0x18443746f985c6 0xca619488908f8f) (w 0x148401e84cd07d5 0xc6e171831a899b 0x2c723fac42b0c2d 0x34c07447fb8336)) (q (w 0x6b45f187449003 0xb5e16b82b48e8b 0x2c4408480c30c39 0x78c13d81430d7e) (w 0x21e083808703ba 0x21c0a08723056d 0x19bc12c81070052 0x1f9c2f240878cb2))))) (q (q (q (w 0x41c32c87e3010e 0x34bc3988262810f 0x30c3f186588187 0x41c63480870056) (w 0x244435140878cde 0xcf2061c6bd007a 0x9660158c0d007a 0xacc11085351041)) (q (w 0x112c14a8971054a 0x16ca12cc42304b2 0x1e42d9427b822a 0x154c3d0433d80fe) (w 0x236c01e896c8bcb 0xdfe31e837e8e47 0x256231ec21f025d 0xd8c22647a187f6))) (q (q (w 0x201e4e7890c86c7 0x202e60684c910f5 0x201e57d80eb100d 0x12140bf81e703b5) (w 0x11d426b86dc83b7 0x2dcc66484ad039e 0x8c01286d908b2 0x179401541cf8ed6)) (q (w 0x1b6446d80c288eb 0x2c423a87228187 0x11d63ca8a9b0b66 0x11d42568ba90db9) (w 0x23ac6d90aa6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,98967590600839),(5,136905372663886),(6,98967590600851),(7,657604719695413264),(8,133605495595214),(9,807170154837630486127003123784),(11,14362001441),(15,1071983166963925160),(16,1071974372884160623),(20,516155),(21,1572993),(22,639039),(24,828755250638954631),(26,524949448326762068645235622033),(28,136905372786861),(30,16241320050),(31,39549238965625901218831920415021391894),(32,1761403),(36,534852967607865303783185719431),(37,71939609635728220680216774),(41,14362820694),(42,73148498453714978889793586),(43,1071987015925760166),(45,6494033120253912924299),(50,1085494517749588141),(52,1121520017106133149),(53,73148498557346151113310342),(56,127005405356167),(57,16241279009),(62,126457730261131),(67,1116994970222682139),(68,15637995687),(70,619043773083218630849585438749),(71,589328979830607670111020073094),(72,123709823811729),(73,8928800659505587011643),(75,73148129626917696531210319),(76,114910240563337),(77,63173310847859545213141137),(81,1089973372995911793),(84,74962256325246109491863718),(85,75264524673627467569266864),(91,1008889889078911009),(94,7084252339176946802713),(95,130853696135307),(97,133054732435570),(100,1121515067021893802),(102,63173790476715710720688274),(110,1121528813870317737),(116,463919145969770518),(117,1286283),(118,1228945),(119,14362271850),(120,8928922272640055427186),(121,72844901764127625510502540),(122,65591900248762061748813964),(127,972877035583225992),(129,113260167553052),(136,1753174),(137,1121520016770343085),(142,8855450582408893153424),(143,936828446616674440),(144,9187523502581048737944),(145,4722915986902954401854),(148,66800826086393288456257672),(149,1121528813870391501),(150,8154433764214355206280),(155,923333041904107668),(163,127006882013327),(174,75264524592556074924744849),(176,14832836817),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,1121530463808970936),(182,92918531571846),(183,95117554827398),(184,99515601338502),(188,1117020814585495690),(190,1071953479679983751),(193,1071983166561042566),(195,132505044328583),(196,2474746159650508610282520186388512),(201,616565474784699833593200255148),(204,72845455328593169156866193),(205,1531967),(208,554655172902083275097735888928),(211,4722803380417313579025),(212,102266125508746),(213,8302007728898189926462),(215,8781429385393897324678),(216,554659402592731777021990486030),(219,864756007023673406),(221,136905506914477),(222,16644980855),(223,71333560143779537324466315),(224,15101264029),(227,4501523517975896342554),(230,14429921343),(231,8929296071408925687919),(237,8892402627248079364265),(239,869296444452053127),(252,576525631207882811),(254,131953878491194),(257,16175079640),(258,136902151110825),(259,12550840443),(260,133053390217270),(261,1085497266461343889),(262,133053390684339),(263,132506251927705),(264,1121528814004461749),(265,864758206584176702),(267,106115490013355),(269,137453718905011),(276,12953542832),(277,8892402627797499715784),(285,136352327991353),(286,1071962826267304078),(294,9187577554574280925337),(296,1099010263091732652),(298,1013428676367589528),(300,73148313828646055209197630),(301,549472143847866410),(302,137455128240301),(303,549472143847800858),(304,549471593488007194),(305,136353267253359),(306,131954348875957),(307,127007485984903),(309,1071983720075231367),(310,136905372737757),(314,1458299),(317,8929066390027154538610),(318,4868323061667661309640852731199628),(319,130853696225425),(320,58337570689430827004280978),(322,851247953900666912),(323,8264843959346414444571),(333,1121524415823880413),(334,15100747921),(336,71939609680763667063554182),(338,1099002018902016177),(340,132503634911401),(352,8929233055646141317142),(358,133605830860978),(360,9150688575523980214422),(361,4722803382066648457245),(362,807172572689278726433099333704),(363,1071962826737057945),(364,16174211127),(366,126458938499183),(368,10201554968),(370,1008911880117420065),(371,1071983720075485319),(372,71939609680764767179522183),(373,9039994573342993907826),(374,1974459),(375,1117020814652858544),(377,1085494518890602672),(381,4888650045273050160951217225130016),(387,67077592154179),(388,12953493649),(390,8929151978757616566298),(392,136905372598441),(393,73148498561853053369696456),(394,1049465171041722536),(396,58034047669664598922551360),(397,71939609631222971718238350),(399,864774697177841687),(403,8265006138415117197345),(404,9187573047676387385530),(407,495439944778072134),(408,495439944778072078),(409,495439944778039310),(410,495439394686681102),(411,1089937637928083513),(412,15101264017),(413,8818557095911009960143),(414,133050706026610),(415,1094498969097773234),(416,123709286916303),(419,8781645588966497951942),(420,8154397743114857177230),(421,1071980420332642446),(423,1121529913985695921),(427,1126036812147949749),(428,117269494288329120636485649),(429,1080925489058750487),(433,1085498367181193392),(436,116562259992721),(439,4464404833902378016800),(441,8892371099301170503857),(443,516150),(444,123709555286161),(447,136902151209131),(450,1126032412759138461),(452,36876480659243698424832029),(453,508960090113040416),(455,436899196600541213),(457,549504033107746875),(463,4243233078744281899050),(468,4243043903368260198426),(473,86321730207798),(475,531473140380483654),(476,531473140380483606),(477,12483256387),(478,531472590289027094),(485,4722915988552020377655),(501,126451823632439),(502,968384431072116872),(506,84672664125494),(507,995409880751325326),(511,9150634522432981614804),(513,123709488226508),(514,105561371451425),(515,8781645593914367402126),(516,123159127646304),(517,549489738181591066),(518,950326597691981850),(523,9224489062619445428397),(526,136904298856605),(533,436899197137412125),(534,436896997308817433),(535,4501537040870077489214),(536,517963990832963654),(537,16174653579),(538,13960339654),(540,4501550554418812665918),(541,576514084792107088),(542,62266542601589535667847226),(543,1121529909959033000),(544,4722659249284775673885),(545,576514084523606048),(546,1085473625552060585),(547,851247403742085146),(553,1116998273186873401),(555,1884387),(556,1982691),(557,9150670558927454077101),(560,4722915985253485469751),(561,14429692051),(562,1040449725315334286),(564,8523364149784627757195),(566,133053457735850),(567,4464643538427195088921),(570,1089973924295393394),(571,1089998668676251814),(572,1126033512270930101),(573,127008761004201),(575,833262699496456326),(577,4722911471757045719072),(580,10469990428),(582,1130536013192208592),(583,329433378858583189892614528350620163112992),(584,9150634525732053311656),(585,1080994217798074540),(588,8928773633509507473470),(591,508960090112655377),(594,12550750365),(604,14352071353534306369614),(611,8154379716068944035988),(612,133049564938337),(613,12550815901),(614,7986438199),(615,1013431426757615773),(616,1085498366912831664),(617,132503232209073),(627,71939609676263915861434572),(631,69823768112992283472289931),(632,136905506914520),(634,130854837133454),(636,75264487721594724554514639),(637,7600923335263932358715),(640,1837534626517254196),(642,1121529914053107933),(643,465519862226156918735029526667),(647,1121528813870227632),(650,4464630027628312977433),(657,1008923428546789520),(665,8929197025756456042582),(667,1117025757152821361),(671,1116998822540845208),(672,864774697379110967),(674,9187564043223227007144),(675,4722884457306039967806),(678,1117024659453255708),(683,73148498120447506885828658),(684,1117024664621424808),(686,137453718937781),(687,8855446079355061403737),(689,1089919494174326806),(690,1116958682647896093),(692,9150593946049359388705),(695,8966153565948462940307),(700,136902151200949),(701,4280162589091381600311),(702,124806650757288),(703,133604958503069),(704,75567051303474945685389498),(705,9150666055327894225031),(706,8265006121922442493985),(707,14563532854),(708,117657945882758),(709,1085498366040187053),(710,1071958977036796042),(712,4464630027627574779929),(713,576527830432464958),(718,1080987069696835665),(720,12953518225),(722,549505682576826430),(723,98967590600871),(724,8265006121922442043416),(725,3187015),(726,15089887040847405711394),(727,1035908187906162790),(728,1261707),(730,1071983167567954090),(731,1080944184179867760),(732,106115422830746),(733,702641815480746012),(734,8265069188810168598620),(735,1099010814994915499),(736,75264672261105151725215952),(737,544988887064903712),(738,80273610948714),(739,702645114417717281),(740,702640711069343769),(741,15906513073),(747,113812406673547),(753,8264843959344669401113),(754,106115422896282),(756,684627416971264024),(770,544971292731129894),(775,1695891),(784,136902151209129),(785,12416393279),(786,13893189830),(787,4722915982503162921015),(788,927821796849270862),(789,126458401448087),(791,123160135016604),(792,9150666023438097121409),(793,1008912431484043360),(794,508960089509019662),(795,75567051303474945953824954),(797,4243165518152532975642),(798,6936809037162194616460),(799,16175079631),(804,16174817464),(816,9150593984536695742522),(842,576527830432464974),(845,106115355795602),(846,9224493566215851565227),(851,4464643554371925893176),(852,130857320439978),(853,15436791927),(857,136355683942519),(881,15033393248),(882,131956832059503),(883,123709018407069),(884,1013422628717961364),(885,9150666047626010296409),(886,869298093518168209),(887,1117024661466521658),(888,119311441690777),(889,16107036751),(890,3948067152569081397327),(891,74962330121229603585056975),(892,1040450825364340943),(893,136905506963666),(894,8781627576767011668110),(895,1080949679992873053),(896,10268819591),(897,846763051541749900),(898,576523981604839483),(899,1523835),(900,12482781247),(901,136354878636151),(902,16108011631),(903,12550545547),(904,16643973207),(905,16644751479),(906,16644882551),(907,1094477525801844870),(908,13892976810),(909,118211527385238),(910,1958115),(911,102266997989522),(912,133606770745557),(913,133049497829486),(914,1126036812349456562),(915,414381199000559645),(916,123709018415257),(917,132506252411087),(918,14429659278),(919,14429667481),(920,1695898),(921,1085495068646301872),(922,136905372737756),(923,4243161012903638130713),(924,15436726383),(925,123709286916241),(926,12953542813),(927,127558852821161),(928,990898031430893708),(929,8854874054577520951310),(930,9187564044323342647469),(931,864771402066083904),(932,1008886590141939808),(933,837749804301860922),(934,837755852756664378),(935,517962341498273814),(936,16174489745),(937,15101264079),(938,1040449725382910154),(939,16711950543),(940,15101190349),(941,15101190297),(942,15101305032),(943,137453719003309),(944,1085481871889268902),(945,65289816381322892860866696),(946,10336018567),(947,67705232991777178549624849),(948,134704738697416),(949,130853696102535),(950,569508637069900113884280905786),(951,121510196510920),(952,1126034062026875085),(953,4464643543925894299718),(954,80273610948662),(955,896281202871910422),(956,12953551021),(957,1581229),(958,8265006138415116664865),(959,1117015867252219958),(960,1117015865775882297),(961,13892821131),(962,13893066891),(963,123705326420022),(964,842258351731556475),(965,113811266027659),(966,842253403660337206),(967,14315123807345938333762),(968,137455329837229),(969,123709622001783),(971,752164363649351735),(972,10336018579),(973,12550611091),(974,7084256871918599192640),(975,1949883),(976,1121520015226773657),(977,9187573047676387098792),(978,102814740168794),(979,10335993995),(980,123709622509772),(981,8929093428119875035250),(982,1071958977708130470),(983,1116998823077904536),(984,130854367469737),(985,13892796566),(986,1076408695292084246),(987,4722884457307113709630),(988,132504104698040),(989,126456320417850),(990,136905506963634),(991,8781690612863781126279),(992,4501523518525920698394),(993,1121502422704242712),(994,136905507012824),(995,8117490736470296862868),(996,136355549806721),(997,70926017052769),(998,85769491177500),(999,132504104575133),(1000,16174817453),(1001,123709823770777),(1002,8929061886975671803965),(1003,1094498419006431438),(1004,9187577551823958278313),(1005,121508115734677),(1006,1117019166458519654),(1007,130854434504843),(1008,15503122487),(1009,16643973175),(1010,1085498366644265136),(1011,1261713),(1012,517946946456313882),(1013,136352328261805),(1014,7932780074412939157537),(1015,119310837670030),(1016,15101198536),(1017,35667554709024130031992854),(1018,5755861585890302902331),(1019,7600554004360494235662),(1020,15101255888),(1021,1572927),(1022,7969898747490334834833),(1023,1116998267818156087),(1024,3800425643784360353817),(1025,9150675061424751337652),(1026,75264635322574957832405161),(1027,133051444306034),(1028,116010960453811),(1029,133048558272609),(1030,1116998270905163831),(1032,4722911482202070376473),(1033,132505379938511),(1034,13892763783),(1035,596759038729692485308101558416),(1036,544971292731113504),(1037,130851413516327),(1040,1117027414004408500),(1041,132506252443793),(1042,5571448169104933314598),(1048,15101198493),(1049,995413729243398294),(1050,1990894),(1051,1085497268072218825),(1053,4464630029828476837910),(1054,1085491220020134095),(1055,614091403999172342835942637630),(1056,1089994819714605265),(1057,14430101639),(1058,4722803382066648186909),(1059,113259899117592),(1060,8966131047950527881366),(1061,1013431426354913487),(1062,123709890961623),(1064,136903694753961),(1065,1040449725315760270),(1067,132506252443863),(1068,130853024940171),(1069,136904298930380),(1070,1121529361075757232),(1071,6862891440529069260833),(1073,13960339658),(1075,132506252378321),(1076,64877025058838),(1077,12953493680),(1078,16643973226),(1082,1228935),(1083,1761415),(1084,15101264077),(1087,68010047157495888950247560),(1088,12953518253),(1089,15101296841),(1093,977398780709625990),(1094,126458870554720),(1095,1121528814205984944),(1100,123709823754385),(1101,614080524773717556881762517024),(1105,9150675063077240275156),(1106,123709622419609),(1108,72846562326914918312706221),(1109,1126034609567867050),(1111,16309403835),(1112,134156727976156),(1113,963853891262038105),(1116,851243555451494426),(1117,1071971074416623761),(1118,13892763793),(1120,86321730297995),(1122,14429937811),(1123,12953518237),(1124,614092315121305111339552153772),(1125,118761685377159),(1127,9224466535823403532434),(1128,8154433776310325674119),(1130,8486475169637500305608),(1133,16241279039),(1134,127008761372807),(1137,136904701657257),(1138,9187550532427432263849),(1140,1121530463808970968),(1141,136905507045596),(1142,15101296721),(1145,102815814008966),(1147,133606502310101),(1149,9224241334399142174874),(1150,1085498367919128681),(1152,1040450275608510671),(1153,1121528814205984976),(1154,1228939),(1155,1728659),(1156,102266997907598),(1157,4722659247085215547417),(1160,4722897966455654572094),(1162,1071971074416672966),(1163,16779108559),(1166,120956816359563),(1167,106114483200145),(1168,14564352151),(1170,8117522241875204046988),(1172,4888650045273050160951217225138208),(1173,12885426239),(1175,1008911879848984609),(1178,16779190479),(1183,106115422847129),(1184,13893157002),(1185,136903225057464),(1186,16617195862012337906097615151594356742),(1187,2028466291749552967052931537059858),(1189,14429593735),(1194,481935193277063238),(1195,1163287),(1200,66498742345067553988214924),(1201,118211594018951),(1202,9187550511533959545004),(1204,118761685926041),(1205,14832697501),(1207,8265069192107898028065),(1208,12953452701),(1209,1089989871509602502),(1210,1089998117913944265),(1211,8892402627248079315142),(1213,133055336538247),(1214,132504104698001),(1215,118211191816345),(1216,1085498367919333575),(1217,1085498367919333552),(1218,132505379938449),(1221,1040450275608019079),(1222,1126032960300204171),(1223,132506252443860),(1224,864771402401325089),(1225,133055337078985),(1226,65289816507438526236926088),(1228,132504104665233),(1229,127008090284167),(1230,1892539),(1232,1007670),(1233,136903762043084),(1234,1121523315976560841),(1235,136903761952921),(1236,136902151110809),(1238,9224462011331243311274),(1240,8892393620597372199057),(1242,1121528814205984941),(1243,544988887400505424),(1244,1126034063435989165),(1246,113812004118673),(1247,9187573055373639614641),(1248,1044962122311327951),(1249,508960090381475872),(1250,71939572746743123132670154),(1251,1126034063100682449),(1252,941318849084227671),(1254,864770299802632225),(1258,1008885488482263073),(1260,136902151209113),(1261,121510599155912),(1262,106115422691473),(1263,9187564043225576104141),(1266,102266997989527),(1268,1117015867454570701),(1269,13624262795),(1271,103916332540050),(1273,968379483135492160),(1274,4243188036150669828125),(1275,8523368657784717525126),(1277,1121523315305160857),(1279,9187577554575019221164),(1280,517963990832963606),(1281,86321931640974),(1282,1035913683047768091),(1285,136903694680245),(1286,136904298659993),(1287,4243165518152532975645),(1288,16711950544),(1291,15101264085),(1292,936852637952909448),(1295,10201063448),(1296,1121520016837714127),(1297,1121523315305357481),(1299,1126034063368880305),(1300,1117024664621359281),(1303,84672664182919),(1304,13825335350),(1305,136353335009399),(1306,86322065752118),(1307,481935193277063182),(1308,136904298914000),(1312,1071962825327517838),(1313,123709890822301),(1315,436899197540114461),(1316,118207634554904),(1317,78621591609398),(1318,16309428455),(1319,16712081601),(1320,12550643854),(1321,98967590600758),(1323,16174629009),(1325,941311152100073542),(1326,130853696258063),(1327,119311374639250),(1329,16107036726),(1330,517946396499173398),(1333,102814740168758),(1335,106114684625049),(1336,106114214731921),(1338,106115020071065),(1339,1094478076094660755),(1341,869298643206905910),(1342,990895282651816076),(1344,1071955679173247144),(1346,810742502202212376),(1347,481935743771074586),(1348,74962293209714411527602344),(1349,98967590600810),(1350,869296444452053046),(1351,137451571470490),(1352,1117025214578606253),(1353,1080977166776877137),(1356,8265109701964690702432),(1357,98416425255046),(1359,8486434621294243856518),(1360,9224466535823135162514),(1362,1071958977036902542),(1363,1008911879848673313),(1364,98967590625448),(1365,14429569159),(1367,6161892629038070423602),(1369,1121502422503882887),(1370,130853696225419),(1374,927840490828922958),(1375,1040455773166624934),(1378,117657945956491),(1380,1013431426690441373),(1382,62871669594184056575180936),(1383,11208343687),(1384,576514084792107040),(1389,963872585308897422),(1392,10537255051),(1394,12550643862),(1395,1117024662808698958),(1396,1089970077414260850),(1397,106114953126023),(1400,12953518261),(1401,837768498281513023),(1402,53332555513885),(1403,98967590600794),(1405,1253511),(1409,50033081278518),(1410,16175194339),(1411,837768498281513018),(1413,864790096045736000),(1414,105562915332160),(1415,132502963699878),(1418,864793943195304000),(1419,1085491220020134100),(1421,1008919573410086987),(1422,12886425663),(1425,106115422896298),(1426,16711950481),(1427,1071983720074371111),(1429,121510397894802),(1431,136355616964781),(1435,1008891537675518010),(1436,134156728000690),(1437,9150287705671201398812),(1438,1116976276981891161),(1441,136905507045564),(1446,113812742193290),(1447,1071959526792716430),(1448,1008908581582118970),(1450,1126034063368880300),(1451,1121526065158389941),(1452,436884901674221593),(1453,6789199049178161004692),(1457,864790096045735999),(1458,1117024664621359272),(1462,1099008064873668765),(1463,557138306461838821665126088838),(1464,9150548933144977547322),(1465,133054732320879),(1467,1116978473857392668),(1470,972895727415115923),(1472,1008923974476578905),(1473,8929233021562488823895),(1475,132506252288153),(1476,9003092095590183960748),(1482,2048231),(1483,1085473625149415478),(1484,1080977166776803382),(1485,869293696008462390),(1486,123709488234700),(1487,4169401059855294529565),(1488,84122774093878),(1489,1085466478055358632),(1490,10268844167),(1492,2048241),(1498,12483256435),(1500,702640713217318928),(1502,67706708771828323725033504),(1503,1008905284121591904),(1504,47153494062834282639663137),(1505,54408008319310177917214753),(1506,702645114417979425),(1508,517946396499173414),(1510,810742502202146832),(1512,1035926881885814886),(1513,549472143847866394),(1516,8264974609920868843616),(1519,136355549028458),(1521,1121528813870096557),(1522,136355549028442),(1523,12953550993),(1530,131948845293658),(1532,16107815023),(1535,10537345171),(1536,810742502202245148),(1538,10537279627),(1542,1982587),(1543,9150593965844059193473),(1547,13892763675),(1549,16174817468),(1552,13825433678),(1553,1126032412759253165),(1554,8781690612866063106217),(1555,1116971876787626000),(1558,8781487931639095967879),(1561,136902151151773),(1562,113812742430859),(1564,1121528813870317752),(1570,132502962659367),(1571,1080962878159519856),(1572,4464643554371925901368),(1574,707150363447312490),(1577,12885909568),(1578,864776896872423488),(1582,15436013683),(1584,132504104140906),(1586,124807523311784),(1589,1126034063368921269),(1590,16644006008),(1591,15436046438),(1592,9224466529224052015272),(1593,12483256374),(1594,12953493657),(1595,8892402629995583348912),(1596,106115422855313),(1598,102264782938136),(1600,126454038716440),(1601,9150512885652569923662),(1603,869297544500707496),(1605,54408008319310178454085665),(1606,12953428113),(1607,136902151053457),(1610,7600761203479598972961),(1611,8855139800492855271457),(1613,56826155056903920744022156),(1614,869295894763380881),(1616,131953878589552),(1618,9039994594235594236111),(1620,1040450275608486038),(1624,7895909108658951888924),(1625,13624287371),(1627,102265051594898),(1628,53198934853679317580349574),(1629,10537320587),(1630,74962330125720556278251693),(1631,6862873421734660751393),(1632,614090803336724210853124178064),(1633,1085491220020142233),(1636,133056342933615),(1637,12953428125),(1638,126456320352314),(1640,15435948122),(1641,9150593952648576835612),(1644,12953395353),(1645,1116958684795871261),(1646,3948017612972643278877),(1647,9150675055377772871837),(1648,132506252402888),(1650,7084198295981418356761),(1653,12550586515),(1654,16778748061),(1655,7084391982655930638369),(1656,102814740168732),(1657,1080966725309087856),(1658,105565599522880),(1660,837749804301860987),(1664,126456723005504),(1668,13825335399),(1669,932347388588277895),(1670,113262583472192),(1671,13825335386),(1672,9150670554527931424966),(1674,113809252499590),(1675,619043772972988578604921487516),(1676,8892366595151921602767),(1677,1035941176878686272),(1679,8265069139327850340378),(1680,8892199930625599651856),(1681,8855121781696299016225),(1682,13892788359),(1683,44131105699797613446176793),(1687,576527830432464955),(1688,657605269786771562),(1690,707145415577878634),(1692,15436013674),(1694,576514084792041504),(1695,16711688361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456187 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73e23a84ab039d 0x14dc36e44858e46 0x1dac11e81eb06ae 0xd5c4d644d7803a) (w 0x1b742cc86e10d3a 0x154c14184d7097e 0x73c1098475090a 0x73e46d803d181a)) (q (w 0x1b740ed81e115d1 0x116436c8b73095a 0x120417741db8986 0x113a177c36b0e66) (w 0xdac1a54475880e 0x2dcc1778cc88697 0x3324235843485df 0x12fc26f876116e6))) (q (q (w 0x1ac423489f688d7 0x1b8466483d504ce 0xcb4042800b03a6 0x110c5b983d1097e) (w 0xbbc363846b06a2 0x25ac288857285df 0x195a234c3671026 0x11a45b9446b891e)) (q (w 0x79c0f08ae909aa 0x1b8417d865688d3 0x12fc46d85730a1a 0x25ac41b8cc885f7) (w 0x2ba40f5868105f6 0x332217dc1e703c2 0x11a417d84a108d6 0x7640f586810faa)))) (q (q (q (w 0x236c12f827705de 0x25ac2b9425f84ae 0x24e12f809285df 0x24c2238c1b0055) (w 0x5cc0c687ac8127 0x24e6068092831b 0x303436c84ad1a5d 0xac04986dd007a)) (q (w 0x2ba414782a484bf 0xbee12f81e303ba 0x774574828f05d5 0x218a12fc25f03c6) (w 0x2a1c18586a306ca 0x1af4207875d0816 0x1b64606825f05f6 0x1b1c26480a284bf))) (q (q (w 0x24c36e825704be 0x1b841218c388147 0x10dc1e88b8307aa 0x754044834c84bf) (w 0x97c52386bc8113 0x7ac1b986810d62 0x332425681db0dba 0x202c22c86d916e6)) (q (w 0x195c485868083b7 0x1b6425686dd03d6 0x76440584c900e6 0x76c30d88070c02) (w 0x1f7c13d87b283b7 0x22426f425f839e 0x24c08387308113 0x99c36e825f0cda))))) (q (q (q (q (w 0x67436c8cc9095a 0x202c25580730e32 0x24e4058b7303b6 0xcdc37083e71871) (w 0xaac04986c70466 0x236c0f5802b0d02 0x76e0ec86b100e6 0xe0427788d113ed)) (q (w 0x97e3d48b9d0896 0xd3408985cb0325 0x270437b814707ce 0x51e22c84c305c6) (w 0x25d42498193092d 0xf9c51441938356 0x1fbc22541938326 0x11cc16f81c50eba))) (q (q (w 0x67423d819308e2 0x96430d81090146 0x19b435e81470d46 0x76c4ce84590db2) (w 0x24c363807311b6 0x2552051c6b10986 0xf9c41f4097812e 0xb2c16f875d012e)) (q (w 0xf44e084710d46 0x116460684c311b6 0x1b7425686b10d7a 0x51e04986c70db2) (w 0x4720c9c3e716c9 0xb2c1e289730672 0x1af436c86a3012e 0x64c4ba875d0dba)))) (q (q (q (w 0x130c051899d031a 0x24c36386b1028e 0x27dc61a878a812f 0x6340c9809705c6) (w 0x9ac358899d028e 0x130c04986c708b2 0xbcc42b40978146 0x1ac404986c7012e)) (q (w 0x220c66040978146 0x50c05f80f08147 0x60426181cb028a 0x1b84506860081e3) (w 0x1b1c1198237046a 0x201c3ea411d8126 0xa9c06986010f36 0x3c40e9833d045e))) (q (q (w 0x1cc46d803d02f6 0xa8c01580970986 0x2140614073823a 0xac261807303aa) (w 0x33aa039c6570546 0xcf40d681a9039e 0x130c0ea81d1156a 0x30e0398681056a)) (q (w 0x30c0bf877b15d1 0x1ce039868110d6 0x78c0ee8af115d1 0x3c611980c380e6) (w 0x34c1ec803f0ac5 0x90430086e10ab2 0x2ba407880c30f56 0x7ac0f181dd0cae)))))) (q (q (q (q (q (w 0x24c36388db007a 0x1cc22c80970986 0x1ce042834a807f 0x164c2568b730dba) (w 0x24c36388db007a 0xac36c8c0d0986 0x236c24c403f807e 0x1d741758572812f)) (q (w 0x78c0ee8ae9051e 0x1b1c2e580970d02 0x1b7204bcc0d0126 0x81415486e10b4a) (w 0x236c3bd828315d2 0x21ac15a803f0da6 0x84c04b8c0d056e 0xf646d8c0d007a))) (q (q (w 0x1fc2044c4bf0111 0xf604986c7007a 0x1b4c35e86f50a65 0x7ac3f24097807e) (w 0x1b842cc86dd097e 0x1b1c015844f1422 0x25c35140c38126 0xd441b282fd05ea)) (q (w 0xf416287230186 0x332404986c70db2 0x34342c9403d807e 0x24e2838142807f) (w 0x1a5204bc1090c15 0x166428b85fd0966 0x180c2f98d190bfe 0x30e02085fb07ce)))) (q (q (q (w 0x138c22c88570ded 0x30c3aa831d07ce 0x1ea42f983df0682 0x476260883481e3) (w 0xf20a3c8570bfd 0x30c078811d823a 0x154c2f640c38be6 0x10e2078cb950052)) (q (w 0x17ac28d8147096a 0x30c2fe83e70c06 0x1d744ce8c7d01e2 0x1042c940f187ca) (w 0x30c2fe84b5028f 0x180c2ff85990a2e 0x287c07885fb07ce 0x3c61f28ce08187))) (q (q (w 0x287c2c940c38186 0x6ae061844a8327 0x113a0e5c457067d 0x30c10141cf8186) (w 0x12b4290859283a3 0x150c2aa85fd007a 0x287c0e885ff172a 0x51a0edc5eb0056)) (q (w 0x17ec64084af0056 0x287c0e885ff03b6 0x76e3eb803c828f 0x84e278829b0f89) (w 0x17ba12cc4ad0bf9 0x214c3eb426b8726 0x1fa401e826b1902 0x43463e85e704f2))))) (q (q (q (q (w 0x17ac0a18107009e 0x9640a385ed0bde 0x1e406181d10bfe 0x51c5248140828f) (w 0x9ee5be85e884d7 0xa6e0a38a490289 0x9ac14d88cb04f5 0x51e06181471492)) (q (w 0x74414182650f5d 0x324643426b828e 0xa0c1bf885104aa 0x32613581470186) (w 0xe0212ac0c30fad 0x1d72135c3211326 0x9540d5826b06f2 0x30c22781d10186))) (q (q (w 0x84c28186368357 0x13e40e742138aa2 0x6ae0e880c30356 0xd941af836d04bd) (w 0x30c50b41cf83a2 0x1c6c557847684ab 0xe0212fc2f505fe 0x95439d825f10f2)) (q (w 0x287c061803d0402 0x180c28d80c90bda 0x7440e785eb0356 0x73e06181cf0fae) (w 0x30c22587530021 0x954382803c84ab 0x17b40e785fb095e 0x7442ff85990192)))) (q (q (q (w 0x30c22781ab0c06 0x2f24622825a8193 0x18fc42341ab8402 0x43c61685e8839f) (w 0x1f9c03a81450162 0x5920e8c4ab01d6 0x17a212ac10d0216 0x168c313425f8216)) (q (w 0x1044209878e84f7 0x252c23185e88537 0x33b419342df980a 0xbae15185a90a86) (w 0x43c1458553151d 0xb7c13d85f48517 0xbac0e88a1f0bd6 0x2dc2fc82a30b52))) (q (q (w 0x180c52785fe83a3 0x17f213dc59b0b3e 0x32040c942eb950e 0x64c25581828327) (w 0x60e2f48143009a 0x60c42982eb0be5 0x17e42fb841504f6 0x45c63e81071966)) (q (w 0x252c2f4806d0286 0x102c18785fc8307 0x51408480770be6 0x231406f85ed18fa) (w 0x17bc2f384150306 0x60e2fb85f903a2 0x2d520c9c8c904a1 0x78c0ee8c870a12))))))) (q (q (q (q (q (q (w 0xa0c2a9822903d6 0x94624f85cc8453 0x7ac0f18265190d 0x21745d4819284cb) (w 0xa0c2a982650562 0x68c23641938452 0x3320c9c2290326 0x167c35a40cd81b2)) (q (w 0xd6c2ff42298d76 0x17e406982c084cb 0xac62cf87ca84f7 0x330a078c0f10405) (w 0xb065c382030eba 0xbae0698a0115ed 0x1962179c5550079 0x1b0a17dc6550b32))) (q (q (w 0xad401542b18562 0x113420f8034863b 0x15f201ac02b0e76 0x140c37d8457100a) (w 0xa4c4f7820d0176 0x86401587c90506 0xc9e27e803c841b 0xf219bc8350079)) (q (w 0xd9c688433d8a12 0x303a17cc49505f2 0xcfe0158293051e 0xd2e2078cdd15ed) (w 0xd3630c859f0c25 0x2efa1adc34f0079 0x2f921b2cc470b3e 0x42411443678212)))) (q (q (q (w 0x140c3ec843e8453 0x1424635436d8f7a 0xa3c31843738aa2 0x29ba1bfc02b0526) (w 0x9041b2439383ee 0x104e392803c87b3 0xf66015824707b1 0x10e60158c1b0f91)) (q (w 0x1e7c0e188ab144d 0x7ac0f186310aa6 0x70e015831d03ba 0xc3c573834110c5) (w 0x1534084840b0616 0x2e24152840f0846 0x18c42ba82b30442 0x1bbc21c81dd03c6))) (q (q (w 0x7ac5f28bdf0386 0x4420e1c02b063a 0x904505430b9402 0x10e40e08c008873) (w 0x111e01581c30c42 0xaca234c77b0055 0x70c527846907b2 0xbac08843d98056)) (q (w 0xbae52983d107ce 0x42431d88410221 0x112c227840f15ee 0x321c58382eb088e) (w 0xd3c120803d150a 0x2764234831d0566 0x70c527862107b2 0xa8418a41c38056))))) (q (q (q (q (w 0x169c575875707ce 0x156c225844d0a76 0x31941bf82ad0ac2 0xa4c0f581e306ca) (w 0x165c01581c3051e 0xbae2bd81108543 0x21e427f83e715ee 0x172c1c0875d0ad6)) (q (w 0x26fc508803d1286 0xa842ca84c3098a 0x7a4156837f06ca 0xa3c14981eb03c6) (w 0x216a150c02b0386 0x112c22685350ee2 0xa541a58c00855b 0xa3c2628abd1516))) (q (q (w 0xc5601581c30526 0x165418a82ad056d 0xa4c540802b0542 0xa8401581c3051e) (w 0xab41508204855b 0xa8415b42ad8056 0x2e8c1bf43158056 0xac0e1828f0526)) (q (w 0x33041df8cb6863b 0x2ce42b3844b1106 0xa5426282830e3e 0xd4483802b0386) (w 0xc5415487b10e42 0x70c14182950526 0xa84156831d14de 0x15bc05143158056)))) (q (q (q (w 0x2a8401a856713ca 0x1c8426284f309fa 0xa5414982a90f62 0x2e5422b81c30506) (w 0xc5415b85510056 0xac156831d14de 0xd9c3f440358542 0xa5413b82a90a9a)) (q (w 0xc7401581c30506 0xd401e82a1055a 0xd6150802b056e 0x14a410a85ad0a01) (w 0x57c0cf839d08ba 0x15d412d84ed09d2 0x11540e182770aee 0x9dc2ba82010356))) (q (q (w 0x5fc3ee81850562 0x12fc0c684db00ae 0xa8401582830f92 0xcdc01a81c3067e) (w 0x15e01a87c9097e 0xa4c1b688b90079 0x15c01a8a4f041a 0x8a401581c3051e)) (q (w 0xd402b8a4f069a 0xd601581c3052a 0x294c0f182830889 0xac0e1828f0526) (w 0x15c10282fa80af 0xa4c01a8a5303c6 0xd601581c3051e 0x2c1a02bc4c31849)))))) (q (q (q (q (q (w 0xd414782931a7e 0x28e01581c30506 0x78c05184450ddd 0xa3c1418035160e) (w 0xae01581c30526 0x164a01acb030815 0x12cc36d40a38056 0x1c5c606415f8daa)) (q (w 0x616004800504ea 0x139a0c6c02b1221 0x74418f419f883e 0x7442f741ab81a6) (w 0x8360ab85e88387 0x48a01fc02b007d 0x6cc4b041238056 0x251c1984215836a))) (q (q (w 0xa8601584608453 0xf2a0fcc02b03f1 0x13dc01e42ad8056 0xbee27185128563) (w 0x116218ac7170079 0xac155431d89c6 0xc7e27183968557 0x2b42198c02b0885)) (q (w 0x154401e433f8056 0xd36281803c8697 0x14ba1a7c02b0a59 0xac29543658056) (w 0xdb61c6803c86cf 0xf21bfc4e30731 0xac69e43818722 0xe46015843a871b)))) (q (q (q (w 0x2082153c02b054d 0x22bc01e439789c6 0xe76475803c8733 0x189a1e5c8b10079) (w 0x138c45143d98056 0x10ee47b803c8817 0x25ca221c7210079 0xac408444589c6)) (q (w 0x11560158d2e888f 0x242a22cc4e31325 0x138c4c6445d8056 0x11a653b803c88c3) (w 0x1eda235c7bd0079 0x138c20b446d8056 0x11de5a1803c882f 0x200a166c2cd0079))) (q (q (w 0x233c01e447b89c6 0x123e0158844890b 0x1aca249c02b1135 0x138c37b449589c6) (w 0xb4627182d0892f 0x329224cc4e31979 0x138c4bd449f89c6 0x1356424803c8993)) (q (w 0x337a035c4e300d5 0x138c0de44d789c6 0x46008803c837b 0x151a046c08d0079) (w 0x31c401e44e78056 0xc4e271831289d3 0xf2276c6fb0079 0xac22044ef8a0a))))) (q (q (q (q (w 0x120e01584828883 0x152279c4e31819 0x6ec01e405589c6 0xc36271830c8377) (w 0xf221fc43f0079 0x1e8c01e447988f2 0x826271820889ef 0xf227cca4d0079)) (q (w 0x15fc01e43298652 0x1406271855689fb 0xf2278c4f10079 0xac0d345038b02) (w 0xae01582d2834f 0x9aa0e5c1cb0079 0x84c01e426b89c6 0x9ee271827a8427))) (q (q (w 0x174201ec3730079 0x56467242d3984e 0x6160c2870686e7 0x1192271c51d0145) (w 0xa7c4954505810a 0x141e66d86c8853f 0x28a284c7390145 0x85c2f24511853e)) (q (w 0x9ca10bc5b90506 0x9ce179846911e6 0x28a0d3c3dd034d 0x59c591451397f2) (w 0x85c08a811711e6 0x1034193421790ee 0xc3c3c4810705e6 0x34542e287a50c52)))) (q (q (q (w 0x45c43b816702d2 0x52c1534327822a 0x29245358b63046a 0x34546788b1500d6) (w 0x5bc13b832702da 0x45408b8171042e 0x154c137899d10ee 0x21dc08a88f302ce)) (q (w 0x1484051406b822e 0xa7c25a80a282cf 0x3454314821704df 0x231443b85c510ee) (w 0xc9e11a82a6842f 0xbcc4628b950b5d 0x21dc10b85250a42 0x85c4628774842f))) (q (q (w 0x1ac2d8804110ee 0x85e58e80a280d7 0x130c3a38b0d0f7d 0x145e1a8838c881b) (w 0x214c68a80510e31 0x12d43344051810a 0x20943d345298cbe 0x130c15581d9017e)) (q (w 0x14ae0bd8521053e 0x3ac06d8bc910bd 0x1e4035852b028a 0x1e4261885902f6) (w 0x14b60de80a28a57 0x1c1c03582a3042d 0x8d42ff84b100d6 0x8d42f987a701b6)))))))) (q (q (q (q (q (q (q (w 0x1e9c06d82a30a56 0x36c3f985ec842f 0x14be290829f019e 0x512299c4f30145) (w 0x11cc11a817b0a5e 0xa8c26180790a56 0x13410b452f80d6 0x8c40bd81d7157e)) (q (w 0x1e429782010902 0x8d411d85e90bda 0x37c06788dd0986 0x1ac38482a301b6) (w 0x29943a541d78a42 0x33c46e81d70a56 0x75e03582a301be 0x235210bc02d0145))) (q (q (w 0x14a405143138626 0x6360c6867c8a57 0x1ae2297c4150905 0x150c0b3453797ea) (w 0x198c01485370696 0x28a2a3c64b0aa6 0x103c19f454d8e1a 0x129e2538b6c8aa3)) (q (w 0x181a0e8c15903a1 0x152253ca53094e 0x15662e86430402 0xcfa2aac94b0e91) (w 0x16822abc66516a2 0x17342accc8d151a 0x181c0a681510bd6 0x15866658a8c8ab7)))) (q (q (q (w 0x34842b1ca630145 0x150c2b085eb02ae 0x63c2a986410052 0x15ae14a82b3056a) (w 0x118c602894b0ee9 0x15d60ab85cd0adf 0x29d40de8b970ac5 0xd2c2a185eb0f86)) (q (w 0xa542a986410052 0x14c28f856a8ac7 0xa5415a85630aea 0x156e1a585530ab6) (w 0x30145d28ba10765 0x54c2e686070767 0x156c321815b03a2 0x139c325455b886e))) (q (q (w 0xd24260862a8ac7 0x27a21a4c13b080e 0xf442a84407883e 0x17322a8c84d0c9a) (w 0x5442f5864313ba 0x19342a8814d02a6 0xcfa2a8c607109a 0xd54198456b882a)) (q (w 0xf4457a833e8aeb 0x15da2bec6070aef 0x1cba2bbc64d029a 0x17ac2e6894b14d6) (w 0x181c2be814d02a2 0x1e3451b86528afb 0x2314033864b06a2 0x15fe5358143089a))))) (q (q (q (q (w 0x15fc07084c90289 0x15462a8857d0c9a 0xf9c2bec1bd03f1 0x15dc2a886410b0e) (w 0xfbc2be45778c0e 0x154432085770bd6 0x161c2b145518b0e 0x15462a8811106ee)) (q (w 0x28a2b1c29d0b99 0x1e4c2bbc58706ee 0xb2419289248afb 0x10c04a8062864b) (w 0x4c4099813f0372 0x251440a864680c7 0x18c0838a35038e 0xee400a80cf01a2))) (q (q (w 0x6f40888387076e 0xe6c1f883df0756 0xf4430f864f058e 0x11342be864b0bd6) (w 0x38418540158aa2 0x192c51a8875019e 0x5419283d10aa2 0x15f42a88883089a)) (q (w 0x5627985510846 0x15c42b985950b81 0x130c0f2827e80c7 0xec417d409582fe) (w 0xf1c057876281a3 0x106c17a830107da 0x36c0b081c10eba 0x181c0a6864c815f)))) (q (q (q (w 0x442098c96b0eba 0x26c4db8a351336 0x26e207835102c2 0x191c16d84c11175) (w 0x26c2b78713085e 0x87c32c85a50ca2 0x31cc5cd86551866 0xa5439e82b512fa)) (q (w 0x190c2e68607118e 0xddc0ac8157029a 0x31cc051409b8262 0x161c42687130326) (w 0x190c2e68b2506f2 0x108c303814b0292 0x17ac098809b0c9a 0x42401a409b86ee))) (q (q (w 0x19343c3864b18e6 0x19042ac85cd02a2 0xd604d840f0326 0x54c0a785630c99) (w 0x4c401a86428263 0x158446340358136 0x193404d815b0c86 0x6e601a86070846)) (q (w 0x23043fe80c10ee9 0x71c6028ba0838f 0x4943fe41c792d6 0x25ac0e38a2f01b2) (w 0x28bc0378128824b 0x27c02c8ba080df 0x1b41fa4059827e 0x5840378a3500b2)))))) (q (q (q (q (q (w 0x17344b58033024a 0x26c01a86070372 0x4c42ac8642806b 0x110a02cc3b30c0e) (w 0x208c19c80910aa2 0xd4303814d0c9a 0x12a2037c0590bd6 0x87c2b981390656)) (q (w 0xad44be8b9b0442 0x26e14a8c8d118e 0x24441180150885 0x190c0ac864d0382) (w 0x1642f580350136 0x3e429f405980de 0xa9437485350442 0xd2a037c2950896))) (q (q (w 0x2a34253875f05f6 0x46c2f587c314ea 0xb1c161818f052a 0x55c037864c8123) (w 0x1642e680350122 0x1be14a82b5118e 0x220c22587690549 0x156c3af4091852a)) (q (w 0x19340ab85eb151a 0x231c15a806f0122 0x1642e68035052a 0x1954639812280df) (w 0x1e1c107828b0f26 0x55432685eb0382 0xddc037864302b6 0x294a037c0590b9a)))) (q (q (q (w 0x31d41a5875f19b2 0x1934321844b0aa2 0x5240a8814f0bd6 0x1642e6806f0c0e) (w 0x3ec0524035806a 0xec04c870080b3 0x924227812d0602 0x93a037c7a107f6)) (q (w 0xcb410b4091843a 0x2b2204dc28b18e6 0x161c225409f8b0e 0xdb41a0409f813e) (w 0x12e26083c50096 0x1ea41f2835f0dcd 0x1c540de8a330096 0x12e04f809b0e26))) (q (q (w 0x192c3fb83511061 0x1632025c5870096 0x38401181110f6a 0x2b8452880cf146a) (w 0x12c03381450286 0x280c3ba404b87a2 0x12e02581c08137 0x216c0b083230739)) (q (w 0x12e0e0804b083a 0x12e02580150381 0x288404fcac90895 0x2d441c640f9883a) (w 0x105408140fb8cca 0xdec4d841039a1e 0xcb4298800a8237 0x496255873909b6))))) (q (q (q (q (w 0x28c687857b0a51 0x6401d81f30416 0x13cc0888101020a 0x5cc0bb824f053e) (w 0x1df40d58a648033 0x308a00cc1110032 0x7844c1403b8aa6 0xa6431741298946)) (q (w 0x4a42ca840b082e 0x128c00c8129858a 0x6610187d105b2 0x2a22094c4a30251) (w 0x2db4172837503e6 0x5cc0bb82fb0592 0x1872098c7d10946 0xb9209fc6830aca))) (q (q (w 0x16fc5b6818f94ae 0x4a409883af0762 0x80c3e884a30032 0x6e62df8a568033) (w 0x6e420789b70b79 0x7cc1058a8906a2 0x5cc5b682e5027e 0x80c3e881110946)) (q (w 0x80c094801909fe 0x105c24685728033 0x2db414c830305fa 0x4a60bb83970946) (w 0x123427081b3082d 0xe9c20382c90606 0xffa0e3c4a302c2 0x6e417241e590ce)))) (q (q (q (w 0x17240e741b98fa2 0xdac1be88a51a1a 0x28c0f282c70372 0x16540d984db0b16) (w 0x4a40e387910ae6 0x128c0bb8019072e 0x1f4414f84f305b2 0x5dc144847a8033)) (q (w 0x6625180190373 0x2ea20e3c5690d05 0x6600c81cf8696 0xb820f2c41f0591) (w 0xcc54442178296 0x6cc0b981991432 0xf740a586788067 0x6660e1858519a6))) (q (q (w 0x1bc408083a512d1 0x4fc0cc898501b6 0x128c172803306ea 0x5dc149824f0532) (w 0x1442080c0f102e6 0x3c400c41998fa2 0x15c425e8010843b 0x111210fc34b066e)) (q (w 0x93e212896b1302 0x93c2b980d10271 0x7cc0da82e50252 0x87c20b859502ee) (w 0x6fc02d40d18946 0x5dc4b480df02de 0xba4291805b82e6 0xe5c1d182d1093e))))))) (q (q (q (q (q (q (w 0xf220dfc1770ae6 0xe8417282e900b6 0x4c40df842509a2 0x12644c1845b063a) (w 0x87c20b859501a2 0x8743e8805b8946 0x16a00cc0190202 0x24140b7405b81e2)) (q (w 0x643a8880c81a3 0x131c09941318fa2 0xb94060810b026e 0x6440682330262) (w 0x15ec1a541318fa2 0x128c2b9838509fe 0x25bc1aa89b68267 0x4cc207896b030e))) (q (q (w 0x71c4e6828b08a6 0x16c08882d305ca 0x2e9400c87d10f02 0x1f44406813101a2) (w 0x10cc0b7405b8032 0x203402d80d901aa 0x203416087d10032 0x272202dc0190fa2)) (q (w 0xb9411b803318aa 0x128c160813f0f02 0x64149880d0532 0x6602d81010222) (w 0x196c30481530cc9 0xa64527818e8067 0x1cd202dc019035a 0x6402d80d184da)))) (q (q (q (w 0x11dc279851080b7 0x7cc105888f0e72 0x64527805b05ca 0x46a080c4a305b2) (w 0x25ac0ae411b8916 0x5ba08dc4a30236 0x29f409a810d15f6 0x18405588168263)) (q (w 0x142c2ca8131036a 0x46c2518573070a 0x140422c811080c3 0x122c23b888f09c2) (w 0x25a408840ab89fe 0x13fc2758383070e 0x25ac4d3848b0a72 0x173c1008061084e))) (q (q (w 0x13cc0ad81590386 0x273414584a308ee 0x40416c805b0236 0x2aa099c019149e) (w 0x269c245853903c2 0x70c055c42712d6 0x4cc32d820106e6 0xb64080811b0516)) (q (w 0x128c02d8477149e 0x6d444741358032 0x15cc27f80550262 0xdcc32d81c3026a) (w 0xa2c25184770266 0x293c02d81010236 0x2ac03040558032 0x19e433280b70402))))) (q (q (q (q (w 0x40408d828b00aa 0x16c23b8a4f05b2 0x6406880190946 0x219c0318b168033) (w 0x128c21185730a16 0x78445440558532 0x15cc2ca850b0a62 0x1164189405b8946)) (q (w 0x19a43b6866280c3 0x18408885010402 0x1372030c351065a 0x2c4da806103c2) (w 0x13fc285859500b6 0xb6401d8573070a 0x16e14c84a308ee 0x128c23b84f30a11))) (q (q (w 0x26d4005832d0532 0x293c14f84a305b2 0x44419f827a80c3 0x1841e889a3134e) (w 0x15402d840f084e 0xa6400c84a308ee 0x25da02dc12900ab 0x165418e896b1302)) (q (w 0x128c02a8299082e 0x343411b8a6480c3 0x18e06789010a22 0x19a432f8a5b1251) (w 0xa7c031865b08a6 0x343c05140639202 0x13cc1e4890100c6 0x19846244063853e)))) (q (q (q (w 0x114c2f6820f0cca 0x6e416c84470af6 0x15cc02a84ff0fa2 0xed4251829900c2) (w 0x70435386b48157 0xb640558677046e 0x15cc27f805b0fa2 0x2ae251829900c2)) (q (w 0x4441e282cb00c5 0x6e400c82d90156 0x16c20b87d10b2a 0x1540bb82fb0746) (w 0x128c14c80610ae6 0x240413180a280c7 0x1afc33782eb053e 0x13fc17d83a300c6))) (q (q (w 0xb640bb80610ae6 0x1f4425181b909e6 0x2cbc02d80550532 0x8dc353405b80aa) (w 0x1043718c530222 0x15602a8b2e80c3 0x15602a805b09f1 0xe342e185070c39)) (q (w 0x19f4220866880b7 0x21427d40638c2e 0xa7c0a180a3096a 0x1e5c58740ab8a86) (w 0x41c130819d03c2 0xa7c16c82a70156 0x1f442a980630a86 0xd2c100801900aa)))))) (q (q (q (q (q (w 0xfa055c7d10476 0x78421984db02f2 0xa7c16c84a30156 0xfe3e885950a86) (w 0x150c14f82d90a55 0x2ae2a9803f0fa2 0x2ef2068c47d06c9 0x19bc055863f16a2)) (q (w 0x154c02a8019007e 0x13741a880fa807f 0x6425182c103c2 0xfc2a9859500aa) (w 0x12d427d82a68157 0x19e207dc29f0a22 0x19dc30582c1091e 0x1afc01586c88203))) (q (q (w 0x3ec11b8b770582 0x15400c82d90202 0x2ac01f85430fa2 0x5e40d2878a8057) (w 0x137426d83510056 0xae2ca84a303c2 0x6401587ff00c5 0xae2a987d100aa)) (q (w 0x19a401fc1090751 0x15435c86170cfa 0x18e1a585530fa2 0x2c29881610ae5) (w 0x1f4416c874504de 0x1374031802b0a86 0x7842ca84a309b6 0x12fc0d1801e8057)))) (q (q (q (w 0xb640cc401f82e6 0xa9c32d406389e6 0x78400f8ccc8157 0x271c005401f80c6) (w 0x784548812509ba 0x18e25584a3096e 0x281430a83a90cf5 0xac3e8805500c6)) (q (w 0x13cc1504063803e 0x105a00fc063003e 0x682031c4a3136a 0x1d743c040fb8eba) (w 0xa7c207838d01f6 0x25e04b867681f7 0x1e4427f8367046e 0xd4423e808701f6))) (q (q (w 0x1fa412d84db1306 0x9dc5f181b30b16 0x128c12b820100c6 0x12ec01580550032) (w 0x1f4427982d9003e 0x21e22980aa80c7 0x1afa055c2870d69 0x18c04341018212)) (q (w 0xe40dc841704ee 0x1f4414f802b003e 0xd9a00fc4a30032 0x40430e4039846e) (w 0xcfc1e8850280c7 0x145c26e4101960a 0x6ec207834d0202 0x141c1c641018946))))) (q (q (q (q (w 0xe3208dc3510c3a 0xb6408d803918aa 0x11f43e880550032 0x12ec26e835109b6) (w 0x19e208dc4a3165e 0x11f408d86c90072 0x128c59784bb09b6 0x162a08dc7d105b2)) (q (w 0x4962518477097e 0x4940b084570a05 0x46c44781bb069a 0x95c00f802b0946) (w 0x184636411b83c2 0xa9a030c29f0146 0x12ac030412588a6 0x23f2030c7d105b2))) (q (q (w 0x974337803903c2 0x18401582d90946 0x97432d40398236 0x46c01587d10072) (w 0x6cc08086648073 0x46c01c84770512 0x7c01580190946 0x6cc14481008073)) (q (w 0xa2432d8665024a 0x2a241a880fa80c3 0x18bc0d9828902e6 0x26e425183cb00aa) (w 0xac00f803909fe 0x184a07dc0190fa2 0x103c03086b5011a 0x4044dc84a30796)))) (q (q (q (w 0x26e414481b301f6 0x15400c803909fe 0x7c01587d1053e 0x18627781ba8073) (w 0xa7c16c82dd0145 0x1d72046c7d10072 0x1c1c046406580ca 0x219c12b803900ca)) (q (w 0x7c01c84a30876 0x2a2418184e080cb 0x15c40d98867162e 0x10ec015817300ca) (w 0x7c01c80610946 0x18401d808680cb 0xb741b781b68077 0x19401d875d106e))) (q (q (w 0x219c16c8019053e 0x7c01c84a30876 0x1ca440640878fa2 0x219c0438683054e) (w 0x184251843b0eba 0x7c01c80650076 0x6600c87d1053e 0x219c3ae8837165d)) (q (w 0xac2b8856d075a 0x128c00c827708ee 0x7845444039803e 0xe431784290642) (w 0x15c42b68477075a 0xac00f801904ee 0x660b984a300aa 0x7e01481930ccd))))))))) (q (q (q (q (q (q (q (q (w 0x185430780eb0b5d 0x19ec31f86c102a6 0x56469285fa8057 0xa8c015863f0d82) (w 0xe62508c768057 0xc4426f821117a1 0x194400c833106a2 0x12ac01c885b0d82)) (q (w 0x2c1e887390056 0x194201dc6cf096a 0x1c34527867b046a 0x1ce4015858f0556) (w 0x293c33d803b03b2 0xa5c177402b8e1a 0x128435b8a470c2a 0xfec1fe89a70d82))) (q (q (w 0x2f44286802b0bf6 0xf4401d81e703c2 0x1c34527800b0cf6 0x412015c6cf096a) (w 0x17da017c1df005e 0x17fc12c8a1f09ce 0x70c14a82b503d6 0x299465f86648077)) (q (w 0xa545f382b30466 0x5c01a80d30326 0x15621180170076 0x29942a080e71401) (w 0x1df401a80170356 0x108c02a80170076 0x252c3a3403b8516 0x19e41b98463180a)))) (q (q (q (w 0x15601d84230386 0x1d22030c29517cd 0x2aac0a280658fda 0x20cc4b18064810f) (w 0xc7c2138423010e 0xec030842508c6 0x10c31e809280c3 0x231c030810d15c2)) (q (w 0x18614a803b08c6 0x1552032c0df1531 0x564046c0eb08c6 0x1840e18055016e) (w 0x178a01dc4230076 0x2f433c405582b2 0x63202ac1c300aa 0x1dc1fb40619256))) (q (q (w 0x1ea424a80610ce6 0xde439d885b05ee 0x1d7433b81490ba2 0x107c20d860b0bde) (w 0x2b32030c03b00aa 0x2f60768075158a 0x1cec03a811f1599 0x171c02a8339060a)) (q (w 0x106c20f80610eba 0x2f2030c03b00aa 0xce439d83050f52 0x107c20d803b0eba) (w 0x18440a485f6817b 0x283c2e740e78bb2 0x3ee0a480170326 0x3ec080c4591739))))) (q (q (q (q (w 0x107c030840f0eba 0x40207dc03b01ce 0x14ea080c75d083e 0xacc30e8567090e) (w 0xb7453282330472 0x34c304802902ce 0x1d7408080170326 0x184279803501f6)) (q (w 0x17b207dc03b017a 0x5c0c983870e4e 0x39c07d80c90bce 0x18401d840f017a) (w 0x39e06f80ec817b 0x3ee04e8195056d 0x1141848c8b03ea 0x39c2dd806d0286))) (q (q (w 0x39e0a68c8d1296 0x39c00b8cb10e6d 0xec01a814d0c22 0x283c35a40e780c2) (w 0x103c00b81930cca 0x39c30980610203 0x347a082c03b017a 0x19445e8141020e)) (q (w 0x11fc15b411b8d6a 0x1b40a1804d03d2 0x39c082894b0236 0x39e03080bd081e) (w 0x64c2f68a0f0bed 0x39c2f38183002e 0x18401d80bd081e 0x17e40a4861280c3)))) (q (q (q (w 0x2f40308bc50bb6 0x404309403b8076 0x91411f863280c3 0x2efc3ed8b5a817b) (w 0xacc15b8293051e 0x18406d8141017a 0x1fa421e40618076 0x1f6c07e81610692)) (q (w 0xe4205ec3d1020e 0x3545e0807b0b3a 0xf4405e81410286 0xc40c881f7025a) (w 0xa4c141828f1786 0x103c15982b704ee 0xb9403080350076 0x8fc3bd8bc28063))) (q (q (w 0xb940308031048a 0x12b454540318076 0x7ac5798c470146 0x1f8c63a877b19b2) (w 0xc4279806f006a 0xe2458340618076 0x29bc13b8af71802 0x31d43bd8061056a)) (q (w 0x24fc01d84f3006a 0x1182030c03b0ef6 0x3340b6406f822e 0x2f620d81e50e52) (w 0x2c2c5e6814f1801 0x1e6c03780bc81cf 0x39c018803b0aa6 0x84273406f80c2)))))) (q (q (q (q (q (w 0x502010c5950a8e 0x345a05ec0d510fe 0x188c00b82fb0042 0x1bc3a980af0496) (w 0x1ca45c38037132a 0xec07381e507f2 0x8603080310836 0xde0ba809116a9)) (q (w 0xdc5b7822316a9 0x89c5b7403782ea 0xda037c1750442 0x3fc06c806f170e) (w 0x7941fc87290602 0xc4010841b00c2 0x2fe427340378076 0x1d6c5c380370a8e))) (q (q (w 0xd414f80af002e 0x3fc06c806f049a 0xfe439482ff0602 0x8420d806103ca) (w 0x5ba010c03b0062 0x33201bc177017a 0x69423f406f800a 0xdc3f5811300f2)) (q (w 0x1ca4180899500de 0x840bb81e507f2 0xc420d803b00c2 0xc61478bbe8043) (w 0x147c0de89a30221 0x1861c382d4806f 0xde27980370aed 0x21dc07584630ee9)))) (q (q (q (w 0x292c04d406f8aa2 0x100419880eb15f6 0x154401a83d100de 0xb1c16180150c9a) (w 0x26443a44015806e 0x1d3a01bc07900fe 0x103c249406f81a6 0x26e25886548123)) (q (w 0x3c3a4815b0e8d 0x19ac2158618815f 0x23a41108544817b 0x3360f381e11872) (w 0xb9a073c0dd0241 0x12b405140fd8986 0x4063078d1481ff 0x25a2082c4b30145))) (q (q (w 0xf540c4411387d2 0xfac3dd411b846e 0x1f4c425844e823f 0xcb4016854c824b) (w 0x4b616383948253 0x4c605a8ac5062e 0x10449a89170251 0xf0c222834b0262)) (q (w 0x16ba094c131077e 0x4ce4fb87750a4a 0x4cc03dc07b13d5 0xefc07080b50252) (w 0x1ec18b41298262 0x4a609482c700f7 0x4a406d812d00f5 0xef4088407b816a))))) (q (q (q (q (w 0xe0c06782cb0786 0x4a427887108253 0xf0c0888b2b06fe 0x1ec3128921016a) (w 0xf041f186fc80f7 0x4a618f8010816b 0x4b625f8ccb1501 0x21ac15b87b11501)) (q (w 0x4ce25f87cf0263 0x115209ac86b0c65 0x1ec409a413785b2 0x7ac15b81eb097e) (w 0x1d458d81b0826b 0x1a6436184ad00ce 0xadc4848632827f 0x1a6c166414f90d6))) (q (q (w 0x51406780b114ca 0x576332864d0e3a 0x2a940bd8957045d 0x78c0ee8bbf02ba) (w 0x19343328029029e 0x1b14042813e829f 0x4d60c98135029e 0x1b8c204819b0145)) (q (w 0x4fc22a8664827f 0x4d439884090dc6 0x4fe2618336826b 0x4d43268521111a) (w 0xacc0f18030826b 0x4d41198881056e 0x53e1148332826b 0x5761e8840f09e1)))) (q (q (q (w 0x1e7a0b7c54b0d11 0x1dcc34541798976 0x224527836b0d26 0x7ac15e82b9010a) (w 0x1ec654408985b2 0x37c02841879202 0x22434380518a0a 0xcd2044c1eb04ce)) (q (w 0x62624d819d14ba 0x7ac0448685096a 0xaec15c81790776 0x622044c4bb057e) (w 0xafc15d82b90776 0xae40c44179896a 0x62625a82bf0576 0x127440c89030d25))) (q (q (w 0xcbc18383510116 0x19c415d82b9066a 0x7b42e984b50112 0x12ec0b7818903b2) (w 0x268c0c3408b8d0a 0x1a4c34389df0313 0x255a0c6c51b0a4e 0x634434808b010a)) (q (w 0x11742f8418d8116 0x7b406d836b016e 0x144282843503b2 0x63434382e31086) (w 0x14604580890ce2 0x7ac66c8a750259 0x146028868e8113 0x1a3c0f582ed02f1))))))) (q (q (q (q (q (q (w 0x5bc082408b897e 0x1a34292808b053e 0x1a045c68f00a2 0x134c00c808302fa) (w 0x9d42798207062a 0x22c342807d097e 0x12cc29280a300a2 0xb4028868d0d1e)) (q (w 0xeec05140078116 0x1494045802d000e 0x144346868f0966 0xb60b7868e800f) (w 0x1972028c54f0145 0x1a3a041c0290336 0x1c348802d01fe 0x1f8434640078106))) (q (q (w 0x752003c0070a4a 0x67c224402d83ce 0x1e00386448107 0xb6261817f0059) (w 0x1ea2045c30d0ce9 0x105454940b79132 0x2bca07fc33f0662 0x1f4443582b70552)) (q (w 0x2bca082c19b03d6 0xadc147812d83c6 0x7340b7c8810566 0x2dc440041798336) (w 0x4b60ee812c82fb 0x4b4102877b15e5 0x188c129418d8326 0x7a0b9c1731102)))) (q (q (q (w 0x2dc406980e900ae 0x5cc5798a6f0bda 0x1904088812d031a 0x15e01481790326) (w 0x7142c4412d90d6 0x130c18e80a90b06 0x34c074801f025a 0x2dc408886410bda)) (q (w 0x41401481790326 0x5ba054c19302de 0x9040b740e98c46 0x64c02b80e90152) (w 0x7340be811080af 0x3a42f6864102de 0xd2c5ca801f0052 0x2bca00fc19b00ae))) (q (q (w 0x5bc00f8241048e 0x7e3fd819b0ef6 0x15e39c80298146 0x342051c01f0459) (w 0x7a433f40a987a2 0x3a61a8839081a3 0xa2082c3d90d5d 0x7c193412d8e1a)) (q (w 0x5ce00f83d882df 0x5e6122823f188d 0x2e45fc81130209 0x1e640028cf31942) (w 0x4163ad801f0caa 0x7c65085270a25 0xf3c165874282fb 0x1abc35080b90d76))))) (q (q (q (q (w 0x3540a2806702fa 0x19543cc800519e6 0x41630781050d8a 0xcfa0bec60f17f1) (w 0x11020c6c6ff192e 0x157c0c6418f846a 0x14435d41918d8a 0x5f432a84cd003e)) (q (w 0x144462866a80a3 0xc542658190832b 0x1abc2af82651402 0x1aec0048005032a) (w 0x646028866b020a 0x9c413b816f0ca9 0x45408285ff0aa6 0x19fa0cac0510cd6))) (q (q (w 0x19ac08a81950bca 0x14cc18a419580a2 0x5f40048005032a 0x65600f80510cd6) (w 0x6540a581930cfd 0x14433581050bfe 0x149c32a414b8c32 0x14433588c50d5e)) (q (w 0x1a40a786a0832b 0x1b7c227844b06a2 0x280441d83d107a6 0x1aec3668639014e) (w 0x19c06781050bfe 0x2b9406f86af14a2 0x14433581910296 0x348a034c19502fa)))) (q (q (q (w 0x9dc33f816f0fce 0x1a4179846911f6 0x52c57280b30caa 0x1443358115032a) (w 0x104a028c1050bfe 0x109c3a040698696 0x2ce00f82aa814f 0x10ba082c01f0461)) (q (w 0x7c236414b803e 0x60038000829f 0xab20b7c00706b1 0x7c091417d803e) (w 0x1e003829a8247 0x46a0c8c01f0a59 0x7c271411b803e 0x66600f8532832b))) (q (q (w 0x63200fc01f02cd 0x2fe401441678dd6 0x66e21b81d0831b 0x2caa0cfc34b08f1) (w 0x12cc0ca41298252 0x68628c846e832b 0x8520d1c5270209 0x146408d417782ee)) (q (w 0x20e26080828237 0x24a0d2c4c10635 0x317409640938012 0x1c1c01441ab976a) (w 0xd3c27280a28363 0x76405940a3846e 0x17740ab85fa8167 0xa54527835a836f)))))) (q (q (q (q (q (w 0x6ee106800e8373 0x6fe03a80850ba9 0x1e0c0e2cacf1a29 0x71e0df85d50c1e) (w 0x7ac3e7886b1799 0x12c40db85e102fe 0x24bc5e281c7096e 0x6de0ab80e5086e)) (q (w 0x346c03882550285 0x12ac0e9832d10d6 0x564686407180ea 0x266436841c7865a) (w 0x1bca0bfc18b02fe 0x71c0bf8a810f9e 0x6dc0ac84ab00e2 0x342038c4b1096e))) (q (q (w 0x1c430b40d183da 0x53425a84b101a2 0x3452038c1b702b2 0x175c0bfc8bd0046) (w 0x3943058c950c1e 0x5fa0e3c159029a 0x25f20bfc60f0f06 0x1b9404e813d024e)) (q (w 0x1d40c0801b0046 0x94a00dc17f03d2 0xadc435818b12ca 0x12ac0f4801b035e) (w 0x1034680401b80ea 0x19cc3078783137a 0x6dc03881c70036 0x2a9a00dc15901ca)))) (q (q (q (w 0x7540f480d1095a 0x2a92038c4ab00ea 0x6fc2ea8731021e 0x1c45e281570956) (w 0x39421b81590036 0x27425a85de813b 0x39421b801b00e2 0x342a00dc15902ae)) (q (w 0x51468a810f0046 0x1e0c042860f0e62 0x1f3c4358a8480e3 0x17ec2ff802d03d6) (w 0xb62f984b70962 0xb6016808917f1 0x27631484b10b6d 0x22403c807f17fe))) (q (q (w 0x6c038802d108e 0xa441468bcc805b 0x12d40df84f480e3 0x1832068c4ab0bbe) (w 0x54430b84b50e32 0x7c415a81ad01a2 0x2f141c9823f1786 0x177a068c649005a)) (q (w 0x39606885e1095a 0x54409ec7cd0c31 0xb601680d101ca 0x3463c18d250201) (w 0x3ac57d8bff001d 0xb400d81c305ca 0x2bec3ce40e5886e 0x56617280eb0203))))) (q (q (q (q (w 0x36406a80eb0e8d 0xb94072815b02b2 0x6c21b802d0386 0x1d2c67c845481cb) (w 0x143c4d188e882b3 0x143c4d18c3882ff 0x62c110817e8317 0x181440d826082ff)) (q (w 0x6be00d80288317 0x153c3d782830c11 0x5f40088611033e 0xd40a6801b0c3a) (w 0x157409482b0836f 0x14fc34d84fd067a 0x118c463873d052a 0x6c0cc834b036e))) (q (q (w 0x16ea094c0350fc6 0x252c45e80df0bae 0x6de094814d178a 0x118c4de894b02b1) (w 0x1fb440a41598f06 0x1e0c0ac81bf801e 0x1f8c0ab801b08c6 0x4a609481b7006a)) (q (w 0x37c34d801f00d1 0x95c38388bd00f6 0x118c3c181be80d3 0x1d34304407b978a) (w 0x252c034814319e2 0x6c01a807b00ee 0x1a6094814d02ae 0x182463c85791915)))) (q (q (q (w 0x43c1404077991e 0x118c48f8aa9160e 0x323c0a680771866 0x14840cc40778252) (w 0x30cc290843e80f7 0x323c01a891f035e 0x4a403b82570e0e 0x95c38381ae82b3)) (q (w 0x19c31a407780ee 0x32e206fc0df028a 0x50c022819983d2 0xc3c06f85bb00da) (w 0x1dc16c86190c2e 0x323c0ac8c950c22 0x4a40a680351296 0x2b843f6407780d2))) (q (q (w 0x4ec1e440df828a 0x5dc64d836d07c2 0x1c45e682b5036a 0x812038c4631866) (w 0x1c600880710372 0x6ec02382950125 0x118c61980710992 0x1dc5e2806901be)) (q (w 0x2f12034c1570252 0xd2038c4370306 0x1c416f802d00f6 0x11c049402d80d2) (w 0x232c54281bb0522 0xb7c06f846310a2 0x1de03480711866 0x1ee3c180810375)))))))) (q (q (q (q (q (q (w 0x5041598127014d 0x1f1c0dd87ed1566 0xf844d180cb123a 0xb40088c3300ee) (w 0xb7c23180df00f6 0x14fa03bc06900e2 0x206463834b0aba 0xb403d801100ee)) (q (w 0x1c423182df01be 0x3242fc402d80d2 0x1d2403f808680d3 0xb40468463021a) (w 0x504075806480e3 0x662038c02d00e2 0x184c0a485db02ea 0xaca03bc02d00d2))) (q (q (w 0x1dc64682b517b2 0x1b40a180451296 0x1c430981490bb6 0xc203bc02d00d2) (w 0x32e2018c1f503de 0x11403b803101f6 0x176c4a5806d0286 0x1a403886130292)) (q (w 0x1940764031805a 0x184c0a485db0062 0xb6016806900e2 0xc619c884d016d) (w 0x2492032c7e30051 0x1242034c3df099e 0x8ac4ed81f70eaa 0x215c1b183e507ce)))) (q (q (q (w 0x1c61b5872b097a 0xb4225803b0021 0x21454f87308077 0xec0c3884300ef) (w 0x1fe4016403b80d6 0x1ac383818c80f7 0x1d6401a83e70fc6 0xec3d4807b06e2)) (q (w 0x1164008402d805a 0xbcc34d403b9486 0xcec06b81cb0b2e 0x13541a08187024a) (w 0xfa4227844b0022 0x119405a818680f7 0x3c1c083ce810f 0x36c3968d25068a))) (q (q (w 0x54421385ba8127 0xf3c4bf83810e92 0x11c69283450126 0x1ec19b872f0e5a) (w 0x24e008802d01b6 0x4d40e489711785 0x24c3af819f19b2 0x1cb41a5833700f6)) (q (w 0x9145ad407b805a 0x36056800d14de 0x135c3b38a370b89 0x22457b824902f2) (w 0x33645e68067118e 0x2143148c750ef6 0x1dec57d800d0232 0x11c06d807b00d6))))) (q (q (q (q (w 0xb463a872f0e5a 0x3601680db01da 0x182a016c11f0051 0x19e2e385d10292) (w 0x15406d80ed05c9 0x226046807b801a 0x3406d819b13e5 0x1ec602808901da)) (q (w 0x21dc23180ae8113 0x24bc06d8cbb001a 0x1ee03d8089001a 0x1ea404f803b0895) (w 0x44c38d876e8077 0x19c064408981b6 0x3401d8089011b 0x1a201dc7a90896))) (q (q (w 0x1761f4810d00ba 0x30c02e8d270e8d 0x1084231845107d2 0x30a02ec877001a) (w 0x19e00683e900ce 0x113a034c00d0119 0x1745ce406780ce 0x26443f405d80ce)) (q (w 0x29241f4872f0e5a 0x5c40b68155028e 0x21dc0068747001e 0x215c13e400d88c6) (w 0x108401d400f8e5e 0x1e0c5708043001e 0x3602e800d021a 0x11c08c80b90225)))) (q (q (q (w 0x1a406d872d0282 0x272006c07b001a 0x1ea007c16514ae 0x22e2006c00d0062) (w 0x1ac006403b820e 0x23140b284a4801b 0x10e6028ae501c2 0x13da02ec94b1a29)) (q (w 0x1484008817102da 0xa40b487750fc6 0x301467c805d001e 0x3e021894b08c6) (w 0x1014021c1930e0d 0x50406a8d3480bb 0x43408585c480cf 0x185c033cba500ce))) (q (q (w 0x19f455389d502a6 0x746984069886e 0x1a7c0a586d6803b 0x2a2a03dc369130a) (w 0x1a4146829114e2 0x17c53a8a8a8113 0x17e03480890dda 0x7645e801d01e9)) (q (w 0xbe64e802f1899 0x58400e814b0d3d 0x1b5c0978139005e 0xabc54581fb018a) (w 0x34077805d193a 0x17c03480890dda 0xbe0b08058803b 0x28402480470b89)))))) (q (q (q (q (q (w 0x4e4207802f01d2 0x1b6c1ea805f025e 0x7bc00680170492 0x1bb400e823f1516) (w 0x292017c0690112 0xbc06380f700f6 0x7411f8a8b03de 0x1bb400680ef00ba)) (q (w 0x7602f80690112 0x17c00e80c10e05 0x3bc014401d8112 0x17f4006805d0036) (w 0x394014401b803a 0x3bc02e801b003b 0x175c34f401b801a 0x3bc02e86d70296))) (q (q (w 0x1a40a885df001a 0x114079801b0c2e 0x1a40368143028a 0x5342fe81510bbe) (w 0x3b2017c01b0c2e 0x2e9401785c501aa 0x5442ef814d0bfa 0x46200dc01b0c2e)) (q (w 0x3b416b80bf01aa 0xbe25587e703d2 0x1ae420a801b0719 0x1264ee8706808b) (w 0x2e943cd870f0b89 0xbc024802880b3 0x19a432984cd00ce 0x64545402f80b2)))) (q (q (q (w 0x1b5c1c9865318ea 0x177c00d833106ba 0x15d434f4049805e 0x21441128a8a80b3) (w 0x1da02ec2b30a7a 0x171202fc7391a4a 0x262c023c0470172 0x1cb406d89690e5e)) (q (w 0xacc0d9805c80cf 0x1b6c02ec2491352 0xf4403386ad07aa 0x12612b804900be) (w 0x25a439788cb008d 0x1b6c1ea86ad0e5a 0xa2023c3d100ba 0x12612b87070092))) (q (q (w 0x50408780450c2d 0xd5406c80490cd2 0xbc2ef8d250d3e 0x17143c2805880bb) (w 0x19a4023805d0f36 0xbc2ef801b0092 0x21b41f78066805f 0xbe0178d3901de)) (q (w 0xcfa023c0430051 0x65c17c40498206 0x293c26f87b908be 0x5bc36b84b903d6) (w 0xa545f385df06ba 0x131435c86cb0822 0x6c19f83510d3e 0x16600d8331008e))))) (q (q (q (w 0x6c02c856b0c2d 0x12402340598d72 0x4cc00d8059065a 0x1b5c25f81eb0f3e) (w 0x6e00d80590716 0x10e431087791515 0xd4c0228617052a 0x318436b86db0d3e)) (q (w 0xf4401785fd07ba 0x61c09640458036 0x2e041ee8c61008a 0x17f421b801b07a2) (w 0x19a200dc043005e 0x34e42618399099a 0x6e329801b0a42 0x3422017c2cb0341))) (w 0x11622f82dd107a 0x23c4ad0051 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312449737668461176812097617125410),(3,14315123814493904920648),(5,136905372663886),(6,1761313),(7,14429692049),(8,121510464962674),(9,807170154837630486127003123784),(10,14563565622),(11,14362001441),(12,16174653495),(13,12952879201),(14,648585424470286369),(15,67077927714871),(16,995381289220464673),(20,8188248174),(21,136904633606246),(22,1035930177064779831),(23,896282852139130905),(24,15101255825),(25,8265006138415385100321),(26,442401),(27,1008911879446323233),(28,1085498365973209264),(29,851265549442179127),(30,131954348826738),(31,4243161000257375363101),(32,1761403),(33,1581179),(34,1085491219750838375),(35,67078129066091),(37,15100780598),(40,16107331696),(41,14362820694),(42,1008911880117485601),(43,126457662619766),(45,74961665660066904733777952),(48,6612357719400096767539256075337800),(49,1116978477548396571),(50,136347630026807),(53,1761467),(55,4243147501553859354649),(56,1085491219684516033),(57,132507124900047),(62,126457730261131),(64,9150575958591368527986),(65,1040455223477928143),(67,8781690628811061928078),(69,7896134310631760723994),(71,589328979830607670111020073094),(72,74961555204812684240101408),(74,15503532177),(75,864776894657552411),(77,131948845064246),(81,299617157061888157440742449174),(84,1049458018310078520),(85,1008892084880891931),(89,97311141593120),(94,72542412068296291466829906),(95,130853696135307),(102,1121528813870317745),(104,13892821145),(110,1121528813870317737),(115,75264524646616315769389208),(117,1286283),(118,1228945),(120,16175079639),(124,136904298848413),(126,127008761307271),(127,8855364950236042887197),(128,7084256873568671973440),(130,531454995955236886),(136,1753174),(141,302093943761077187263253110816),(142,15503843442),(143,126456320417847),(144,9187523502581048737944),(145,67078129066063),(149,1121528813870391501),(150,131956831371382),(152,1071962826669949100),(154,15033966688),(155,1085434587788042295),(158,131951865225244),(159,1892466),(167,63229301448791),(174,136896848830553),(175,136354877866095),(177,91819019944070),(179,74962256262154478055981153),(181,1121530463808970936),(185,67077591982135),(188,8855306451825036828784),(190,67078330368055),(191,9187564043225575891120),(194,1204347),(195,127008090284239),(196,1121523315238363340),(197,4827565097516956511975959760879642),(198,131955220758646),(199,2398342472198974054425),(200,136347630067822),(201,1581243),(202,67077927690343),(208,544983388365709337),(209,391843407506751510),(210,8523364152535823220878),(211,544988886527582225),(212,102266125508746),(213,131956831895667),(216,12483215470),(222,16643973235),(224,15101264029),(226,932336941885669514),(231,1974386),(235,69823804979423092287217719),(237,1013428677844254834),(252,64878904459323),(254,131953878491194),(257,16175079640),(260,102262836715574),(263,132506251927705),(264,1121528814004461749),(265,1121520016770416754),(267,684614767687770141),(269,137453718905011),(277,8892402627797499715784),(285,136352327991353),(286,1071962826267304078),(296,5313171253318463701024),(303,5792975780659187466264),(305,136353267253359),(309,72543703606147162779549811),(313,846779544618713202),(314,1458299),(322,851247953900666912),(325,1532061),(334,15100747921),(364,16174211127),(368,10201554968),(370,1008911880117420065),(396,58034047669664598922551360),(398,1859699),(404,9187496483183851421810),(408,53332220182560),(411,1949810),(415,53332488683552),(419,8781645588966497951942),(421,2056306),(422,16712114290),(427,1126036812147949749),(429,1121528261228503154),(453,508960090113040416),(454,53332488618016),(455,436899196600541213),(463,4243233078744281899050),(468,4243043903368260198426),(476,531473140380483606),(513,123709488226508),(533,436899197137412125),(534,436896997308817433),(536,517963990832963654),(538,13960339654),(540,136903694753973),(544,292766415130460189),(555,1884387),(558,292764215570333721),(565,136904365719666),(570,8781663610511900139662),(577,544988887400505376),(578,9224389968030252286066),(580,10469990428),(583,436899197002973213),(587,74962256293718162583183475),(628,9224335906142623694962),(630,136904365981810),(631,1121528813467705458),(632,136903963377778),(633,1007731),(634,130854837133454),(642,127008023109782),(643,1117015860944019485),(650,4464630027628312977433),(660,113262180819002),(663,4464548965035184226333),(667,16107036762),(671,1116998822540845208),(674,9187564043223227007144),(675,16846291034),(680,119307481538614),(683,8264979100320383057952),(712,4464630027627574779929),(718,1080987069696835665),(723,98967590600871),(725,3187015),(727,1035908187906162790),(728,1261707),(730,1071983167567954090),(731,1080944184179867760),(737,544988887064903712),(738,80273610948714),(739,702645114417717281),(775,1695891),(788,927821796849270862),(799,16175079631),(816,9150593984536695742522),(845,106115355795602),(852,130857320439978),(853,15436791927),(881,15033393248),(890,3948067152569081397327),(892,1040450825364340943),(895,1080949679992873053),(899,1523835),(901,136354878636151),(906,16644882551),(917,132506252411087),(919,14429667481),(920,1695898),(923,4243161012903638130713),(924,15436726383),(927,127558852821161),(931,864771402066083904),(933,837749804301860922),(934,837755852756664378),(936,16174489745),(937,15101264079),(939,16711950543),(940,15101190349),(941,15101190297),(943,137453719003309),(946,10336018567),(955,896281202871910422),(957,1581229),(958,8265006138415116664865),(959,1117015867252219958),(964,842258351731556475),(971,752164363649351735),(978,102814740168794),(982,1071958977708130470),(985,13892796566),(992,4501523518525920698394),(1000,16174817453),(1009,16643973175),(1011,1261713),(1018,5755861585890302902331),(1028,116010960453811),(1065,1040449725315760270),(1069,136904298930380),(1077,12953493680),(1082,1228935),(1093,977398780709625990),(1095,1121528814205984944),(1113,963853891262038105),(1123,12953518237),(1137,136904701657257),(1138,9187550532427432263849),(1140,1121530463808970968),(1142,15101296721),(1162,1071971074416672966),(1175,1008911879848984609),(1184,13893157002),(1194,481935193277063238),(1214,132504104698001),(1223,132506252443860),(1229,127008090284167),(1230,1892539),(1232,1007670),(1233,136903762043084),(1234,1121523315976560841),(1235,136903761952921),(1248,1044962122311327951),(1249,508960090381475872),(1250,71939572746743123132670154),(1274,4243188036150669828125),(1277,1121523315305160857),(1279,9187577554575019221164),(1280,517963990832963606),(1288,16711950544),(1297,1121523315305357481),(1304,13825335350),(1306,86322065752118),(1308,136904298914000),(1312,1071962825327517838),(1319,16712081601),(1321,98967590600758),(1327,119311374639250),(1329,16107036726),(1330,517946396499173398),(1336,106114214731921),(1341,869298643206905910),(1347,481935743771074586),(1349,98967590600810),(1350,869296444452053046),(1357,98416425255046),(1362,1071958977036902542),(1374,927840490828922958),(1378,117657945956491),(1389,963872585308897422),(1392,10537255051),(1403,98967590600794),(1405,1253511),(1411,837768498281513018),(1427,1071983720074371111),(1429,121510397894802),(1435,1008891537675518010),(1437,9150287705671201398812),(1438,1116976276981891161),(1446,113812742193290),(1447,1071959526792716430),(1451,1121526065158389941),(1452,436884901674221593),(1472,1008923974476578905),(1482,2048231),(1484,1080977166776803382),(1487,4169401059855294529565),(1490,10268844167),(1492,2048241),(1498,12483256435),(1500,702640713217318928),(1508,517946396499173414),(1513,549472143847866394),(1532,16107815023),(1535,10537345171),(1547,13892763675),(1552,13825433678),(1564,1121528813870317752),(1577,12885909568),(1582,15436013683),(1590,16644006008),(1591,15436046438),(1593,12483256374),(1594,12953493657),(1601,9150512885652569923662),(1627,102265051594898),(1629,10537320587),(1638,126456320352314),(1640,15435948122),(1644,12953395353),(1646,3948017612972643278877),(1655,7084391982655930638369),(1658,105565599522880),(1664,126456723005504),(1670,113262583472192),(1671,13825335386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456187 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x314a024c6e30051 0x28c1dc40598086 0x1842d5800680bb 0xcfc198843105e2) (w 0xa4c1ad82b480bf 0x19e08d86ba80c3 0x194a034ca010a6d 0x27d4088406d8966)) (q (w 0x1954257865080ef 0x270c24186a480f7 0x23635580288113 0x2702049c3471229) (w 0x198204cc1870152 0x14a04ec3d1030e 0xf441ea809f830e 0x26e04d86468143))) (q (q (w 0x1b7a051c1230ca9 0x14a044c4830112 0x12b436f40a5829e 0x1fd436140a78db6) (w 0x13cc02b40a98d72 0x1b60368650815b 0xa2057c7150051 0x255455e40b59a02)) (q (w 0xa205bca8b15ee 0x294a05cc70718ba 0x484121888f0946 0x5406e8c39019a) (w 0x5f433740c18902 0x31610481908187 0x31e0c383e10349 0xaca064c1f90c81)))) (q (q (q (w 0x1eb2065c24914f6 0x6c36140cd835a 0x35e0ca86508037 0x4b203dc07b0051) (w 0xd0c4e240d98e0e 0x1cac226809308ea 0x1c61b584bd00e2 0x21430781c51549)) (q (w 0x502049c4c50e62 0x8cc06782b30076 0xee1008bc9020a 0x11ac27680bb0d35) (w 0x1aa402680928177 0x1be2026c4c50e62 0x14c0c48187058e 0x37608f87e30a4e))) (q (q (w 0x8f44298c7501c5 0x2fc027804d028a 0xc00485b100f2 0x37401484ab0126) (w 0x147c04f40038e0e 0x31cc03d4009802a 0x239406585ea809f 0x10ac3bf83d70c0e)) (q (w 0x61c029838700be 0x193c1968015063a 0x130422f864d0c82 0x13c260833700bf) (w 0x115c05d404f8c96 0x1ee62e871500f3 0x1ec2608009066d 0x1b4014404f809e))))) (q (q (q (q (w 0x35c19b406d98e6 0x13c25e8c730036 0x2402f407b8006 0xcdc001807b0c96) (w 0xe001804f097a 0x2da027c0751481 0x16ac009405f8596 0x1484001818c8027)) (q (w 0x16d415b407b89e6 0x67404fc1eb097e 0x197c00d8663073e 0x33415a40b78cce) (w 0x5ec0f584bf013e 0x27e29080b70076 0x6405bc1eb0261 0x1ec001809f0976))) (q (q (w 0x36c4638cb680f7 0x59a04fc05102f2 0x20204fc09f0102 0x320a05fc8c7048a) (w 0x123c07f859d14e2 0x1a5c55e80bf0c1a 0xf32065c34b0ebe 0x17e06d8cd900be)) (q (w 0x14fc59e8b9f1675 0xd4c1c583d100be 0x443af809f0196 0x16a02fc03d0696) (w 0x13a405f86ff06a6 0x224207875f0196 0xf41a5805f00a6 0x119c03089fe807b)))) (q (q (q (w 0x165c05d834d00f2 0xc01e405b8696 0x73c09a807b00b6 0x5741c6403d80f6) (w 0x26c01440618716 0x294a03dcc7300f3 0x6f421c8a230ef6 0x1ee00a807b18ba)) (q (w 0x25f42f581a70b99 0x181c4638295151a 0x1964325830f071e 0x190403d8a4f0fa2) (w 0xf400d86470c9a 0x17c029407b8006 0x2e6402d86590b86 0x244040405b8c9a))) (q (q (w 0x231c14a8a8d12fa 0x192c187838f0c0e 0x19343208a4f0fa2 0x1ec02d801b0c8e) (w 0x17da001c003007a 0x16da00dc6bf0b22 0xb3c0d0403d81fa 0x11ac40484ec80b7)) (q (w 0xb6383802c80bf 0xc4225826b0425 0x36203dca3907ce 0x9ac2254081823e) (w 0x76a044c3e71472 0x1c402b409187ce 0x20408f80030e0e 0x5e006801680e3)))))) (q (q (q (q (q (w 0x149c02687390361 0x27e0018081802e 0x13c43584f50b4d 0x130c04a81e900ea) (w 0x2ffc075874a809f 0x13c00e409595f6 0x5c2938043026a 0x6c200ec09f0006)) (q (w 0xa027c0170a4e 0x10c2001c01d006a 0x30c00d803b164e 0x1d4c24b83d10222) (w 0xc743ad87570c7e 0x1304021811d0a42 0x44200dc00300e2 0x2b8456d401d82e6))) (q (q (w 0x6e027801a8077 0x7a021c70700c9 0x24400e404f8e0e 0x10c383801b009e) (w 0x1d6c01d401b8006 0x1d6404280930806 0x76001801b17f2 0xee067817b0345)) (q (w 0x6c255877b016d 0x3374323401b803a 0x112c20787530c96 0x194c02586070aa2) (w 0x6c38a806c803b 0x44437a864a8087 0x2844323807b06a2 0x10c32880030eae)))) (q (q (q (w 0x10c527801b0ca6 0x6c320801d027e 0x33c60b40038006 0xb9200dca650316) (w 0x3543a3401d97fe 0x1f9a021cafb0202 0x56c57d85cf0e9a 0x199432d877d0066)) (q (w 0x76422e40338006 0x1c62a4806480db 0x32ea033c0670d7d 0x19c35a407b958a) (w 0x10ac08d861c80cf 0x15240338387017a 0x2ac1d440678222 0x10a033c0670c26))) (q (q (w 0x13cc061404381d6 0x2b1405881188123 0x342e380ed0fce 0x1afc03187c08127) (w 0x50443a825e80c7 0x27e07580cf01a6 0x1c600180710cb5 0x1512055c0cf0eed)) (q (w 0x269c61c89fb0486 0x2ed4290812c816f 0x19fc023867c8177 0x11e2908bb50006) (w 0x2f6256811b0d85 0x19c05fc0d100f5 0x2ed405e8051007a 0x125c08880a703fa))))) (q (q (q (q (w 0x19e05d8bf9063a 0x17f445980d300d1 0x1ec09e40698222 0x1442ff803d031e) (w 0x19c3ad8069095a 0x2ec18e80a7092e 0x13c0fe8bf9008e 0x269404280c680cf)) (q (w 0x1cda034c31d17f2 0x2a406885fd1702 0x1ee088838717f2 0x2fc0fe842b0279) (w 0x12b43628051007a 0x165c2a3838700f6 0x4445fc84c3063a 0x13c0fe806700d2))) (q (q (w 0xfc09e403d8176 0xf42cb80f90a8e 0x13c5fc81fd00ce 0xf602380bb0986) (w 0x1d401b801d125d 0x51401d8aa4803b 0x7f410080850e62 0xf400b804f17f2)) (q (w 0xd5a00bc0bb0986 0xd2c235805f0432 0x1f8c0964037802e 0x5c09f403b8e0e) (w 0x115a01dc03b002f 0x5e01d8037002e 0xde0428aa50f65 0x10c04380770c15)))) (q (q (q (w 0xc64088403b810a 0x19dc01d823b0132 0x1c46808d0d0142 0xc341865b05b2) (w 0x19e418e8017097e 0x2e5405a403b8006 0xb6401d803d8696 0xee001801719ea)) (q (w 0x1d6c04b80f10115 0xb2c28a403f841e 0x2641b584350222 0x17bc0388d011a1a) (w 0xb6418e803f0476 0xc341865b002e 0x5c16c803d0076 0x19201dc00319ea))) (q (q (w 0x14bc331403d976a 0x34404386090222 0xcc3328017097e 0x75c2824033810a) (w 0x6a403681d2807f 0x172021c017097e 0x17b401f811101a6 0x3334294809d0066)) (q (w 0xec00b82d9007a 0x442019c66f063a 0xfc21a85ed005e 0x3334294836b0eb6) (w 0xec33780330122 0x6a017c31d002e 0x1ce404282370402 0x12fc01d801b82be))))))) (q (q (q (q (q (q (w 0x13c0178bb5002e 0x643cb87ac8067 0x8dc0178017097e 0xec11b80b30076) (w 0x18742838062807b 0x1872023cbb501a2 0x180c2208043017e 0xfc08880470476)) (q (w 0xcc01e8263010a 0xec00b80190006 0xce027802f063a 0x38c075875105c9) (w 0x2c4552802302c6 0x3400e81450286 0x5c25f80030066 0x5c25f801a8047))) (q (q (w 0x27c500401b976a 0x3c41e88d0f0222 0x1ba019c20f0382 0x180c08882cb07a2) (w 0x1d6c01f84350106 0x6c01e826306d6 0xc7401d8017009e 0x263a00dc023005e)) (q (w 0x24c14e83f30042 0x1cc00f82030066 0xec5da80230036 0x5a00dc017097e) (w 0x44200dc01b039e 0x2c1c165817f085a 0x2d64471847103b2 0x25419b85ed063a)))) (q (q (q (w 0x6c00c802d0902 0x12fc33280030cb6 0x1434474401f802e 0x155c47183d1160e) (w 0xb45d4834b063a 0x6c00b8019003e 0x2f24119816a803f 0x11cc2a2817b0a1a)) (q (w 0x12fc00c831d11c6 0x4dc00f40218902 0xda00fc707002e 0x2f24532817b019e) (w 0x12ac19b8739199a 0x13641088a8a8047 0x128401c836103ce 0x8c11a85fd134e))) (q (q (w 0x1ce425b84b30016 0x640018d010056 0x7c255801b002e 0x199421685ec8017) (w 0x12844d181110042 0xbdc121822b16ae 0x151428688e902d6 0xc74238873f0596)) (q (w 0x5c00d84810032 0x7c255813f0043 0x1cdc2fe400b8016 0xf9c1fd8cd10222) (w 0xac259804507a2 0x2c00d8017005a 0x11ac10d805e803f 0x115c00f834b09de))))) (q (q (q (q (w 0x7e005801b002e 0x4ac42d80b701cd 0xc005801f0902 0x2e00d80170032) (w 0x60444540198102 0x11cc238863f0406 0x2c006831d0042 0x6c00c84810976)) (q (w 0x6425d8337002e 0x6ac19b400b802e 0x23c5a6400d898a 0x240144017898a) (w 0x2c6398a63001a 0x1eca006c00d027e 0x2fc51a89410156 0x192c1c3842b0c0e))) (q (q (w 0x61c02980090c9a 0x2c32080fd002a 0x20a004c31d009a 0x3400a800906d6) (w 0x131419b804d0016 0x297c59584f08013 0x2404d80c8801b 0x4c00340198016)) (q (w 0x1cbc2f583db071a 0x2e7c1878607146a 0xed400486470c9e 0x1e00580151336) (w 0x1c303800f04a1 0x14745ca8547173e 0x194c323801918ba 0x1954004809b1732)))) (q (q (q (w 0x26c32980a50016 0x1932003c0090016 0x1e2003c0070016 0x3e0058c730012) (w 0x1c007813f0e29 0x4422b83288027 0x4c1a58b950012 0x18432c4011800e)) (q (w 0x2c3238b990b86 0x4402980070012 0x2c326800b0caa 0x31cc38a80a2800f) (w 0x46004800b0c8e 0x1c1c5e981ff08d5 0x1c025860704f2 0x2c32080030c86))) (q (q (w 0x192c30384570212 0x1c00586410096 0x4fa008c0110356 0x4e008800f037a) (w 0x22428f803100a5 0x3c28f80530012 0x4409f80070026 0x302003c00b006a)) (q (w 0xe003800b0006 0x28c2007c00b0189 0x2e00780090016 0x1ce400580030171) (w 0xe00580090006 0xe00181cf000d 0xa003c00d09d9 0x45c001400984ae)))))) (q (q (q (q (w 0x3613480028017 0xa007c10f0005 0x1e940014011822a 0x260048b368027) (w 0xa00acb4f0005 0x1e240014019933a 0x7e03e80028037 0xa010c1930005)) (q (w 0x33bc00140238516 0xb613980028057 0x1a001c06b0005 0xbe2798041030a) (w 0x9c01280150f65 0x21400f8941002e 0x2b200ac003098a 0x9e00a80030e16))) (q (q (w 0x1422b800d0909 0x21400b80250f66 0x131435489410006 0x16013834b003e) (w 0x360028739015d 0xb63b282850059 0x10641aa862d0001 0x2e942418bb9082a)) (q (w 0x3c005801b0912 0xf540d082e1005a 0x31bc6368237059e 0x3402c89a11842) (w 0x1401380030222 0x1ce4001870b0092 0xac0044001800a 0x7402a814315f6)))) (q (q (q (w 0x600080210046 0x1ecc4a08025002d 0x260018085003e 0x1ce400bc02f0051) (w 0x1aac000800908ae 0x5402b40098006 0x1a00ec0030d56 0x4400e84f308ae)) (q (w 0x600180010012 0xb82003c0030119 0x268411b802d00b6 0x31b402c8c6f1842) (w 0x9c0018111000e 0x23b2003c0050e72 0x16bc54386f5081e 0x2bec00985c50c52))) (q (q (w 0x41c00181110002 0xb82000c0110016 0x6c4d0805b15f6 0x346368c6f1842) (w 0x2c00280030222 0x9d402b4005800e 0x5040a1807f1536 0xc35587310b62)) (q (w 0x1c00a8000800f 0x16410b84888003 0x1c0078001001a 0x115c00b4001800a) (w 0x400a87390d56 0x190006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h79 h80 h87 h91 h95 h97 h109 h111 h114 h117 h123 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2456187 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1248,Z2271,Z3937⟩,⟨(R u79 Z344 79),Z1529,Z2678,Z4076⟩,⟨(R Z614 u80 80),(R u98 Z1838 98),(R Z2991 u62 62),(R Z614 u80 80)⟩,⟨(R u87 Z962 87),Z2060,(R u63 Z3238 63),(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),Z2370,(R Z3984 u91 91)⟩,⟨(R Z403 u80 80),(R u63 Z1566 63),(R u126 Z2793 126),Z4110⟩,⟨Z702,(R u98 Z1942 98),(R u63 Z3031 63),Z702⟩,⟨Z1043,(R u98 Z2148 98),(R u63 Z3273 63),Z1043⟩⟩,⟨⟨(R u1 Z207 1),Z1433,(R Z2459 u176 176),(R Z4034 u91 91)⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),(R u127 Z2849 127),Z4135⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1996,(R Z3123 u128 128),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1158 87),Z2205,Z3848,(R u87 Z1158 87)⟩⟩,⟨⟨Z293,(R Z1473 u157 157),(R Z2615 u179 179),Z4054⟩,⟨(R u79 Z556 79),Z1781,(R Z2911 u128 128),Z4165⟩,⟨(R u18 (R u1 Z840 1) 18),Z2040,(R u126 Z3213 126),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u87 Z1212 87),Z2252,Z3914,(R u87 Z1212 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,(R Z2299 u173 173),Z3945⟩,⟨Z354,(R u126 Z1535 126),Z2682,(R Z4083 u109 109)⟩,⟨Z628,Z1850,(R u126 Z2998 126),Z628⟩,⟨(R u82 Z997 82),Z2083,(R u63 Z3242 63),(R u82 Z997 82)⟩⟩,⟨⟨Z146,Z1352,(R Z2377 u109 109),Z3994⟩,⟨(R u1 Z421 1),(R Z1630 u160 160),(R (R Z2802 u114 114) u117 117),Z4115⟩,⟨Z706,(R u98 Z1949 98),Z3084,Z706⟩,⟨(R Z1074 u117 117),(R u98 Z2157 98),Z3325,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1439,(R (R Z2482 u111 111) u128 128),(R Z4039 u91 91)⟩,⟨(R Z506 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2869,Z4139⟩,⟨Z788,(R Z2006 u111 111),(R u63 Z3137 63),Z788⟩,⟨(R u87 Z1165 87),(R (R Z2219 u111 111) u123 123),Z3896,(R u87 Z1165 87)⟩⟩,⟨⟨Z304,Z1490,Z2623,(R Z4060 u117 117)⟩,⟨(R Z587 u140 140),Z1792,(R Z2934 u185 185),(R Z587 u140 140)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2044,(R u126 Z3223 126),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u87 Z1216 87),Z2256,Z3921,(R u87 Z1216 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2330,(R Z3951 u109 109)⟩,⟨(R Z379 u136 136),Z1540,(R Z2695 u114 114),Z4095⟩,⟨Z650,Z1867,(R u126 Z3010 126),Z650⟩,⟨(R u82 Z1008 82),Z2106,(R u63 Z3246 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z175,(R Z1367 u155 155),(R u63 Z2394 63),Z3999⟩,⟨(R u65 Z443 65),(R (R Z1654 u95 95) u128 128),(R u63 Z2814 63),Z4121⟩,⟨(R Z719 u80 80),(R Z1982 u167 167),Z3111,(R Z719 u80 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3496,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1443 u91 91),(R (R Z2487 u80 80) u128 128),(R Z4044 u91 91)⟩,⟨Z516,Z1764,Z2897,Z4154⟩,⟨Z792,Z2011,(R u127 (R u126 Z3151 126) 127),Z792⟩,⟨(R (R u87 Z1177 87) u95 95),Z2223,Z3903,(R (R u87 Z1177 87) u95 95)⟩⟩,⟨⟨(R u87 Z332 87),(R Z1496 u95 95),(R Z2641 u123 123),Z4065⟩,⟨Z595,(R u34 Z1800 34),Z2958,Z595⟩,⟨(R u82 Z903 82),Z2051,(R (R u126 Z3227 126) u128 128),(R u82 Z903 82)⟩,⟨Z1223,Z2261,Z3926,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1319 82),Z2342,Z3957⟩,⟨Z386,(R u126 Z1546 126),(R Z2721 u181 181),Z4105⟩,⟨(R Z669 u109 109),Z1905,(R u63 Z3024 63),(R Z669 u109 109)⟩,⟨(R u82 Z1012 82),(R (R Z2116 u97 97) u109 109),(R u63 Z3269 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1404,Z2451,Z4009⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R Z2829 u23 23),(R (R Z4128 u109 109) u117 117)⟩,⟨(R Z723 u80 80),Z1988,(R (R Z3118 u123 123) u128 128),(R Z723 u80 80)⟩,⟨(R u82 Z1119 82),(R Z2193 u171 171),Z3706,(R u82 Z1119 82)⟩⟩,⟨⟨Z275,Z1464,(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z4048 u91 91)⟩,⟨(R u79 Z543 79),Z1777,(R Z2906 u128 128),(R Z4159 u117 117)⟩,⟨Z796,Z2026,(R u126 Z3209 126),Z796⟩,⟨Z1182,Z2233,(R Z3908 u109 109),Z1182⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1503,(R Z2645 u123 123),Z4070⟩,⟨Z607,(R u98 Z1828 98),(R Z2962 u123 123),Z607⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2055,(R u63 Z3234 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1227,Z2267,Z3931,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1254,Z2273,Z3938⟩,⟨(R u87 Z345 87),(R u126 Z1530 126),Z2679,Z4077⟩,⟨(R Z616 u80 80),(R u98 Z1839 98),(R u126 Z2992 126),(R Z616 u80 80)⟩,⟨(R Z967 u91 91),Z2064,(R u63 Z3239 63),(R Z967 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),(R u126 Z2371 126),Z3986⟩,⟨(R Z404 u80 80),Z1606,(R u126 Z2794 126),Z4111⟩,⟨Z703,(R u98 Z1943 98),(R u63 Z3035 63),Z703⟩,⟨(R u87 Z1051 87),(R u98 Z2151 98),(R u63 Z3274 63),(R u87 Z1051 87)⟩⟩,⟨⟨(R u65 Z221 65),Z1436,(R Z2460 u176 176),(R Z4035 u91 91)⟩,⟨Z491,(R u98 Z1735 98),(R u127 (R u87 Z2850 87) 127),(R Z4136 u117 117)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1997,Z3124,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1159 87),Z2211,Z3849,(R u87 Z1159 87)⟩⟩,⟨⟨(R Z296 u66 66),Z1479,(R Z2616 u179 179),(R Z4055 u109 109)⟩,⟨(R Z562 u91 91),Z1789,Z2912,(R Z562 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2041,(R u126 Z3220 126),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u87 Z1213 87),Z2253,Z3915,(R u87 Z1213 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1282 u91 91),(R Z2300 u173 173),Z3946⟩,⟨Z362,(R u126 Z1536 126),Z2690,Z4085⟩,⟨(R u79 Z645 79),Z1852,(R u126 Z3003 126),(R u79 Z645 79)⟩,⟨(R u82 Z998 82),Z2089,(R u63 Z3243 63),(R u82 Z998 82)⟩⟩,⟨⟨Z158,(R Z1363 u155 155),(R u63 Z2385 63),Z3996⟩,⟨(R u65 Z434 65),(R Z1631 u160 160),Z2806,Z4118⟩,⟨Z715,(R u98 Z1950 98),(R Z3093 u188 188),Z715⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3327,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1440,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z4040 u91 91) u109 109)⟩,⟨(R Z509 u66 66),Z1746,Z2888,(R Z4143 u117 117)⟩,⟨Z789,(R Z2008 u111 111),(R u63 Z3138 63),Z789⟩,⟨(R u87 Z1167 87),(R Z2220 u123 123),Z3899,(R u87 Z1167 87)⟩⟩,⟨⟨Z307,Z1493,Z2630,Z4061⟩,⟨(R Z588 u140 140),(R Z1794 u97 97),(R Z2935 u185 185),(R Z588 u140 140)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2045,(R (R u126 Z3224 126) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u87 Z1217 87),Z2257,(R Z3923 u91 91),(R u87 Z1217 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1297 18),Z2331,Z3952⟩,⟨Z382,(R u126 Z1541 126),(R Z2696 u114 114),Z4099⟩,⟨Z652,Z1882,(R Z3015 u114 114),Z652⟩,⟨(R u82 Z1009 82),(R (R Z2111 u97 97) u109 109),(R (R u63 Z3247 63) u191 191),(R u82 Z1009 82)⟩⟩,⟨⟨Z185,Z1394,(R u63 Z2396 63),Z4000⟩,⟨(R u65 Z446 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2817 63),Z4122⟩,⟨(R Z720 u80 80),(R Z1983 u167 167),Z3112,(R Z720 u80 80)⟩,⟨(R u82 Z1113 82),Z2166,Z3613,(R u82 Z1113 82)⟩⟩,⟨⟨Z249,(R Z1444 u91 91),Z2488,(R (R Z4045 u91 91) u117 117)⟩,⟨Z522,Z1765,Z2898,Z4155⟩,⟨Z793,Z2019,(R u127 (R u126 Z3154 126) 127),Z793⟩,⟨(R (R u87 Z1179 87) u95 95),Z2227,Z3904,(R (R u87 Z1179 87) u95 95)⟩⟩,⟨⟨Z333,(R Z1497 u95 95),(R Z2642 u123 123),Z4067⟩,⟨Z599,(R Z1824 u164 164),(R Z2959 u123 123),Z599⟩,⟨(R u82 Z906 82),Z2052,(R (R u126 Z3229 126) u128 128),(R u82 Z906 82)⟩,⟨Z1224,Z2262,Z3928,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),(R u126 Z2367 126),Z3958⟩,⟨Z395,Z1547,(R Z2726 u181 181),Z4106⟩,⟨Z671,(R u98 Z1932 98),(R u63 Z3025 63),Z671⟩,⟨Z1021,Z2117,(R u63 Z3270 63),Z1021⟩⟩,⟨⟨(R Z190 u66 66),Z1413,(R Z2456 u176 176),Z4010⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R u127 Z2837 127),(R Z4129 u109 109)⟩,⟨(R u79 Z761 79),Z1990,(R (R Z3119 u123 123) u128 128),(R u79 Z761 79)⟩,⟨(R u82 Z1120 82),(R Z2195 u171 171),Z3756,(R u82 Z1120 82)⟩⟩,⟨⟨Z276,(R Z1469 u157 157),(R u34 (R u18 Z2560 18) 34),Z4050⟩,⟨(R u79 Z545 79),Z1778,(R Z2907 u128 128),(R Z4160 u117 117)⟩,⟨Z797,Z2029,(R u126 Z3210 126),Z797⟩,⟨Z1202,Z2241,Z3909,Z1202⟩⟩,⟨⟨(R u79 Z341 79),Z1508,(R Z2646 u123 123),Z4073⟩,⟨Z611,(R u98 Z1829 98),Z2963,Z611⟩,⟨Z917,Z2056,(R u63 Z3235 63),Z917⟩,⟨Z1228,Z2268,Z3934,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,Z2275,Z3942⟩,⟨(R u87 (R u79 Z346 79) 87),Z1532,Z2680,Z4079⟩,⟨(R Z617 u80 80),(R u98 Z1840 98),Z2995,(R Z617 u80 80)⟩,⟨Z970,Z2065,(R u63 Z3240 63),Z970⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R u126 Z2374 126),Z3988⟩,⟨(R Z405 u80 80),(R Z1627 u160 160),Z2795,Z4112⟩,⟨Z704,(R u98 Z1944 98),(R u63 Z3036 63),Z704⟩,⟨(R u87 Z1052 87),(R u98 Z2152 98),Z3317,(R u87 Z1052 87)⟩⟩,⟨⟨(R u65 Z225 65),Z1437,(R Z2461 u176 176),(R Z4036 u91 91)⟩,⟨Z497,(R u98 Z1736 98),(R u127 (R u87 Z2852 87) 127),Z4137⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2003,(R u63 Z3135 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1161 87),(R (R Z2217 u111 111) u123 123),Z3866,(R u87 Z1161 87)⟩⟩,⟨⟨(R Z298 u66 66),Z1481,(R Z2619 u179 179),Z4056⟩,⟨Z565,Z1790,Z2922,Z565⟩,⟨(R u82 (R u65 Z862 65) 82),Z2042,(R u126 Z3221 126),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u87 Z1214 87),Z2254,Z3916,(R u87 Z1214 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1283 u91 91),(R Z2302 u173 173),Z3949⟩,⟨(R Z377 u136 136),Z1538,Z2691,Z4091⟩,⟨(R u79 Z646 79),Z1854,(R u126 Z3004 126),(R u79 Z646 79)⟩,⟨(R u82 Z1000 82),Z2093,(R u63 Z3244 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z159,(R Z1364 u155 155),(R u63 Z2388 63),(R Z3997 u109 109)⟩,⟨(R u65 Z437 65),Z1643,(R u63 Z2808 63),(R Z4119 u117 117)⟩,⟨Z716,Z1958,(R Z3094 u188 188),Z716⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3328,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u91 91),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4041 u91 91)⟩,⟨(R Z510 u66 66),Z1751,Z2889,Z4145⟩,⟨Z790,(R Z2009 u111 111),(R u63 Z3139 63),Z790⟩,⟨(R u87 Z1171 87),(R (R Z2221 u111 111) u123 123),(R Z3901 u91 91),(R u87 Z1171 87)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1494 u95 95),Z2632,Z4062⟩,⟨(R Z590 u140 140),(R Z1795 u97 97),(R Z2938 u185 185),(R Z590 u140 140)⟩,⟨(R u82 Z901 82),Z2046,(R (R u126 Z3225 126) u128 128),(R u82 Z901 82)⟩,⟨(R u87 Z1218 87),Z2258,Z3924,(R u87 Z1218 87)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),Z2333,Z3955⟩,⟨Z383,(R u126 Z1542 126),(R Z2697 u114 114),Z4103⟩,⟨(R u79 Z656 79),(R (R (R Z1899 u97 97) u109 109) u117 117),(R u63 Z3019 63),(R u79 Z656 79)⟩,⟨(R u82 Z1010 82),(R (R Z2112 u97 97) u109 109),(R u127 Z3254 127),(R u82 Z1010 82)⟩⟩,⟨⟨Z186,Z1400,(R u63 Z2399 63),Z4006⟩,⟨(R u65 Z447 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2820 63),(R Z4124 u109 109)⟩,⟨(R Z721 u80 80),(R Z1984 u167 167),Z3113,(R Z721 u80 80)⟩,⟨(R u82 Z1114 82),Z2170,Z3632,(R u82 Z1114 82)⟩⟩,⟨⟨Z261,(R Z1445 u91 91),Z2499,(R Z4046 u91 91)⟩,⟨(R u79 Z539 79),Z1769,Z2901,Z4156⟩,⟨Z794,Z2020,(R u127 Z3163 127),Z794⟩,⟨(R (R u87 Z1180 87) u95 95),Z2229,Z3906,(R (R u87 Z1180 87) u95 95)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z1499 u95 95),Z2643,Z4068⟩,⟨Z600,(R u98 Z1826 98),(R Z2960 u123 123),Z600⟩,⟨(R u82 Z907 82),Z2053,(R u63 Z3232 63),(R u82 Z907 82)⟩,⟨Z1225,Z2265,Z3929,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1325 82),Z2368,Z3959⟩,⟨(R Z400 u80 80),(R u63 Z1557 63),Z2753,Z4108⟩,⟨(R Z692 u142 142),(R u98 Z1936 98),(R u63 Z3029 63),(R Z692 u142 142)⟩,⟨Z1023,(R u34 Z2125 34),(R u63 Z3271 63),Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1414,(R Z2457 u176 176),Z4012⟩,⟨Z460,(R u34 (R u1 Z1668 1) 34),(R u127 Z2840 127),(R Z4130 u109 109)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1991,(R (R Z3120 u123 123) u128 128),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1121 82),(R Z2196 u171 171),Z3810,(R u82 Z1121 82)⟩⟩,⟨⟨Z282,(R Z1470 u157 157),(R u34 (R u18 Z2561 18) 34),Z4051⟩,⟨Z547,Z1779,(R Z2909 u128 128),Z4162⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R u126 Z3211 126),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u87 Z1210 87),Z2242,Z3912,(R u87 Z1210 87)⟩⟩,⟨⟨(R u87 Z342 87),Z1527,Z2647,(R Z4074 u117 117)⟩,⟨(R Z612 u80 80),(R u98 Z1836 98),(R Z2964 u123 123),(R Z612 u80 80)⟩,⟨(R u87 Z949 87),Z2057,(R u63 Z3236 63),(R u87 Z949 87)⟩,⟨Z1234,Z2269,(R Z3935 u117 117),Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,(R Z2297 u173 173),(R Z3944 u91 91)⟩,⟨Z353,(R u126 Z1533 126),Z2681,Z4081⟩,⟨Z618,(R u98 Z1841 98),(R u126 Z2997 126),Z618⟩,⟨(R u18 Z985 18),Z2076,(R u63 Z3241 63),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1334 82),(R u126 Z2375 126),Z3993⟩,⟨Z406,(R Z1629 u160 160),(R u126 Z2799 126),(R Z4114 u109 109)⟩,⟨Z705,(R u98 Z1948 98),(R u63 Z3037 63),Z705⟩,⟨(R u87 Z1063 87),(R u98 Z2154 98),Z3318,(R u87 Z1063 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1438,Z2472,(R Z4038 u91 91)⟩,⟨Z498,(R u98 Z1739 98),Z2859,Z4138⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2005 u111 111),(R u63 Z3136 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u87 Z1162 87),(R Z2218 u111 111),Z3895,(R u87 Z1162 87)⟩⟩,⟨⟨Z300,Z1482,Z2621,Z4059⟩,⟨Z584,Z1791,(R Z2933 u185 185),Z584⟩,⟨(R u82 (R u65 Z864 65) 82),Z2043,(R u126 Z3222 126),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u87 Z1215 87),Z2255,Z3918,(R u87 Z1215 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1285 u91 91),Z2329,Z3950⟩,⟨(R Z378 u136 136),(R u126 Z1539 126),Z2693,(R Z4093 u117 117)⟩,⟨(R u79 Z647 79),Z1866,Z3007,(R u79 Z647 79)⟩,⟨(R u82 Z1007 82),Z2094,(R u63 Z3245 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z172,(R Z1366 u155 155),(R u63 Z2390 63),(R Z3998 u109 109)⟩,⟨(R u65 Z441 65),(R (R Z1653 u80 80) u95 95),(R u63 Z2811 63),Z4120⟩,⟨(R Z718 u80 80),(R Z1979 u167 167),(R Z3096 u188 188),(R Z718 u80 80)⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z3488,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1442 u91 91),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4042 u91 91)⟩,⟨Z512,Z1763,Z2891,(R Z4153 u117 117)⟩,⟨Z791,(R Z2010 u111 111),(R u63 Z3140 63),Z791⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R Z2222 u111 111) u123 123),Z3902,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1495 u95 95),Z2639,Z4063⟩,⟨Z594,(R Z1796 u97 97),Z2948,Z594⟩,⟨(R u82 Z902 82),Z2047,(R (R u126 Z3226 126) u128 128),(R u82 Z902 82)⟩,⟨Z1222,Z2259,Z3925,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),Z2336,(R Z3956 u117 117)⟩,⟨Z385,(R u126 Z1545 126),(R Z2699 u114 114),(R Z4104 u109 109)⟩,⟨(R u79 Z658 79),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3023 63),(R u79 Z658 79)⟩,⟨(R u82 Z1011 82),(R (R Z2115 u97 97) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨Z187,Z1401,Z2435,(R Z4008 u117 117)⟩,⟨(R u65 Z449 65),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2823 63),(R Z4127 u109 109)⟩,⟨Z722,Z1987,Z3117,Z722⟩,⟨(R u82 Z1115 82),(R Z2191 u171 171),Z3642,(R u82 Z1115 82)⟩⟩,⟨⟨Z262,Z1447,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z4047 u91 91)⟩,⟨Z542,Z1770,Z2904,(R Z4158 u117 117)⟩,⟨Z795,Z2021,(R u126 Z3208 126),Z795⟩,⟨(R (R u87 Z1181 87) u95 95),Z2230,Z3907,(R (R u87 Z1181 87) u95 95)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,(R Z2644 u123 123),(R Z4069 u109 109)⟩,⟨Z605,(R u98 Z1827 98),(R Z2961 u123 123),Z605⟩,⟨(R u82 Z910 82),Z2054,(R u63 Z3233 63),(R u82 Z910 82)⟩,⟨Z1226,Z2266,(R Z3930 u109 109),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1328 82),(R u126 Z2369 126),(R Z3983 u91 91)⟩,⟨(R Z401 u80 80),(R u63 Z1560 63),(R Z2779 u62 62),(R Z4109 u117 117)⟩,⟨(R Z695 u142 142),(R u98 Z1937 98),(R u63 Z3030 63),(R Z695 u142 142)⟩,⟨Z1032,(R u98 Z2145 98),(R u63 Z3272 63),Z1032⟩⟩,⟨⟨Z194,Z1432,(R Z2458 u176 176),Z4014⟩,⟨Z472,(R u34 (R u1 Z1669 1) 34),(R u127 (R u87 Z2841 87) 127),(R Z4131 u109 109)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1994,(R (R Z3122 u123 123) u128 128),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1126,Z2200,Z3818,Z1126⟩⟩,⟨⟨Z287,(R Z1471 u157 157),Z2594,Z4053⟩,⟨(R u79 Z551 79),Z1780,(R Z2910 u128 128),Z4163⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,(R u126 Z3212 126),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u87 Z1211 87),Z2250,(R Z3913 u117 117),(R u87 Z1211 87)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1528,Z2652,Z4075⟩,⟨(R Z613 u80 80),(R u98 Z1837 98),Z2965,(R Z613 u80 80)⟩,⟨(R u87 Z950 87),Z2059,(R u63 Z3237 63),(R u87 Z950 87)⟩,⟨Z1235,Z2270,Z3936,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
